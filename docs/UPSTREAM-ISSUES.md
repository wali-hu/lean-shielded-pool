# `lsk prove` results and upstream issue drafts

Every `lsk prove` run on our code is recorded here (owner rule 4). For each `NOT PROVEN`: program, instruction,
exit path or program counter, the blocking construct, time and memory, and the exact output. Entries are drafts;
the owner decides what to file upstream (MidTermDev/lean-solana-kit or aeyakovenko/lean-svm).

| Date | Program | Result | Where | Blocking construct | Time / memory | Draft issue |
|---|---|---|---|---|---|---|
| 2026-12-08 | vault (`Vault.Program`, `build/vault.so` sha256 `2ef29bc7…716b`, 218 sBPF v3 instructions) | **PROVEN** | — | none | check 159 s (`Proof.vault`) + 31 s (`Proof.Built.vault`); 10 min 8 s for the whole run incl. building the lean-svm compiler; peak 2.44 GB; one Lean thread (`LEAN_NUM_THREADS=1`) | — |

### 2026-12-08: vault, PROVEN

Run with `scripts/prove-bytecode.sh vault Vault.Program Vault`: the bytecode half of `lsk prove` (v0.2.0's
`bin/lsk`, the same `spec-gen.mjs`, `proof-gen.mjs` and `refine_auto`), with our module and namespace, because
`lsk prove` itself only accepts a top-level `Program.lean` in `namespace Program` (not a bug; possible upstream
feature: a module/namespace argument). Output:

```
'Spec.Auto.vault_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
bytecode: PROVEN (Spec.Auto.vault_refines : the build refines Vault.entrypoint; sBPF model tested against Agave, not proven equal; no compute meter)
```

`Spec.Auto.vault_refines : Refines Built.vault Vault.entrypoint` (Proof/vault.lean): on every input on which
`build/vault.so` finishes, `Vault.entrypoint` exits with the same code and leaves the same bytes in the input region.
`refine_auto` found one account walk and three 32-byte key comparisons (owner check in init, owner check and stored-key
check in withdraw). Limits, as lsk states them: the sBPF semantics are tested against Agave, not proven equal to it;
no compute meter; no memory faults modelled. The source's own theorems (V1–V3) are checked separately by
`#print axioms` (same three axioms).

### Draft (not filed): MidTermDev/lean-solana-kit — the sBPF model does not model the BLS12-381 curve syscalls

**Title:** `Spec/Sbpf.lean`: add `sol_curve_group_op` and `sol_curve_pairing_map` (SIMD-0388) to `syscall`

**Body:**

`Spec.Sbpf.syscall` (lsk v0.2.0, commit `490190a`) dispatches on the murmur3 hash of the syscall name and models
`sol_log_*`, `sol_memcpy_`, `sol_memset_`, `sol_memcmp_`, `sol_sha256`, `sol_get_clock_sysvar` and
`sol_invoke_signed_c`; any other hash returns `none`, which `step` turns into `.fault`. So any program that calls
`sol_curve_group_op` (murmur3 `0xdd1c41a6`) or `sol_curve_pairing_map` (`0xf111a47e`), e.g. a Groth16 verifier over
BLS12-381 (SIMD-0388, active on Agave 4.4.2), can only get `bytecode: NOT PROVEN`: every run through the syscall
faults in the model, so `refine_auto` cannot match the source's behaviour.

Possible starting point: our lean-svm fork models both syscalls in the style of `sysSha256` (two `@[noinline]`
intrinsics over two `opaque` byte functions, no new axiom), with spec and frame theorems
(`sysCurveGroupOp_spec`, `sysCurvePairingMap_spec`) and the compiler lowering:
https://github.com/wali-hu/lean-svm/tree/bls12-381-syscalls (commit `47a3379`, on lsk's pin `0b534f9`). With those in
lean-svm, the lsk change would be two lines in `syscall`:

```lean
  else if h == 0xdd1c41a6 then done (sysCurveGroupOp (r 1) (r 2) (r 3) (r 4) (r 5) s)    -- sol_curve_group_op
  else if h == 0xf111a47e then done (sysCurvePairingMap (r 1) (r 2) (r 3) (r 4) (r 5) s) -- sol_curve_pairing_map
```

plus whatever `refine_auto` needs to step over a call whose result is an opaque function of memory (as for
`sol_sha256`, whose result is `Sha256.hash` of memory). The model's choices (aborts on unknown ids, `> 8` pairs →
`1`, curve25519 ids not modelled) are listed in our RESEARCH §9.8; checked against Agave 4.4.2 by reading the source
and by a validator test of the Solana Foundation's Groth16 vector, not proven.

Expected from reading lsk v0.2.0 (to be confirmed, not yet observed):
* Pool withdraw: the BLS12-381 syscalls (`sol_curve_group_op`, `sol_curve_pairing_map`) are not in lsk's sBPF model.
* Pool: loops over commitment/nullifier slots, unless unrolled.
