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

Expected from reading lsk v0.2.0 (to be confirmed, not yet observed):
* Pool withdraw: the BLS12-381 syscalls (`sol_curve_group_op`, `sol_curve_pairing_map`) are not in lsk's sBPF model.
* Pool: loops over commitment/nullifier slots, unless unrolled.
