# `lsk prove` results and upstream issue drafts

Every `lsk prove` run on our code is recorded here (owner rule 4). For each `NOT PROVEN`: program, instruction,
exit path or program counter, the blocking construct, time and memory, and the exact output. Entries are drafts;
the owner decides what to file upstream (MidTermDev/lean-solana-kit or aeyakovenko/lean-svm).

| Date | Program | Result | Where | Blocking construct | Time / memory | Issue |
|---|---|---|---|---|---|---|
| 2026-12-08 | vault (`Vault.Program`, `build/vault.so` sha256 `2ef29bc7…716b`, 218 eight-byte slots = 202 sBPF v3 instructions, an `lddw` taking two slots) | **PROVEN** | — | none | check 159 s (`Proof.vault`) + 31 s (`Proof.Built.vault`); 10 min 8 s for the whole run incl. building the lean-svm compiler; peak 2.44 GB; one Lean thread (`LEAN_NUM_THREADS=1`) | — |
| 2026-12-09 | pool, **pre-fix build** (`Pool.Program`, `build/pool.so` sha256 `54aeac6d…9767`, 31,128 bytes, 3,849 eight-byte slots as spec-gen counts them (an `lddw` takes two), verifier scratch still on the stack) | **NOT PROVEN (memory)**, stopped by the owner | `lake build Proof.Built.pool` (Lean checking the build-as-Lean definition, 8,683 lines), before `refine_auto` ran | none reached; the run did not get past elaborating the build | stopped at 50 min 26 s; Lean at 4.30 GB of the machine's 5 GB (3.78 GB when stopped); one Lean thread | — |

### 2026-12-09: pool (pre-fix build), NOT PROVEN (memory)

Run with `scripts/prove-bytecode.sh pool Pool.Program PoolProgram` on the build of the pool program **before** the
verifier fix (its scratch was still on the stack; see SPEC §5). The compiler and `spec-gen.mjs`/`proof-gen.mjs` ran
(`Proof/Built/pool.lean`, 8,683 lines; `Proof/pool.lean`), then `lake build Proof.pool` spent the whole run
elaborating `Proof.Built.pool`, the build as a Lean definition, with Lean's memory at 4.30 GB of the machine's 5 GB.
The owner stopped it at about 50 minutes because the build it checks is stale (pre-fix); it is not rerun in this
step. So: **NOT PROVEN (memory)**: on a 5 GB machine, lsk's bytecode check did not get past loading a 3,849-slot
program (the vault's 218 slots took 31 s for the same stage). `refine_auto` never ran, so whether it would
also stop at the curve syscalls (lean-solana-kit#4, below) is not observed. No generated `Proof/*pool*` file is
committed.

The post-fix build (`build/pool.so` sha256 `f5de99c1…bd19`, 41,232 bytes, `.text` 40,896 bytes = 5,112 eight-byte slots: the verifier's
heap scratch is addressed by 64-bit constants, `lddw`, where the stack scratch used frame offsets) has **not** been
run; it is larger than the build above, so the same memory limit is expected.

### The pool's bytecode proof: numbers so far and the machine it needs (estimate, 2026-12-10)

`scripts/prove-pool-bytecode.sh [REV] [WORKDIR]` reproduces the run from a clean clone and writes the wall time and
peak memory of every stage (`build-lib`, `compile`, `spec-gen`, `proof-gen`, `built-def`, `refine`, `axioms`) to
`logs/summary.txt`. It has not been run on the current build; nothing below comes from such a run.

Measured so far (one Lean thread throughout):

| Build | Size (8-byte slots, what spec-gen states; instructions count an `lddw` once) | `Proof.Built.*` (the build as a Lean definition) | `refine_auto` | Peak memory |
|---|---|---|---|---|
| vault (`2ef29bc7…716b`) | 218 slots (202 instructions) | 31 s | 159 s, PROVEN | 2.44 GB for the whole run, compiler build included |
| pool, pre-fix (`54aeac6d…9767`) | 3,849 slots (8,683-line definition) | **not finished** after 50 min 26 s | not reached | 4.30 GB of 5 GB when it was stopped |
| pool, commit `e9e9e02` (`3ce32e36…9b3d`) | 5,128 slots = 4,047 instructions (`.text` 41,024 bytes; ELF 41,360 bytes) | not run | not run | — |
| pool now, v0.2.1 as deployed on devnet (`89ecf1b2…7392`, DEVNET.md §2) | 5,127 slots = 4,042 instructions (1,085 `lddw`; ELF 41,352 bytes) | not run | not run | — |

Where the pool's instructions are (counted as instructions, an `lddw` once, on the `e9e9e02` build): a build of the same entrypoint with the Groth16 verifier replaced by a one-byte
stub has 656 instructions (5,944 bytes). So the deposit and withdraw handlers and the routing are 656 instructions;
the verifier (input checks, byte reversal, the public-input sum, the pairing call) is the other 3,391, 84%.

Estimate (an extrapolation from two points, one of them unfinished; not a measurement):

* **Time.** The definition stage took 31 s for 218 slots and more than 3,026 s for 3,849: at least 97× the time
  for 17.7× the slots, so it grows faster than linearly (at least about n^1.6). Continuing that curve to the current
  build's 5,127 slots gives at least about 1.3 hours for this stage. `refine_auto` over its 4,042 instructions, with the verifier's
  loops, is unmeasured. A budget of **12 to 24 hours** of one fast core for the whole run is a guess, not a bound.
* **Memory.** Lean was at 4.30 GB, still rising, after 50 minutes of the definition stage alone. Peak memory is not
  known, only that it is above 4.3 GB. Ask for **64 GB of RAM** (32 GB at the least). Elaborating one definition
  uses one thread, so extra cores help only the other stages: 4 to 8 cores are enough.
* **What it would show.** With lsk v0.2.0, even a large machine would produce `bytecode: NOT PROVEN`. It fails at the
  latest where withdraw calls `sol_curve_group_op` / `sol_curve_pairing_map`: lsk's sBPF model faults there (the
  issue lean-solana-kit#4, below). Such a run measures how far lsk's check scales (definition stage, then `refine_auto` up to the
  first curve call). It is not a proof. A proof needs the two syscalls in lsk's model first, then this machine.
* **Cheaper intermediate step.** The 656-instruction part (handlers and routing, verifier stubbed) is 3× the vault.
  By the same curve, it fits a 5 to 8 GB machine in minutes to an hour. It would be a proof about a program that is
  not the deployed one. It shows only that lsk handles the handlers' loops (the slot scans, the 32-byte copy).

### 2026-12-10: measurements with other tools (Phase 5, report only)

**cu-bound** (tanmay4l/cu-bound `4739895`, built with our toolchain v4.36.0 instead of its pinned nightly; its own
regression check on the proven counter ELF passes: 4 CU, 51 CU). An analysis of the bytecode, not a proof:

| Build | Any input (≤ 255 accounts) | ≤ 3 accounts | Not priced by cu-bound |
|---|---|---|---|
| vault (`2ef29bc7…716b`) | ≤ 2,616 CU | ≤ 96 CU | none (all charges included) |
| pool (`3ce32e36…9b3d`) | ≤ 7,570 CU + unpriced | ≤ 3,790 CU + unpriced | 24 × `sol_curve_group_op` (pc 4025…5050), 1 × `sol_curve_pairing_map` (pc 5069), `sol_invoke_signed_c` (pc 627, the deposit's System transfer: the callee's cost) |

With Agave 4.4.2's prices (RESEARCH §8.2: G1 mul 4,627, G1 add 128, pairing 25,445 + 13,023 per extra pair), a
withdrawal is at most 3,790 + 12 × 4,755 + 64,514 = **125,364 CU** (measured: 124,263). Any input: 129,144 CU. Both
are below PR7's 200k. The prices are our reading of Agave, and the sum is not proven.

**`lean-svm --certify`**: not runnable on our programs. (1) Our pin `47a3379` has no `--certify`. (2) On
aeyakovenko/lean-svm `main` (`2c04afb`) with our two syscall commits cherry-picked, lsk v0.2.0 does not compile (the
four errors in the draft update below), and vault and pool import it. (3) The two Groth16 smoke programs (no lsk) are
refused by `main`'s new stack-bounds check, in the default build as in `--certify`: the cherry-picked syscalls
declare no byte footprint. What `--certify` would check, per lean-svm's README: the lowered program's structure and
ABI (`certifyLoweredProg`), each optimizer pass by translation validation (`validateOptProgram`), register allocation
and code generation (`validateProgramRefinement`), and no peephole pass. It does not check `Lower.lean`, the
extraction from Lean, which stays trusted.

**Typed DSL** (estimate, no rewrite): the DSL (`svm_struct`, `svm_accounts`, `TypedArray`, …) generates layouts,
accessors and their lemmas at the *source* level, so it shortens source proofs (toly's 244k → 84k lines for
percolator-lean). It compiles to the same loads and stores, so it would not shrink the bytecode much. And it can only
touch the 656 handler instructions, not the verifier's 3,391. A Typed-DSL pool would still be about 3,700 to 4,000
instructions. On a 5 GB machine lsk's check would still not get through, and it would still fault at the curve
syscalls. Not worth a rewrite for the bytecode proof; it could be for shorter source proofs. It also needs the newer
lean-svm, which lsk v0.2.0 does not compile against.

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

### Filed (2026-12-10): MidTermDev/lean-solana-kit#4 — the sBPF model does not model the BLS12-381 curve syscalls

Filed as https://github.com/MidTermDev/lean-solana-kit/issues/4 with the title and body below and the update's three points, plus a link back to this file for the runs it refers to. The text below is what was filed.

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

Expected from reading lsk v0.2.0 (to be confirmed; the 2026-12-09 run above did not get this far):
* Pool withdraw: the BLS12-381 syscalls (`sol_curve_group_op`, `sol_curve_pairing_map`) are not in lsk's sBPF model.
* Pool: loops over commitment/nullifier slots, unless unrolled.

**Update (2026-12-10), filed with the issue:**

* **Scale.** The pool's current build (`89ecf1b2…7392`) has 4,042 sBPF instructions (5,127 slots); in the `e9e9e02` build, 3,391 of 4,047 were the verifier (see "numbers so far"
  above). On 5 GB, lsk's check did not get past elaborating the build as a Lean definition. So, besides the two
  syscalls, the issue could ask whether `spec-gen.mjs` could emit the build in pieces (per function or per basic
  block) to keep that stage's memory bounded.
* **lean-svm moved on.** lsk v0.2.0 pins lean-svm `0b534f9`. Today's aeyakovenko/lean-svm `main` (`2c04afb`) is 122
  commits further and adds `--certify`, a Rent sysvar syscall (`sysGetRent`) and the Typed DSL. lsk v0.2.0 does not
  compile against it (measured in a scratch build with our two syscall commits cherry-picked on top):
  `Kit/Pda.lean:127:59` (`rewrite` found no occurrence of the pattern), `Kit/Pda.lean:130:8` (type mismatch after
  simplification), `Kit/Checks.lean:21:59` (unsolved goals), `Kit/MulDiv.lean:99:2` (`whnf` heartbeat timeout).
* **For lean-svm, not lsk.** On that `main`, the compiler's new stack-bounds check refuses our Groth16 smoke programs
  in both the default and the `--certify` build: every curve-syscall argument is "an unbounded byte count" from a
  `stackAlloc` buffer, because the cherry-picked syscalls declare no byte footprint. Porting the fork means giving
  `sol_curve_group_op` / `sol_curve_pairing_map` their fixed footprints (by curve id and operation). That is our
  fork's work before any upstream PR, not a bug in lean-svm.
