# SPEC: lean-shielded-pool

Status: **FROZEN 2026-12-08** (approved by the owner, with V3, the canonical-input clarification and the deposit
hardening). `lake build` type-checks every statement. Phase 4a (2026-12-09): P1–P4 and all eight non-vacuity
obligations are proven, no `sorry`, only the three standard axioms (`scripts/check-axioms.sh`).
`scripts/check-frozen.sh` fails if any frozen statement changes. Hashes are in `scripts/frozen.sha256`, which may only
be regenerated after a new owner approval. §4.3 (refinement R) was approved and **frozen on 2026-12-09**.

The Lean files are the source of truth. This document explains them.

| File | Contents |
|---|---|
| [`Pool/Model.lean`](../Pool/Model.lean) | the pool's state, instructions and rules (`step`), with the verifier as a parameter |
| [`Pool/Spec.lean`](../Pool/Spec.lean) | properties P1–P4 and assumptions A1–A2 |
| [`Pool/Buggy.lean`](../Pool/Buggy.lean) | one buggy rule set per property |
| [`Pool/Examples.lean`](../Pool/Examples.lean) | concrete configuration, toy verifiers, non-vacuity obligations |
| [`Pool/Theorems.lean`](../Pool/Theorems.lean) | **the theorem list**, proven (Phase 4a) |
| [`Vault/Spec.lean`](../Vault/Spec.lean) | Phase 3 vault: V1, V2, V3 and their non-vacuity obligations |

---

## 1. How the guarantees are layered

```
 (1) Model        Pool.step : State → Instr V → Option State        pure Lean, no bytes, no curve
                  P1–P4 proven here, for EVERY verifier V (P4: every V meeting A1–A2)
       ▲  refinement theorem (§4.3): the program does exactly what `step` says, on the account bytes
 (2) Program      SolanaM handlers over lean-svm's machine state     Lean source of the on-chain program
       ▲  `lsk prove` (refine_auto): the compiled bytes do what the source does
 (3) Bytes        the .so on the validator                           proven for the vault (goal); pool expected NOT PROVEN
```

The vault (Phase 3) is stated directly at layer (2), like lsk's template. The pool has all three layers.

---

## 2. Trust list: every assumption, in one place

Lean axioms allowed: **only `propext`, `Classical.choice`, `Quot.sound`** (checked with `#print axioms` and `lsk prove`).
**No custom `axiom` declarations.** Everything below is either a *hypothesis* written into a theorem's statement,
or something outside the proofs.

| Id | Assumption | Where it appears | Kind |
|---|---|---|---|
| **A1** | **Soundness of the proof system**: if `V.verify p π = true` then some secret `x` has `com x ∈ p.commitments` and `nf x = p.nullifier` | hypothesis of P4 (`CryptoAssumptions.sound`) | idealised crypto |
| **A2** | **Binding**: `com x = com y → nf x = nf y` | hypothesis of P4 (`CryptoAssumptions.binding`) | idealised crypto |
| A3 | the deployed verifier routine computes `V.verify` on the decoded public inputs, and the circuit enforces A1's relation (§4.4) | hypothesis of R (`VerifierRoutineSpec`, §4.3), plus tests | implementation and circuit (**circuit not proven**) |
| T1 | lean-svm compiler + **our fork's two curve syscalls** | outside the proofs | trusted |
| T2 | lsk's sBPF model = Agave (tested, not proven); no compute meter; partial correctness | bytecode theorem only | trusted |
| T3 | `CpiSeesContents` (the deposit's System-transfer CPI) | bytecode theorem of the pool only | argued from Agave |
| T4 | `Apart` / layout hypotheses (the loader puts accounts at separate places) | V1; R (`DepositLayout`, `WithdrawLayout`) | standard, as in Kit |
| T5 | trusted setup of the Groth16 keys (a local single-party setup is **insecure, demo only**) | outside | trusted |
| T6 | the System program's `Transfer` moves exactly the amount asked between the two accounts and nothing else (`SystemTransferSpec`, about the CPI handler) | hypothesis of R (deposit only) | argued from Agave; met by lean-svm's own model (`nv_r_t6`) |
| T7 | the lean-svm fork's model of `sol_curve_group_op` / `sol_curve_pairing_map` matches Agave 4.4.2 (which bytes are read, result written only at `outPtr`, return `0`/`1`, aborts), with the modelling choices below | every theorem about a program that calls them (the pool's withdraw) | checked by reading Agave's source + validator tests (RESEARCH §9.8), **not proven** |
| T8 | only the pool program writes the pool account's data (Solana lets only an account's owner program change its data), and the account becomes the program's with all 528 data bytes zero (the System program creates accounts zeroed) | the `fresh` and `carry` steps of `History` (§4.3), so the history corollary P1–P4 for the program | Solana's account rules, **not modelled** in lean-svm |

**T7 modelling choices** (owner, 2026-12-09; taken from Agave's source and SIMD-0388, not tested on the validator):
* `sol_curve_pairing_map` with more than 8 pairs returns `1` (no write);
* the curve25519 ids of `sol_curve_group_op` (which we never call) are modelled as an **abort**, so no proof can rely
  on them succeeding;
* a result of the wrong length from the opaque curve function counts as failure (`1`, no write); Agave's results
  always have the fixed length.

**Open (T7):** whether `sol_curve_group_op` MUL itself rejects a scalar `≥ r`. Not needed: the concrete `verify`
refuses every public input `≥ r` before any curve call (§2 below, PR5).

A1 and A2 are idealisations. Real hash functions have collisions (nobody can find them), and a real verifier can
be fooled with negligible probability. Read P4 as "unless someone breaks the proof system or finds a hash
collision". `NV4a` proves A1 and A2 are *satisfiable together* (by a toy verifier), so P4 is not vacuously true.

**Canonical public inputs (owner, 2026-12-08).** The model treats public inputs as exact 32-byte values (`Word`).
A real Groth16 verifier works on field elements mod `r`, and `nf` and `nf + r` are *different bytes* for the
*same* field element. So:
* the `< r` check on **every** public input is **part of the concrete verifier's `verify`**. A1, which talks about
  exact bytes (`nf x = p.nullifier`), is only plausible for real Groth16 with this check: without it, one proof
  would also verify for `nf + r`, whose bytes no secret's nullifier equals.
* **P1 proves nullifier *bytes* are never reused. It does not, alone, exclude spending one note twice as `nf` and
  `nf + r`.** That double-spend is excluded by **A3** (the deployed verifier performs the `< r` check) **and test
  PR5**, not by P1.

---

## 3. Phase 3: the vault warm-up

### 3.1 Program
* **Accounts:** `vault`: owned by the program, 32 data bytes = owner's key. `owner`: a wallet.
* **`init`** (accounts: vault writable, owner signer): requires the vault to be owned by this program, have 32 bytes
  of data, all zero. Writes the owner's key there.
* **`withdraw amt`** (accounts: vault writable, owner signer + writable): requires the owner to sign, the vault to be
  owned by this program, its 32 data bytes to equal the owner's key, and `amt ≤ vault balance`. Moves `amt` lamports
  vault → owner.
* **Deposits** are plain System transfers to the vault (no program code runs).
* Built from Kit checks plus `lamports`/`setLamports`/`checkedSub64`/`checkedAdd64` and 4×`storeU64`. **Not**
  `moveLamports` or `copyKey`, which `refine_auto` can't follow.

### 3.2 Properties (frozen after approval)

**V1. Funds conserved by withdraw** (`VaultSpec.FundsConserved`). If withdraw succeeds and the two balances are
separate places in memory: the owner gains exactly `amt`; vault + owner balances add up to the same total as before;
no other byte of memory and nothing else in the state changed.

**V2. Init touches no lamports** (`VaultSpec.InitWritesOnlyOwnerField`). If init succeeds, only the vault's 32 data
bytes changed.

**V3. Only the owner can withdraw** (`VaultSpec.OwnerAuthorized`). If withdraw succeeds, then in the state it
started from: the owner account signed, the vault's 32 data bytes equal the owner account's key, and the vault is
owned by this program.

Together: **no instruction of the vault can create or destroy lamports.** (Solana's runtime also rejects
unbalanced transactions. V1 proves our program never even tries, and states the exact amount.)

Not proven in Phase 3, only tested: re-init refusal.

### 3.3 Non-vacuity
| Theorem | (a) witness (Phase 3 proves it) | (b) buggy version that must make it FALSE |
|---|---|---|
| V1 | `NV_V1a withdraw`: concrete memory where withdraw succeeds with `amt > 0` | `withdrawCreditOnly`: credits owner, forgets to debit vault |
| V2 | `NV_V2a init`: concrete memory where init succeeds | `initOverrun`: writes 40 bytes instead of 32 |
| V3 | `NV_V3a withdraw`: concrete memory where withdraw succeeds with `amt > 0` | `withdrawNoOwnerCheck`: never compares the stored key with the signer |

### 3.4 Rules with must-succeed / must-fail cases (run on `solana-test-validator`)

| # | Rule | Must succeed | Must fail |
|---|---|---|---|
| VR1 | init only on a fresh vault | program-owned, 32 zero bytes, owner signs | data already set (re-init); vault not program-owned; data length ≠ 32; owner didn't sign |
| VR2 | withdraw only by the stored owner | owner signs, `amt` ≤ balance − rent | other signer; owner didn't sign; vault not program-owned (fake vault holding the same bytes); same account passed twice |
| VR3 | exact amounts | owner +amt, vault −amt (read back over RPC) | `amt` > balance; leaving vault below rent-exempt minimum (runtime rejects) |
| VR4 | bytes = source | `lsk prove` → `bytecode: PROVEN` (goal) | if NOT PROVEN: recorded in UPSTREAM-ISSUES.md |

---

## 4. Phase 4: the shielded pool

### 4.1 Model (`Pool/Model.lean`)
* **Config:** `capacity` (N, max deposits ever) and `denom` (lamports per note). On-chain these are **compile-time
  constants (N = 8, denom = 0.1 SOL)**, so there is no init instruction and no admin key.
* **State:** `commitments` (in deposit order), `nullifiers` (spent, in order).
* **deposit c:** succeeds iff fewer than N deposits so far. Appends `c`. Pays in `denom`.
* **withdraw nf r π:** succeeds iff `nf` unused **and** fewer withdrawals than deposits **and**
  `V.verify ⟨commitments, nf, r⟩ π`. Appends `nf`. Pays `denom` to `r`.
* **Verifier** = any `Proof` type + any `verify` function. **No curve anywhere in the model or the theorems.**
* A history = the list of instructions that succeeded (refused ones change nothing on Solana).

### 4.2 Properties (frozen after approval). Each holds for every `cfg` and every `V`.

| Id | Plain English | Lean (`Pool/Spec.lean`) | Uses A1/A2? |
|---|---|---|---|
| **P1** | A nullifier can never be used twice (as bytes; see *canonical public inputs*, §2). | `NullifierOnce (step cfg V)`: in every history, `(spent tr).Nodup` | no |
| **P2** | **The pool as a whole is never insolvent**: total withdrawn never exceeds total deposited, even if the proof system is broken. It does **not** say each user's funds are safe. | `WithdrawnLeDeposited cfg (step cfg V)`: `withdrawnTotal ≤ depositedTotal` | **no** |
| **P3** | Only a proof the verifier accepts, **for exactly the current commitments, this nullifier and this recipient**, can withdraw. | `OnlyValidProof (step cfg V)` | no |
| **P4** | Every withdrawal is backed by its own, really deposited, note: one commitment per withdrawal, all different, each deposited, each opening to that withdrawal's nullifier. | `BackedByDistinctDeposits com nf (step cfg V)`, given `CryptoAssumptions V com nf` | **yes** |

Why P4 is included (beyond your minimum three): P1–P3 never *use* the soundness assumption, so without P4 the
assumption would be decorative. P4 is what "only a *valid* proof" really means: it rules out stealing someone
else's deposit or withdrawing a note that never existed. **Individual safety comes from P4 (and so depends on
A1/A2). Pool-level solvency comes from P2, with no assumption.** If A1 fails (for example, if BLS12-381 were broken
too), P2 still holds but P4 says nothing.

### 4.3 Program ↔ model refinement (**R FROZEN 2026-12-09**, owner approval incl. T6 and decisions 1–5)

R is in [`Pool/Refinement.lean`](../Pool/Refinement.lean) (`DepositRefines`, `WithdrawRefines`, `Refines`),
its non-vacuity in [`Pool/RefinementExamples.lean`](../Pool/RefinementExamples.lean) and
[`Pool/RefinementTheorems.lean`](../Pool/RefinementTheorems.lean). The design it encodes:

* **Pool account** (program-owned, 528 bytes): `[0,8)` deposit count · `[8,16)` withdrawal count ·
  `[16, 16+32N)` commitment slots · `[16+32N, 16+64N)` nullifier slots. Lamports above the rent reserve = the vault.
* **deposit** (accounts: pool w, depositor s+w, System program; data: `0 ‖ c[32]`): System-transfer CPI of
  `denom`, then append.
* **withdraw** (accounts: pool w, recipient w; data: `1 ‖ nf[32] ‖ proof[384]`): verify, append `nf`, move `denom`
  lamports pool → recipient (no CPI). Anyone may submit (relayer-friendly). The recipient is bound by the proof.
* **R (statement to freeze):** for each handler, if it returns `ok` on state `s` giving `s'`, and the pool account
  decodes to model state `st`, then the pool account in `s'` decodes to `step cfg V st i` (where `i` is the decoded
  instruction), the lamports move exactly as the model says (`denom`, between exactly the named accounts), and no
  other byte changes. The verifier is passed to the program as a parameter, with hypothesis **A3**: it returns
  `V.verify` of the decoded public inputs and writes only its scratch memory.
* **R also requires (owner, 2026-12-08), canonical deposits:** if deposit succeeds, its commitment `c` (read
  big-endian) is `< inputBound`, where `inputBound` is a parameter of the verifier instance (for BLS12-381:
  `r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`). Why: every withdrawal passes *all*
  stored commitments as public inputs, so a single stored `c ≥ r` would make every later proof fail the canonical
  check and lock the pool forever. The model's `step` is unchanged. The program refuses strictly more than the
  model, which the refinement direction (program ok ⇒ model step) allows.
* **R also requires (owner, 2026-12-08), deposit hardening:** if deposit succeeds, then `c ≠ 0` and `c` is not
  equal to any commitment already stored. Why: a duplicate commitment opens to the same nullifier (A2), so only one
  of the two deposits can ever be withdrawn and the second is **locked forever**. `0` marks an empty slot, so
  forbidding it keeps "stored" and "empty" distinguishable. Model `step` unchanged (same argument as above).
* P1–P4 then carry over to every history of successful *program* runs (a corollary, stated and proven with the
  program). Why a pool's history starts at the model's `init`: an account can only become owned by this program
  through the System program, which leaves its data all zero, and 528 zero bytes decode to `init` (`nv_r_fresh`).

**R is proven for the program** (Step 3, 2026-12-09): `deposit_refines : DepositRefines blsR V deposit` and
`withdraw_refines : WithdrawRefines V decProof withdraw` for every `V` and `decProof`, so
`program_refines : Refines blsR V decProof deposit withdraw`
([`Pool/ProgramRefines.lean`](../Pool/ProgramRefines.lean); the handlers are in
[`Pool/Program.lean`](../Pool/Program.lean), the byte and address lemmas in [`Pool/Bytes.lean`](../Pool/Bytes.lean)
and [`Pool/ProgramLemmas.lean`](../Pool/ProgramLemmas.lean)). The deposit's System Transfer goes through a CPI
buffer on the heap (`0x300000000`), not the stack: R makes no hypothesis about the stack pointer, so a buffer on the
stack could not be shown apart from the accounts.

**The history corollary** ([`Pool/ProgramHistory.lean`](../Pool/ProgramHistory.lean)). `History V decProof s pool tr`
says the pool account's data at `pool` in `s` is what the successful program runs `tr` made of 528 zero bytes.
(`carry` asks only for equal data bytes, not the same account key, so `History` admits more than one account's
runs; that only makes the theorems about it stronger. T8 is what makes it describe a real account's life.) Its
four steps: `fresh` (528 zero data bytes), `carry` (between runs the 528 data bytes are unchanged; the account may
sit at another address in the next transaction), `deposit` (a successful run of the real deposit under R's
hypotheses), `withdraw` (a successful run of the real withdraw with any verifier routine meeting A3). `fresh` and
`carry` are T8. Theorems, all proven:

| Theorem | Statement |
|---|---|
| `history_decodes` | the model accepts the history and the pool decodes to its result: `∃ st, execWith (step poolCfg V) init tr = some st ∧ Decodes s pool st` |
| `history_p1` | `(spent tr).Nodup` |
| `history_p2` | `withdrawnTotal poolCfg tr ≤ depositedTotal poolCfg tr` |
| `history_p3` | every withdrawal `pre ++ .withdraw nf r π :: post` in the history was accepted: `V.verify ⟨st.commitments, nf, r⟩ π` for the state `st` after `pre` |
| `history_p4` | under A1/A2 (`CryptoAssumptions V com nf`), the spent nullifiers have a duplicate-free backing of deposited commitments, each opening to its nullifier |
| `nv_history` (non-vacuity) | a real history with `Vex` (meets A1/A2): fresh pool, the real deposit, the real withdrawal; one nullifier spent |

**R in Lean, per handler** (statement only; the handler is an argument, as for the vault):

| | `DepositRefines inputBound V dep` | `WithdrawRefines V decProof wd` |
|---|---|---|
| Hypotheses | `DepositLayout` (T4), `SystemTransferSpec s.cpiHandler` (T6), `Decodes s pool st`, `dep … s = .ok u s'` | every routine `vr` with `VerifierRoutineSpec V decProof vr` (A3); `WithdrawLayout` (T4), `Decodes s pool st`, `wd vr … s = .ok u s'` |
| Checks held | pool owned by the program, 528 bytes; System program id; `c < inputBound`, `c ≠ 0`, `c ∉ st.commitments` | pool owned by the program, 528 bytes |
| Model | `step poolCfg V st (.deposit c) = some st'` and `Decodes s' pool st'` | `step poolCfg V st (.withdraw nf r π) = some st'` and `Decodes s' pool st'` (`nf`, `r` = recipient's key, `π = decProof proof`) |
| Lamports | depositor −`denom` (had ≥ `denom`), pool +`denom` | pool −`denom` (had ≥ `denom`), recipient +`denom` |
| Frame | from the input region up, only the two balances and the pool's 528 data bytes change; nothing in the state but memory and the stack pointer | same |

`Decodes` fixes all 528 data bytes (counts ≤ 8, slots below the count hold the lists in order, slots past it are
zero), so "the pool decodes to `st'`" plus the frame is "no other byte changes".

**R's non-vacuity:**

| Obligation | Statement | Status |
|---|---|---|
| T6 satisfiable | `NV_R_T6`: `SystemTransferSpec defaultCpiHandler` | proven (`nv_r_t6`) |
| A3 satisfiable | `NV_R_A3`: for every `V` and `decProof` some routine meets A3 | proven (`nv_r_a3`) |
| a fresh pool is `init` | `NV_R_fresh` | proven (`nv_r_fresh`) |
| (a) deposit witness | `NV_Ra_deposit dep`: all hypotheses hold and deposit succeeds | proven for the program (`nv_ra_deposit`, [`Pool/ProgramExamples.lean`](../Pool/ProgramExamples.lean)) |
| (a) withdraw witness | `NV_Ra_withdraw wd`: a verifier meeting A1/A2 and A3, all hypotheses hold, withdraw succeeds | proven for the program (`nv_ra_withdraw`: `Vex`, the routine answering `Vex.verify` of what it reads, the one-deposit pool, that note's nullifier, a proof decoding to its secret) |
| (b) bug | `NV_Rb`: R false for `Buggy.withdrawNoRecord` (pays, never records the nullifier) | proven (`nv_rb`) |

### 4.4 The verifier instance and the circuit (tested, not proven)
* **Deployed `V` = Groth16 over BLS12-381** through `sol_curve_group_op` + `sol_curve_pairing_map` (our fork),
  following the Solana Foundation example. Verifying key compiled into the program.
* **Public inputs (12):** 8 commitment slots (empty slots = 0), deposit count, nullifier, recipient as two
  16-byte halves. Every input must be `< r`; this check is **part of the concrete `verify`** (§2, A3; rule PR5). Estimated cost: pairing 64.5k + 12 × 4.76k
  ≈ **122k CU**.
* **Circuit relation:** there is a secret `x` and index `i < depositCount` with `slot[i] = com(x)` and
  `nullifier = nf(x)`. `com`/`nf` = Poseidon over BLS12-381's scalar field, inside the circuit only.
  ⚠️ The circuit must **not** accept an empty slot (value 0) as a member. That is why `depositCount` is also bound.
  (A3 fails if the circuit is under-constrained. This is the largest **unproven** part.)
* Usability limit: a proof binds the *whole* commitment list, so a deposit between proving and withdrawing makes
  the proof stale (re-prove). Option D in §6 fixes this.

### 4.5 Non-vacuity (`Pool/Examples.lean`)

Toy instance: `cfgEx` = 4 notes of 0.1 SOL; secret `x` commits to `2x+1`, nullifier `2x`; `Vex` accepts proof `x`
iff `2x+1` is listed and `2x` is the nullifier (sound, not private).

| Theorem | (a) witness | (b) bug → theorem must be FALSE |
|---|---|---|
| P1 | `NV1a`: deposits 1, 3; withdrawals with secrets 0 and 1 (two real withdrawals) | `noInsert`: never records the nullifier → secret 0 withdraws twice |
| P2 | `NV2a`: same history pays out > 0 | `noCountCheck` + accept-all verifier: 1 deposit, 2 withdrawals |
| P3 | `NV3a`: a withdrawal succeeds | `noVerify` + reject-all verifier: a withdrawal still succeeds |
| P4 | `NV4a`: **A1 ∧ A2 hold for `Vex`** and a history with a withdrawal exists | `unboundNullifier` (proof checked against nullifier 0): one proof replayed with nullifiers 100 and 102; no deposit backs them |

### 4.6 Rules with must-succeed / must-fail cases (validator, Phase 4/5)

| # | Rule | Must succeed | Must fail |
|---|---|---|---|
| PR1 | deposit takes exactly `denom`, appends a canonical, fresh, non-zero `c` | 1st…8th deposit with distinct `0 < c < r` | 9th deposit (full); **deposit with `c ≥ r`** (incl. `c = r`, `c = 2²⁵⁶−1`); **deposit with `c = 0`**; **deposit of a `c` already stored** (2nd deposit of the same commitment); depositor not signer; pool not program-owned / wrong size |
| PR2 | nullifier once (P1) | first withdrawal with `nf` | same `nf` again (even with a fresh valid proof) |
| PR3 | count (P2) | withdrawals ≤ deposits | (unreachable with a sound verifier; exercised in Lean by NV2b) |
| PR4 | proof bound to commitments, nf, recipient (P3) | honest proof | proof for another recipient (front-running); for another nf; tampered A/B/C; proof made before a later deposit (stale list) |
| PR5 | canonical inputs (the `nf`/`nf + r` double-spend is excluded here and by A3, **not by P1**) | inputs `< r` | `nf + r` after `nf` was spent (same field element, different bytes); `nf + r` as the first spend; recipient halves `≥ r` (unreachable in the pool: each half is 16 key bytes, `< 2¹²⁸ < r`; the check is exercised by the circuit, CR6) |
| PR6 | exact lamports (refinement) | pool −denom, recipient +denom | recipient account = pool account; recipient not writable |
| PR7 | compute | withdraw ≤ 200k CU (estimate ≈ 122k for the curve ops) | — (measured, not proven) |
| PR8 | entrypoint: exactly one shape per instruction (Phase 5, owner decision: exact account counts). Deposit = **exactly 3** accounts `[pool, depositor, System program]` and 33 data bytes `0 ‖ c`; withdraw = **exactly 2** accounts `[pool, recipient]` and 417 bytes `1 ‖ nf ‖ proof`. Errors: fewer than 2 accounts `NotEnoughAccountKeys`; more than 3 `InvalidArgument`; data that does not match the account count (empty, unknown tag, wrong length, the other instruction's tag) `InvalidInstructionData`; accounts in the wrong order fail the handler's own first check. Every refusal changes no balance and no data | a deposit and a withdrawal of exactly that shape | empty data (3 and 2 accounts); unknown tag (2, 255) at either length; deposit data 32 / 34 bytes; withdraw data 416 / 418 bytes; deposit's tag with withdraw's shape and the reverse; 0 or 1 account; a deposit with a 4th account; a withdrawal with a 3rd or a 4th account (today accepted, the extras ignored); deposit accounts as `[depositor, pool, sys]` (`IllegalOwner`) and `[pool, sys, depositor]` (`MissingRequiredSignature`); withdraw accounts as `[recipient, pool]` (`IllegalOwner`) |
| PR9 | solvency at the end of withdraw (Phase 5, defence in depth; owner decisions 2026-12-09 and 2026-12-10: rent dropped from the check). After paying out, withdraw reads back its own lamports and both counters from the pool account and requires `withdrawCount ≤ depositCount ≤ 8` and `lamports ≥ denom × (depositCount − withdrawCount)`; otherwise custom error 11, and the transaction reverts. Rent is not part of the check: the runtime enforces rent-exemption itself (a transaction that leaves the account below the cluster's current minimum fails), and that minimum changes (SIMD-0437, §5). A pool that falls short can be topped up by anyone (a System transfer into it). Unreachable through the program's own deposits and withdrawals: each moves exactly `denom` (PR6); tested, not proven. It guards against some bugs below the Lean source (a miscompiled payout, for one); not against a miscompiled check, or a loader that misplaces the lamports field | every withdrawal in PR1–PR8; after each withdrawal the pool holds exactly what it was created with + `denom × (dc − wc)`; a pool preloaded with today's mainnet/devnet rent-exempt minimum for 528 bytes (1,689,200, SIMD-0437 stage 3) + `2·denom` withdraws; the underfunded pool below, after a top-up of 1 lamport, withdraws and then holds exactly `denom` | a pool preloaded at genesis (test only, `solana-test-validator --account`) holding 2 real commitments, no withdrawals and `2·denom − 1` lamports. A withdrawal with a valid proof fails with 11 and changes no balance and no data. The runtime's own rent check would not catch it: the pool stays rent-exempt |

### 4.7 Circuit rules (Phase 4c step 2, `circuit/`, arkworks 0.5; tested, not proven)

`H(a, b) = poseidonperm_x5_255_3([0, a, b])[1]` (BLS12-381 scalar field, reference parameters; §6 decision 9).
`com(x) = H(1, x)`, `nf(x) = H(2, x)`. Public inputs, in this order, each a 32-byte big-endian scalar `< r`:
`slot[0..8]`, `depositCount`, `nullifier`, `recipient[0..16]`, `recipient[16..32]` (12 in all; a half is its 16
bytes in the low half of the scalar, as the Foundation's `address_halves`). Witness: `x`, index `i`.

| # | Rule | Must succeed | Must fail (no valid proof, or the proof does not verify) |
|---|---|---|---|
| CR0 | toolchain compatible with the deployed verifier | the Foundation's vector reproduced byte for byte (proof, inputs, key) from their circuit and seed | — |
| CR1 | `H` is the reference Poseidon | `H(1, 2)` = `0x51f3…ddc4` (reference test vector, `perm([0,1,2])[1]`) | — |
| CR2 | membership: `slot[i] = com(x)` with `0 ≤ i < 8` | honest proof for each filled slot | commitment not in the list; wrong secret |
| CR3 | `i < depositCount` | `i = depositCount − 1` | `i ≥ depositCount` (even if `slot[i]` holds `com(x)`) |
| CR4 | an empty slot (`0`) is never a member: `com(x) ≠ 0` enforced | — | a claim on a slot holding `0` (even with `depositCount` covering it) |
| CR5 | `nullifier = nf(x)` | honest proof | wrong nullifier (e.g. `nf(x) + 1`, or another note's `nf`) |
| CR6 | recipient bound, each half `< 2¹²⁸` | honest proof | proof made for recipient A checked with recipient B |
| CR8 | CR2–CR6 hold for **arbitrary** witness assignments, not only for the honest generator's (fuzzed against the circuit's own R1CS matrices, `circuit/tests/fuzz.rs`) | the honest assignment satisfies the matrices; the matrix check agrees with arkworks' `is_satisfied` | for each bad statement (a note not in the list, CR2; `i ≥ depositCount` with `slot[i] = com(x)`, CR3; a claim on a `0` slot covered by `depositCount`, CR4; nullifier `nf(x) + 1`, CR5; a recipient half `2¹²⁸` or `r − 1`, CR6): 1,000 uniformly random witness vectors; 2,000 mutations (1–3 variables set to a random value, 0, 1, −1, 2 or ½) of each of two base traces (the generator's trace of the bad claim, and the honest trace of the nearest valid statement); targeted assignments on the variables located in the trace (selectors: none set, two set, ½ + ½, 2 − 1; the 3 range bits of `depositCount − i − 1`: all 8 boolean patterns and the non-boolean `b₀ = depositCount − i − 1`; the inverse behind `com(x) ≠ 0` set to 0, 1, −1, 2, ½ or a random value; 1–3 of `nf(x)`'s hash variables set likewise (`com` and `nf` are linear combinations of a Poseidon round's variables, not variables); a recipient half as one non-boolean bit, or 128 one-bits): none satisfies. Negative control: dropping the one row the CR3 non-boolean attack violates (the booleanity of `b₀`) makes it satisfy. Out of a fuzzer's reach: a consistent Poseidon trace with a chosen output (a preimage of 0, a second preimage of `nf(x) + 1`); those rest on Poseidon |
| ZK1 | fresh blinding: Groth16's `(r, s)` from the OS CSPRNG (`OsRng`) on every proof | 4 proofs of one witness: pairwise different `A`, `B` and `C`, all verify | — |
| ZK2 | the witness never leaves the prover | — | any secret `x` (32-byte BE/LE, Montgomery form, its 31 source bytes, decimal), the preimages `1‖x` and `2‖x`, or the withdrawn index found in a proof, `circuit/vectors/withdraw.json` or `Smoke/Withdraw.lean` |
| ZK3 | the prover takes no seed | `crate::prove` uses `OsRng`; the setup seed feeds only `export::setup` | a proof equal to one from a `StdRng` seeded with the setup seed or 0..15; any other Groth16 `prove` call in the crate (except the Foundation's own vector, CR0) |
| CR7 | output format §9.5 (RESEARCH) | proof `−A‖B‖C` (384 B), key `α‖β‖γ‖δ‖ic[0..=12]` (1,920 B), 12 × 32 B inputs; one real proof accepted on `solana-test-validator` by a Lean verifier with this key | the same proof with another recipient, on the validator |

---

## 5. What this project does **not** prove (stated up front)
* **Privacy/anonymity** (which deposit was withdrawn stays hidden). This needs the zero-knowledge property, which
  is outside the model. The anonymity set is at most 8.
* **"Only the depositor can withdraw their note."** That is a *knowledge* property (whoever makes a proof knows the
  secret), stronger than A1. Front-running is prevented by binding the recipient (P3), not proven against a
  malleable proof system.
* **Post-quantum security of P4.** P4 rests on A1, which for the deployed verifier is Groth16's soundness over
  BLS12-381: a classical, pairing-based assumption, **not post-quantum**. An attacker who can compute discrete
  logarithms (for example with a large quantum computer) could forge proofs, so P4 would fail. P1–P3 hold for any
  verifier, so they are unaffected; P2 still bounds what the pool pays out in total. A2 (binding of the Poseidon
  commitment) is a hash assumption, not a discrete-log one. Moving to a post-quantum verifier (§5 future work)
  changes no theorem, because the verifier is a parameter.
* **Individual safety without A1/A2.** P2 is about the pool as a whole. **If the proof system breaks, notes can be
  stolen** (an attacker withdraws other people's deposits) **while P2 still holds**: the pool never pays out more
  than it took in, but it may pay the wrong people. Each user's safety rests on P4, so on A1/A2.
* **The circuit's correctness** (A3), tested only.
* **Zero knowledge of the proofs.** It rests on arkworks' Groth16 blinding with fresh, secret randomness `(r, s)` for
  every proof (`OsRng`; rules ZK1–ZK3), and on the trusted setup's toxic waste being unknown, which the demo setup's
  public seed does **not** give (T5). Tested, not proven. The demo vector's secrets are public test data in
  `circuit/src/export.rs`; they are not in any exported file (ZK2).
* **Liveness** (an honest user can always withdraw) is **still not proven**. Known lock-up vectors:
  * *non-canonical commitment* (`c ≥ r` stored at deposit would make every later withdrawal fail): **handled**
    by the deposit check in R (§4.3) and the must-fail test in PR1
  * *duplicate commitment* (the second deposit of the same `c` could never be withdrawn): **handled** by the
    deposit check in R and PR1
  * *zero commitment* (indistinguishable from an empty slot): **handled** by the deposit check in R and PR1
  * *stale proofs*: any deposit between proving and withdrawing invalidates the proof (re-prove). Not handled
    (Option D declined)
  * *capacity*: 8 deposits ever, then the pool accepts no more (by design)
* **The entrypoint's dispatch** is proven for the Lean source (Phase 5, `Pool/Dispatch.lean`): every successful run
  of the entrypoint is a successful run of exactly one handler, on lean-svm's parsed accounts and the instruction's
  fields, from the same state (`entrypoint_ok`): exactly 3 accounts, 33 bytes and tag 0 for deposit; exactly 2, 417
  bytes and tag 1 for withdraw; so any other count, length or tag errors (`entrypoint_count`, `entrypoint_tag2`,
  `entrypoint_tag3`). Conversely such an input runs exactly that handler (`entrypoint_deposit`,
  `entrypoint_withdraw`). Malformed instructions are tested on the validator (PR8). **Not proven:** that lean-svm's
  parser finds the accounts where the loader puts them (its own soundness theorems give non-duplicate full entries
  and the count, not the layout T4 that R assumes), and everything about the bytecode.
* **The deployed verifier routine meets A3 only in part: its frame is proven, its answer is tested.** The
  independent review (2026-12-09) found that the first deployed `Groth16.verify` kept its scratch on the stack, so it
  could not meet A3 as R states it (A3 quantifies over every state and pointer, with no hypothesis on the stack
  pointer). Fixed (owner decision, option 1; SPEC, A3 and R unchanged): the routine now keeps its 2,980 bytes of
  scratch at a fixed heap address (`Groth16.scratch`, `0x300001000`, below the input region, as deposit's CPI buffer)
  and fails with custom error 10 unless the pool's 528 data bytes, the nullifier, the key and the proof all lie in the
  input region. Proven in `Pool/VerifierFrame.lean`: every successful run changes no byte at or above `inputStart`
  and no field but memory (`verify_frame`, A3's frame half, for every state and pointer); a successful run had its
  four inputs in the input region, so apart from the scratch (`verify_inputs_apart`); the guard never refuses the
  pointers withdraw passes under T4's `WithdrawLayout` (`guard_of_layout`); and A3 for the deployed
  routine follows from its answer half alone (`a3_of_answer`). **Not proven:** that its answer is `V.verify` of the
  decoded inputs (the Groth16 arithmetic, the syscalls' curve functions, the verifying key, the circuit); that is
  tested on the validator (PR4, PR5, `scripts/test-pool.sh`). So R and the history corollary cover the deployed
  withdraw **given** that answer half, and no longer rest on an unsatisfiable hypothesis. (The A3 row of §2's trust
  table still reads "hypothesis of R, plus tests"; that table is frozen and left as is: this bullet is the current
  account of A3 for the deployed routine.) Lean has no successful run of the deployed routine (its curve functions
  are opaque), so `verify_frame` and `a3_of_answer` have no Lean witness for it; its successful runs are shown on
  the validator only (PR4, PR6).
* Compute limits (tested: PR7), and bytecode equivalence for the pool: **NOT PROVEN** (on a 5 GB machine the check
  did not finish loading the build: stopped at 50 min with Lean at 4.3 GB; and lsk's sBPF model has no curve
  syscalls, so it cannot succeed as is; docs/UPSTREAM-ISSUES.md).
* **Rent and the solvency check (PR9; owner decision 2026-12-10: rent dropped from the check).** Up to v0.2.0
  the check also required a hard-coded `rentPool` = 4,565,760 lamports, the 528-byte rent-exempt minimum at 6,960
  lamports per byte, because our lean-svm cannot read the Rent sysvar. That figure was already out of date: SIMD-0437's
  document said status "Idea", but its stage 3 (2,575 lamports per byte) is active on mainnet since epoch 1110 and on
  devnet since epoch 1222 (checked 2026-12-10), so the 528-byte minimum is 1,689,200, and a pool created at it refused
  every withdrawal (error 11) until topped up. The check now leaves rent to the runtime, which refuses any transaction
  that leaves the pool below the cluster's current minimum. Later stages (1,322 and 696 lamports per byte, inactive on
  2026-12-10) or a reset to 6,960 (SIMD-0438) change nothing for the program. That the check never fires for an honest
  pool is tested, not proven.

### 5.1 Future work, not built

* **A multi-transaction verifier** (for example a STARK, whose proof does not fit one transaction even at v1's
  4,096 bytes; RESEARCH §8.2). Its proof would be uploaded in chunks over several transactions, then checked. To
  keep P3/P4's binding, the design must: keep the proof buffer in a PDA seeded by the **signer and the nullifier**,
  so no one else can write a chunk into it (a swapped chunk makes the final check fail, it cannot change whose proof
  it is); and keep the **recipient a public input** of the proof, so a front-run of the last step can only pay the
  recipient the proof binds. Not built; nothing in this project models or proves it.

---

## 6. Owner decisions (2026-12-08)
1. P1–P4, V1, V2 approved; **V3 added** (vault authorization); **canonical-deposit rule added** to R and PR1.
2. A1/A2 stay hypotheses (structure of `Prop`s); no axioms.
3. N = 8, denom = 0.1 SOL, no admin, no init.
4. Option D: **no**.
5. §4.3 R gets its own approval round, in Lean, before any Phase 4 code. **Approved and frozen 2026-12-09**, with T6
   and decisions: R per handler (entrypoint dispatch tested only; Phase 5 will try a dispatch theorem), routine may
   use memory below the input region, P1–P4 corollary with the program, (b) with the accept-all verifier.
6. elan approved now; Solana CLI 4.x at the start of Phase 3 (current version recorded first).
7. NV3a binder fix (type-check), as proposed.
8. Clarifications: P2 = pool-level solvency only; the `< r` check is part of the concrete `verify` (P1 is about
   bytes); deposit rejects `c = 0` and duplicate commitments (in R and PR1).
9. Circuit toolchain: arkworks 0.5 (`ark-groth16`, `ark-bls12-381`, `ark-r1cs-std`, `ark-crypto-primitives`),
   Poseidon reference parameters `poseidonperm_x5_255_3`, exact versions pinned in `Cargo.lock` (2026-12-09).
10. T7 added to the trust list (2026-12-09): the fork's curve-syscall model matches Agave 4.4.2, checked by reading
    source and by validator tests, not proven; with its three modelling choices and the open MUL question (§2).
