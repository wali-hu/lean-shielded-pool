# Phase 1: Research

> **Updated 2026-12-08 for the owner's addendum** (BN254 declared insecure; verifier must be abstract;
> lsk as main candidate; non-vacuity rule; NOT PROVEN reporting). **§8 replaces the BN254 parts of §3, §5 and §6;
> those sections are kept as the original record.**

Date: 2026-12-08. Every repo below was cloned and read at the commit shown. Nothing from these repos was built or run.
Claims I could not check myself are marked **(unverified)**.

---

## 0. Summary

* **Writing Solana programs in Lean 4 works today.** Toly's [`lean-svm`](https://github.com/aeyakovenko/lean-svm)
  compiles a subset of Lean to sBPF v3 `.so` files. Programs built with it run on mainnet: percolator-lean, and
  MidTermDev's Lean AMM.
* **The Lean Solana Kit (`lsk`) exists.** It lives in
  [`MidTermDev/lean-solana-kit`](https://github.com/MidTermDev/lean-solana-kit) (v0.2.0), not in
  `lean-Solana-client`. It wraps lean-svm with proven building blocks and the commands
  `new/build/test/prove/deploy/verify`.
* **Current plan (§8.6):** lsk v0.2.0 (main) on toly's lean-svm. The proof verifier is a **Lean parameter**: the
  pool's theorems hold for any verifier that meets the stated soundness assumption. The deployed verifier is
  **Groth16 over BLS12-381**, through the curve syscalls `sol_curve_group_op` and `sol_curve_pairing_map`
  (SIMD-0388, active on mainnet and devnet). lean-svm doesn't support them yet, so Phase 4 adds them in a small,
  documented fork of lean-svm. **No BN254** (declared insecure by Ethereum Foundation researchers on 2026-12-06, §8.1):
  no `alt_bn128`, no `sol_poseidon`, no on-chain hashing. The Phase 3 vault needs no fork.
* **Fallback:** the verifier as a separate program reached by CPI. The theorems don't change.
* **Environment:** Lean 4.36.0 is installed through elan. Solana CLI is 3.0.13, but sBPF v3 needs 4.x (the switch is
  approved for the start of Phase 3). Rust 1.96 is enough unless we use `lsk test` (needs 1.97.1+, optional).

---

## 1. Lean 4: what you need to read and write theorem statements

You don't need either book cover to cover. Read these chapters, in this order:

| # | Book · chapter | Why we need it |
|---|---|---|
| 1 | [FPIL · Getting to Know Lean](https://lean-lang.org/functional_programming_in_lean/Getting-to-Know-Lean/#getting-to-know) | `def`, types, `structure`, `inductive`, pattern matching: how our program state is written |
| 2 | [TPIL · Propositions and Proofs](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/#propositions-and-proofs) | `Prop`, `theorem`, `→` as "implies", `∧`, `∨`, `¬` |
| 3 | [TPIL · Quantifiers and Equality](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/#quantifiers-and-equality) | `∀`, `∃`, `=`: every safety property is a `∀` statement |
| 4 | [TPIL · Tactics](https://lean-lang.org/theorem_proving_in_lean4/Tactics/#Theorem-Proving-in-Lean-4--Tactics) | `intro`, `cases`, `simp`, `omega`, `rw`, `exact`: how proofs are written |
| 5 | [FPIL · Monads](https://lean-lang.org/functional_programming_in_lean/Monads/#monads) | lean-svm programs are `do`-blocks in the `SolanaM` monad (a computation that can fail) |
| 6 | [TPIL · Induction and Recursion](https://lean-lang.org/theorem_proving_in_lean4/Induction-and-Recursion/#induction-and-recursion) | "for every sequence of transactions …" is proved by induction on the list of transactions |
| 7 | [TPIL · Structures and Records](https://lean-lang.org/theorem_proving_in_lean4/Structures-and-Records/#structures-and-records) | state records, and **assumptions bundled as a structure** (§2.4) |
| 8 | [TPIL · Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/#axioms-and-computation) | `propext`, `Classical.choice`, `Quot.sound`, and why adding axioms is dangerous |

Optional: [FPIL · Interlude: Tactics, Induction, and Proofs](https://lean-lang.org/functional_programming_in_lean/Interlude___-Tactics___-Induction___-and-Proofs/#tactics-induction-proofs),
and the [Lean language reference](https://lean-lang.org/doc/reference/latest/) to look up syntax.

Ideas the rest of the project relies on:

* **A theorem is a type, and its proof is a value of that type.** If the file compiles, the kernel has checked every
  step.
* **`sorry`** is a placeholder that makes any statement "pass". The build only warns about it. `lsk prove` and our CI
  must reject it.
* **`#print axioms foo`** lists every axiom a theorem depends on. The standard three (`propext`,
  `Classical.choice`, `Quot.sound`) are fine. Anything else is a trust assumption that must be on our approved list.
* **Partial correctness.** Our theorems have the shape "*if* the instruction returned `ok` with new state `s'`,
  *then* property P holds of `s'`". They say nothing about runs that fail, because Solana rolls back failed
  transactions.

---

## 2. The Lean-on-Solana repos

### 2.1 [`aeyakovenko/lean-svm`](https://github.com/aeyakovenko/lean-svm): the compiler (toly)

Commit `d27a8bf` (2026-12-08), Apache-2.0, Lean `v4.36.0`, marked "educational & research, not audited".

* **What it does:** it compiles Lean programs written in the `SolanaM` monad straight from Lean's internal IR (LCNF)
  to a **sBPF v3 ELF `.so`**, with no LLVM, no heap and no C runtime. `lake exe lean-svm build Mod Mod.entrypoint -o x.so`.
* **How the ELF is emitted:** the pipeline is Lower → SSA Optimize → RegAlloc → CodeGen → Peephole → `SBPF.ELF`. The
  ELF linker is written in Lean too (`e_flags = 3`, static syscalls hashed with Murmur3, deterministic output). The
  `--certify` flag skips the unverified peephole pass and runs translation validators. Their soundness is proven.
* **Programming model:** a program is `def entrypoint (input : Ptr) : SolanaM Unit`. The Lean model of state is
  `SvmState`: memory as a function from addresses to bytes. Syscalls are `@[noinline]` Lean functions
  (`sysSha256`, …) that the compiler recognises **by name** (`LeanSVM/Compiler/Lower.lean`) and turns into a
  `syscall` instruction.
* **Supported syscalls (15):** `sol_log_`, `sol_log_64_`, `sol_log_compute_units_`, `sol_memcpy_`, `sol_memset_`,
  `sol_memcmp_`, `sol_sha256`, `sol_keccak256`, `sol_get_clock_sysvar`, `sol_get_rent_sysvar`,
  `sol_set_return_data`, `sol_get_return_data`, `sol_create_program_address`, `sol_try_find_program_address`,
  `sol_invoke_signed_c`. **No `sol_alt_bn128_group_op`, no `sol_poseidon`.** I checked this by grep. Adding one means
  editing the intrinsic tables in `Lower.lean` (about 4 places), adding a model function in `Runtime.lean`, and
  adding a case to `solanaSyscallSem` in `CompileProofs.lean`.
* **Proofs:** the README claims 1,899 theorems with no `sorry`, using only the standard 3 axioms. The proof library
  `LeanSVM.Verify` covers memory frames, CPI models and multi-transaction "chain" traces. Its own note: most example
  theorems are about Lean helper functions, not about the compiled binary.

### 2.2 [`aeyakovenko/lean-svm-jit`](https://github.com/aeyakovenko/lean-svm-jit)

Commit `2026-12-07`. A sBPF → x86-64 JIT and a LiteSVM replacement, with Lean proofs of its encoder and lowering.
**It is a runtime, not a way to write programs, so it is not relevant to us** beyond showing toly's style.

### 2.3 [`aeyakovenko/percolator`](https://github.com/aeyakovenko/percolator) and [`percolator-cli`](https://github.com/aeyakovenko/percolator-cli)

* `percolator` is a **Rust** perps risk engine, proven with **Kani** (bounded model checking). It also has Lean
  statements under `proofs/aristotle/` that describe the Rust code through a MIR→Lean translation (`Rust2Lean`, Iris).
  This is a different approach: Rust code, Lean specs.
* `percolator-cli` is the TypeScript client for **[`percolator-lean`](https://github.com/aeyakovenko/percolator-lean)**.
  That is a perps DEX **written in Lean and compiled with lean-svm**, live on mainnet with a bug bounty (round 5,
  2026-12-07). This is the best current example of how toly writes Lean programs and proofs:
  * the program logic lives in `Percolator/*.lean`, and the proofs live in `Percolator/Verify/*.lean` (128k lines, 38 modules)
  * a build-time **hygiene check** fails `lake build` if any theorem uses `sorry`, `native_decide`, `bv_decide` or a
    non-standard axiom
  * **crypto and runtime assumptions are written as a `structure` of hypotheses** (`PercolatorTCB` in
    `Verify/Assumptions.lean`), passed into the theorems that need them. They are **not** Lean `axiom`s.
  * lean-svm even proves that the naive assumption "PDA derivation is injective" is **false**
    (`not_global_pda_injective`, a pigeonhole argument). This is a direct warning for us: "the hash is injective"
    stated as a global `axiom` over all inputs would be false and would make Lean prove anything.

### 2.4 [`MidTermDev/lean-solana-kit`](https://github.com/MidTermDev/lean-solana-kit): this is "lsk"

v0.2.0 (commit `490190a`, 2026-12-06), Apache-2.0, Lean `v4.36.0`, pins lean-svm at `0b534f9`.

* **Kit:** proven building blocks (`requireSigner`, `requireWritable`, `requireOwner`, `checkedAdd64`, `moveLamports`,
  PDA helpers, System and Token CPIs). Each one is an ordinary `SolanaM` definition plus a theorem about what it does.
* **`lsk`:** `new` (creates a counter template with its proof and a test), `build` (checks proofs, then compiles),
  `test` (LiteSVM), `prove` (lists each theorem's axioms and fails on anything beyond the standard 3, then tries an
  **automatic bytecode proof** `Refines Built.x Program.entrypoint`), `deploy` / `verify` (these only print commands
  and never touch keys).
* **Limits of the bytecode prover:** it handles account checks, arithmetic and data reads and writes. It does not yet
  handle most loops or large programs. For those it reports `bytecode: NOT PROVEN` and the source-level theorems still
  hold. It does not know any syscall it isn't taught. Its sBPF model is **tested against Agave, not proven equal to
  it**, and has no compute meter.
* **Requirements:** Linux x86-64, elan, Node 18+, **Rust 1.97.1+** for `lsk test`, and **Solana CLI 4.x to deploy**
  (its docs say "3.x does not know sBPF v3").
* Template proof style (`templates/program/Program.lean`): the theorem `add_ok` reads "if `add … s = .ok u s'` then
  the user signed, the owner is right, `count s' = count s + amt` exactly, and no other byte changed".

### 2.5 [`MidTermDev/lean-Solana-client`](https://github.com/MidTermDev/lean-Solana-client)

Commit `8f37eb1` (2026-12-08). A **Solana validator written in Lean**, plus its compiler `leanc`, plus "Lean Verify"
(reproducible builds for Lean programs). Same author as lsk. **Not a tool for writing programs**, and not needed for
our build. Lean Verify could be useful later for a verified devnet build.

### 2.6 Others found while searching (not recommended as our base)

* [`solana-foundation/leanprover-solanalib`](https://github.com/solana-foundation/leanprover-solanalib): a Lean
  **model** of the Solana runtime and its crates, for proving things about **Rust** programs (Lean 4.34 + Mathlib).
  It does not compile Lean to sBPF.
* `asymmetric-research/lean-svm`: a Lean model of the sBPF v3 runtime. lean-svm proves its encoding equal to it.
* [`starkware-libs/starknet-privacy/lean`](https://github.com/starkware-libs/starknet-privacy/tree/main/lean)
  ([blog](https://starkware.co/blog/strk20-formal-verification/), 2026-07-23): **the closest prior art.** It is a Lean 4
  proof of a privacy pool's **protocol logic as a state machine** (no double-spend, exact accounting, notes can't be
  forged, …). They model the hash as a structure field `hash : List ℕ → ℕ` with an injectivity hypothesis `h_hash`.
  That hypothesis is satisfiable, because an injective function from lists of numbers to numbers exists, so it is an
  idealisation rather than an inconsistency. Their proofs are about a model, not the deployed contract.

---

## 3. Groth16 on Solana

**What Groth16 is.** A prover convinces a verifier that "I know a secret witness `w` such that circuit `C(x, w)`
holds" for public inputs `x`. The proof is 3 elliptic-curve points (A, C in G1; B in G2), 256 bytes uncompressed, on
the BN254 curve. The verifier needs a *verifying key* (vk) produced by a per-circuit trusted setup.

**Verification** ([`Lightprotocol/groth16-solana`](https://github.com/Lightprotocol/groth16-solana) v0.3.1,
`src/groth16.rs`, read at HEAD):

1. **Check every public input is `< r`**, the BN254 scalar field size (`is_less_than_bn254_field_size_be`). ⚠️ If
   skipped, `x` and `x + r` are both accepted. For us that would mean **one nullifier in two spellings = a
   double-spend**.
2. `vk_x = IC₀ + Σ xᵢ·ICᵢ`: one G1 multiply and one G1 add per public input.
3. **One pairing check** with 4 pairs (768 bytes): `e(−A, B)·e(vk_x, γ)·e(C, δ)·e(α, β) = 1`. The client sends
   **A already negated**, so the program does no field arithmetic.

**Syscall** (all three steps use it): `sol_alt_bn128_group_op(op, input_ptr, input_len, result_ptr) -> u64`, with
`op` = 0 (G1 add), 2 (G1 mul), 3 (pairing), big-endian. `sol_alt_bn128_compression` exists for compressed points, and
`sol_poseidon` for Poseidon hashing. groth16-solana states verification takes **under 200k compute units**, and the
syscalls have been active on mainnet since 1.18.

**Circuit tooling.** groth16-solana accepts **circom + snarkjs** verifying keys directly. Helius uses **gnark** (Go).

**What a Lean proof can and cannot say about Groth16:**

* It **cannot** prove Groth16 is sound. That is a cryptographic theorem about elliptic curves, far beyond this project.
* It **cannot** (in this project) prove the **circuit** is correct. An under-constrained circom circuit is the most
  common real-world ZK bug. **This is a proof gap we must list honestly.**
* It **can** prove: "*assuming* `verify(vk, x, π) = true` implies the relation R(x) that the circuit is meant to
  enforce, the program never double-spends and never pays out more than was deposited."

---

## 4. Helius Privacy Rings (public information only)

* **Status:** announced on mainnet on **2026-11-10**
  ([Helius blog](https://www.helius.dev/blog/solana-privacy-rings),
  [Solana Foundation](https://solana.com/news/solana-privacy-rings-bring-programmable-privacy-onchain)). Helius's
  developer docs still say "beta, devnet only" in places ([docs](https://www.helius.dev/docs/privacy.md)). The two
  sources disagree.
* **Source:** [`helius-labs/zolana`](https://github.com/helius-labs/zolana), Apache-2.0. Audits by Certora, OtterSec
  and ZK Security are in `audits/`. Helius says **formal verification is underway (unverified)**.
* **Structure** (from `docs/spec.md` and `docs/properties.md`):
  * one on-chain program, the **SPP** (`programs/shielded-pool`), with instructions `deposit`, `transact`
    (transfer/withdraw), `merge`, ring variants and tree updates
  * a **UTXO model**: `utxo_hash = Poseidon(domain, tree_id, asset, amount, data_hash, ring_hash, owner_utxo_hash)`,
    appended to a **UTXO Merkle tree**
  * **nullifier** = `Poseidon(utxo_hash, blinding, nullifier_secret)`, inserted into a **nullifier queue**, then
    batched into an **indexed nullifier Merkle tree** by a "forester"
  * **Groth16 via `groth16-solana`**, gnark circuits, on-chain **`sol_poseidon`**, and all public inputs folded into
    **one** public input `public_input_hash` (a Poseidon hash chain)
  * the default ring hides amounts and asset types but not addresses. Policy rings add anonymity and auditors.
* **Their properties list** (`docs/properties.md`) includes: per-asset balance conservation, nullifiers are unique
  and can't collide with dummies, inclusion proofs for inputs, a deposit transfers exactly the deposited amount, and
  "a nullifier can only be inserted once". **Our three properties are a small subset of theirs.**
* **toly's Nov 25, 2026 note** suggesting Rings could be rebuilt in Lean: a **reply in a Mert/Helius thread** on X,
  not a standalone post (owner). **Unverified**: link to be added by the owner.

---

## 5. Toolchain options

| | **A. lsk + lean-svm, plus a fork adding `alt_bn128`** | **B. lsk + lean-svm, plus a CPI to a Rust verifier** | **C. Rust program + Lean model (solanalib / Aristotle style)** |
|---|---|---|---|
| On-chain code in Lean | **all of it** | all except Groth16 (in a 2nd Rust program) | none (it's Rust) |
| Changes the compiler | yes: 1 syscall, about 6 small edits | no | n/a |
| Groth16 assumption sits at | a syscall result | a CPI result + the pinned verifier program id | the Rust crate |
| Programs to deploy | 1 | 2 | 1 |
| Lean you learn | the most | a lot | specs only |
| Fits "written in Lean 4" | ✅ | mostly | ❌ |
| Main risk | our fork's new intrinsic is in the trusted base, and must be tested hard on a validator | lean-svm's CPI model is built for System/SPL, so a generic-program CPI needs its own assumption | doesn't meet the goal |

Not considered: Solanalib alone and Asymmetric Research's lean-svm alone. Both are **models for verifying** programs
and cannot **compile** Lean programs.

---

## 6. Recommendation: **Option A**

**Use lsk (lean-solana-kit v0.2.0) on top of toly's lean-svm, with one documented addition to a small fork of
lean-svm: the `sol_alt_bn128_group_op` syscall.**

Reasons:

1. **It is the only path where the whole program is Lean**, which is the point of the project and of toly's idea.
   lean-svm is toly's own compiler. lsk is the most complete "write → prove → test → deploy" workflow on top of it.
2. **lsk gives us Kit's proven checks** (signer, owner, writable, overflow-checked math, lamport moves) and an
   **axiom gate** (`lsk prove` fails on `sorry` or extra axioms). That is exactly what rule 3 needs.
3. **The fork is small and contained.** One syscall, the same shape as `sysSha256` (3–4 pointer and length
   arguments, writes a result buffer). In Lean we model it as an **opaque function of its input bytes**. This adds
   no axiom, because Lean knows nothing about what it returns. The Groth16 assumption then lives in **one** clearly
   named hypothesis, not hidden in the compiler.
4. **Proven in production:** percolator-lean and Lean AMM run on mainnet from lean-svm builds. sBPF v3 is live.
5. **Fallback:** if the fork turns out harder than expected, we switch to Option B without changing the Lean program
   logic or the theorems. Only how `verifyProof` is carried out changes.

### 6.1 Design consequences for Phase 2 (to decide in the spec, not now)

* **On-chain hashing available without more forking: SHA-256 and Keccak only.** Poseidon would need a second
  syscall. A minimal design can avoid on-chain hashing completely, for example with a small fixed-size commitment set
  passed as public inputs, or a SHA-256 tree of small depth. I'll lay out the choices in the spec.
* **Assumptions will be a `structure` of hypotheses** (toly's `PercolatorTCB` style and StarkWare's `h_hash` style),
  not global `axiom`s. That way `#print axioms` stays at the standard 3 and every assumption sits visibly in each
  theorem's statement. If you prefer literal `axiom` declarations, I'll list each one, but they carry the risk shown
  in §2.3.
* **Public inputs must be checked `< r`.** This goes into the spec as an explicit rule, because of the double-spend
  risk in §3.
* **SOL only** (no SPL tokens) keeps the first version small.

### 6.2 What will be proven vs. trusted (known proof gaps, up front)

| Layer | Status in this project |
|---|---|
| Program logic (Lean source): no double-spend, withdrawn ≤ deposited, only a valid proof withdraws | **proven** (target) |
| Groth16 soundness and our circuit's correctness | **assumed**, as named hypotheses. The circuit is tested, not proven |
| `alt_bn128` syscall behaviour | **assumed** (opaque in the model, tested on a validator) |
| lean-svm compiler (Lower.lean, peephole unless `--certify`), **plus our fork's new intrinsic** | **trusted** |
| Compiled bytes refine the Lean source | **proven for the Phase 3 vault if `lsk prove` reaches it**. Likely **NOT PROVEN** for the pool (new syscall and loops are outside the auto-prover) |
| lsk's sBPF model = Agave | **trusted** (tested by them, not proven) |
| Compute limits, memory faults | outside the model |
| Trusted setup | a local single-party setup is **insecure by design**, for a PoC only |

### 6.3 Setup needed (your approval needed: these install or replace tools)

1. **elan** (Lean's installer, user-level in `~/.elan`). It downloads Lean 4.36.0 on first build.
2. **Agave / Solana CLI 4.x** (latest stable `v4.4.2`, released 2026-11-27) **replacing your 3.0.13**. This is
   needed so `solana-test-validator` can load sBPF v3. ⚠️ It changes the `solana` your other projects (phantom) use.
   `agave-install init <version>` can switch back. Whether 4.x's test validator runs sBPF v3 with default features is
   **to be confirmed in Phase 3**, as the first thing we do.
3. **Phase 4 only:** `circom` + `snarkjs` (Node is already v24) and a public Powers-of-Tau file.
4. **Optional:** Rust 1.97.1+ (`rustup update`) if you want `lsk test`'s LiteSVM runs as an *extra* fast check. Your
   rule 4 is met by `solana-test-validator`. LiteSVM is not a mock (it runs Agave's own code), but it isn't a
   validator either.

### 6.4 Testing plan (rule 4)

Every phase ends with the compiled `.so` deployed to a local **`solana-test-validator` (4.x)** and driven by a small
TypeScript or Rust client over RPC, including the "must fail" cases. Devnet runs come at the end (Phase 6), with a
fresh throwaway keypair that you create.

---

## 8. Addendum (2026-12-08): BN254 is out, the verifier is a parameter

### 8.1 What happened

On **2026-12-06** Ethereum Foundation researchers published a warning that **BN254 (alt_bn128) should be treated
as insecure, including against classical attackers** ([EF blog](https://blog.ethereum.org/en/2026/12/06/bn254-security-warning),
as linked by the coverage; I could not open the primary post itself. Coverage:
[Solana Compass](https://solanacompass.com/news/ethereum-foundation-warns-bn254-is-insecure-what-it-means-for-solanas-zk-compression-and-groth16-apps),
[CryptoTimes](https://www.cryptotimes.io/2026/12/06/tornado-cash-at-risk-ethereum-foundation-calls-bn254-insecure-urges-user-withdrawals/)).
No practical attack has been published. On **2026-12-07** the Solana Foundation published BN254 → BLS12-381
migration examples ([`program-examples/cryptography/bn254-to-bls12-381`](https://github.com/solana-foundation/program-examples/tree/main/cryptography/bn254-to-bls12-381),
commit `afbb92d`), and I read them. Helius/Light had not responded as of 2026-12-08 (per Solana Compass).

Consequences for us:
* **Option A's `sol_alt_bn128_group_op` is dropped.** We will not build anything on BN254.
* **`sol_poseidon` is BN254-field Poseidon.** The hash itself is not what EF warned about, but its outputs are
  meant to feed BN254 proofs, and the migration guide moves it into the circuit. **We do no on-chain hashing at
  all** (see the design in SPEC.md), so this doesn't affect us.
* **Design rule (owner):** the pool's theorems hold for **any** verifier that satisfies the stated soundness
  assumption. In Lean, `Pool.Verifier` is a structure (`Proof` type + `verify` function). No curve appears in
  the model or in any theorem.

### 8.2 Proof verification options on Solana today that don't use BN254

Checked in Agave **v4.4.2** source (`syscalls/src/lib.rs`, `program-runtime/src/execution_budget.rs`), with feature
activation read directly from **mainnet and devnet RPC** (`getAccountInfo` on each feature id):

| Option | Syscalls / program | Active? | Cost (CU, Agave 4.4.2) | Fits our pool? |
|---|---|---|---|---|
| **Groth16 over BLS12-381** | `sol_curve_group_op`, `sol_curve_pairing_map` (+ `sol_curve_validate_point`, `sol_curve_decompress`), SIMD-0388, feature `b1sgUiJ3…PCQ` | ✅ mainnet (slot 425,952,004), ✅ devnet | pairing 25,445 + 13,023 per extra pair; G1 mul 4,627; G1 add 128. **4 pairs + 11 inputs ≈ 117k** | **Yes: drop-in replacement for BN254 Groth16.** Official example exists (Rust/pinocchio). Circuits: `circom --prime bls12381` + snarkjs (to confirm in Phase 4). Pairing-based: **not post-quantum** |
| **Ristretto / Ed25519 group ops** (Bulletproofs, Sigma protocols) | `sol_curve_group_op`, `sol_curve_multiscalar_mul`, `sol_curve_validate_point` (curve25519), feature `7rcw5U…7Ri` | ✅ both | MSM 2,303 base + 788 per point | Only for small statements (range proofs, discrete-log relations). A general circuit (membership + hashing) would cost far more than 1.4M CU. Transparent setup, **not post-quantum** |
| **ZK ElGamal Proof program** (native) | built-in program; re-enabled (feature `zkexuy…MN`) | ✅ both (re-enabled slot 424,224,000) | fixed per proof type | Fixed proof types for confidential transfers only (equality, range, validity). **Can't express "I know an opening of one of these commitments".** |
| **STARK / FRI (hash-based)** | `sol_sha256`, `sol_keccak256`, `sol_blake3` | ✅ | measured ≈ 249 CU per proof byte, so ≈ 1.1M CU for a 4.4 KB proof ([eprint 2025/1741](https://eprint.iacr.org/2025/1741)) | Transparent and **plausibly post-quantum**, but the proof is far bigger than one transaction (1,232 bytes), so it must be uploaded in chunks to an account, and it uses nearly a whole block's per-transaction CU. **Not feasible for a minimal PoC.** No production Solana STARK verifier found |
| Signature precompiles (Ed25519, secp256k1, secp256r1) | precompiles | ✅ | — | Signatures, not ZK proofs. Not applicable |

**Correction (2026-12-09): v1 transactions allow up to 4,096 bytes.** The STARK row's "1,232 bytes" is the limit
for legacy and v0 transactions (`PACKET_DATA_SIZE` = 1280 − 40 − 8 = 1232 in solana-sdk's `packet` crate). The v1
transaction format, SIMD-0385 (status: Activated), allows **4,096 bytes** ("transaction size | 4096 | 1232" in its
constraints table; also SIMD-0296, "Larger Transaction Size"), and solana-sdk's v1 message module sets
`MAX_TRANSACTION_SIZE: usize = 4096`. Checked in the SIMD repository and solana-sdk source, not on a cluster: the
activation slot and whether our local Agave 4.4.2 validator accepts v1 transactions are not checked here.
**Conclusion unchanged:** a ≈ 4.4 KB STARK proof still exceeds 4,096 bytes before any signature, account or
instruction overhead, so it still needs a chunked upload over at least two transactions, and its ≈ 1.1M CU still
uses nearly a whole transaction's budget. A multi-transaction verifier needs its proof buffer bound to one signer
(SPEC §5.1).

**Decision for the deployed demo: Groth16 over BLS12-381.** It is the only general-purpose option that fits in a
transaction today. Because the verifier is a parameter, moving to a STARK verifier later changes no theorem.

**What the BLS12-381 verifier does** (from the Solana Foundation `after/` example, `lib.rs`):
1. reject any public input ≥ the BLS12-381 scalar modulus `r` (`PublicInputNotCanonical`: "`s` and `s + r`
   give the same point")
2. `L = IC₀ + Σ xᵢ·ICᵢ` with `sol_curve_group_op(BLS12_381_G1_BE, MUL, scalar, point)` then `ADD`
3. one `sol_curve_pairing_map(BLS12_381_BE, 4, g1s, g2s, out)`. The output is a 576-byte Gt element, and the
   proof is valid iff it is **575 zero bytes followed by `0x01`**.
Points: G1 96 bytes, G2 192 bytes; proof 384 bytes uncompressed. Multiply and pairing check subgroup membership.

**Fork scope (replaces §6's one-syscall fork):** add **`sol_curve_group_op`** and **`sol_curve_pairing_map`**
(5 arguments each; lean-svm already supports 5-argument intrinsics) to lean-svm. Each is modelled as an
**opaque function of the input bytes**, adding no axiom. No BN254 syscall is added.

### 8.3 lsk (lean-solana-kit v0.2.0): the main candidate, and its known gaps

Read: README, CHANGELOG, `docs/getting-started.md`, `Spec/AUTO.md`, `Kit/*.lean`. Pinned in our `lakefile.toml`
by commit `490190a5da8e195a93a172203863c15a6e5abf7f` (= tag v0.2.0).

| Gap (from lsk's own docs) | Effect on us | What we do |
|---|---|---|
| `refine_auto` does not unfold Kit's `checkedMul64`, `moveLamports`, `copyKey` (getting-started §4; `libDefs` in `Spec/Auto.lean`) | a program built from them gets `bytecode: NOT PROVEN` | write the vault's lamport move with `AccountView.lamports`/`setLamports` + `checkedSub64`/`checkedAdd64` (all unfolded; lean-svm's Vault, which uses them, is proven automatically). Write the owner key with 4 `storeU64`, not `copyKey` |
| **Partial correctness only**: the theorem covers runs that finish | says nothing about runs that hit a fault | our theorems are all "if it succeeded, then …". Faults roll back on Solana |
| **No compute meter** in the sBPF model | a run that exceeds the CU budget is outside the theorem | compute is measured on the validator, not proven |
| sBPF model **tested against Agave, not proven equal** | trusted | listed in the proof-gap table |
| Loops: only the account walk, the division loop and the zeroing loop | the pool's nullifier/commitment scans → likely NOT PROVEN | record exactly where (rule 4). For small N, consider unrolling |
| Unknown syscalls: the prover only steps syscalls it models | **every pool build (BLS12-381 syscalls) will be NOT PROVEN at the bytecode level** unless we extend `Spec/Sbpf.lean` | record. Possible upstream issue |
| CPI theorems assume `CpiSeesContents` (argued from Agave, not proven) | the pool's deposit uses a System transfer CPI | listed as an assumption of the bytecode theorem only |

**The documented vacuity case.** lsk's CHANGELOG (v0.2.0) says that as released in v0.1.0–v0.1.3,
`CpiSeesContents` "was stated too strongly for any realistic handler to have it … A theorem assuming it therefore
said nothing about any run that makes a call under a realistic runtime". Lean AMM's bytecode theorem assumed it.
**Each proof was correct, but the hypothesis was unsatisfiable, so the theorem was empty.** Our non-vacuity rule
(below) is exactly the check that would have caught this.

### 8.4 Non-vacuity rule (owner), how we apply it

For **every** frozen theorem, the spec also freezes:
* **(a) a satisfiability witness**: a concrete, realistic run that meets *all* hypotheses (including the crypto
  assumptions, shown satisfiable by a concrete toy verifier), where the conclusion talks about something real (for
  example, withdrawals actually happened)
* **(b) a buggy program** (one realistic mistake) for which the theorem is **proven false**.
If (b) cannot be proven false, the theorem is reported as **vacuous**. Statements take the step function or handler
as an argument, so the *same* `Prop` is applied to the real and the buggy versions.

### 8.5 NOT PROVEN reporting (owner)

Every `lsk prove` result goes into `docs/UPSTREAM-ISSUES.md`: program, instruction, exit path or program counter,
the construct that blocked it (syscall, loop, Kit helper), time and memory, and the exact output. Those entries are
drafts for upstream issues, which you decide whether to file.

### 8.6 Revised recommendation

**lsk v0.2.0 (main) on toly's lean-svm, plus a small lean-svm fork that adds the two BLS12-381 curve syscalls, with
the verifier as a Lean parameter.**
* Phase 3 vault: **no fork needed** (no crypto). Aim for `lsk prove` → `bytecode: PROVEN`.
* Phase 4 pool: needs the fork. Source-level theorems (model + refinement) proven; bytecode **expected NOT PROVEN**
  and recorded.
* Fallback unchanged: the verifier as a separate program reached by CPI (for example the Solana Foundation's
  BLS12-381 example). Theorems unchanged.

## 9. Addendum (2026-12-09): circuit toolchain, exact byte format, lean-svm fork plan

Read for this section (primary sources, at the commits named): the Solana Foundation's
[`program-examples/cryptography/bn254-to-bls12-381`](https://github.com/solana-foundation/program-examples/tree/afbb92d6a6d00b94e240cc0cc1d1985474a6c8d2/cryptography/bn254-to-bls12-381)
(commit `afbb92d`, 2026-12-07: `groth16`, `poseidon`, `poseidon-onchain`, their `lib.rs` and `tests/vectors.rs`),
[SIMD-0388](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0388-bls12-381-syscalls.md),
snarkjs v0.7.6 `src/`, circom v2.2.3 `program_structure/src/utils/constants.rs`, gnark v0.16.5 and gnark-crypto
v0.22.0 (`ecc/bls12-381/marshal.go`, `ecc/bls12-381/fr/poseidon2/`), HorizenLabs `poseidon2`
(`plain_implementations/src/poseidon2/poseidon2_instance_bls12.rs`), and the Poseidon authors' reference test
vectors (`hadeshash/code/test_vectors.txt`). Nothing was installed.

### 9.1 Recommendation

**Circuit and prover: arkworks 0.5 in Rust** (`ark-groth16`, `ark-bls12-381`, `ark-r1cs-std`,
`ark-crypto-primitives` with its Poseidon CRH gadget), with **the Poseidon authors' reference parameters
`poseidonperm_x5_255_3`**. Reasons:
* It is exactly what the Foundation's BLS12-381 examples use to make their proofs and verifying keys
  (`groth16/after/.../tests/vectors.rs`, `poseidon/after/.../tests/vectors.rs`), so its serializer produces the
  byte format the verifier expects by construction (§9.5).
* Its Poseidon is checked against the authors' published test vector (§9.2), and the Foundation's on-chain
  BLS12-381 Poseidon (`poseidon-onchain`) is checked against both.
* No public phase-1 ceremony is needed for a demo: `Groth16::circuit_specific_setup` is a single-party setup (our
  T5, already "insecure, demo only").
* Rust 1.96 is already installed. It needs crates.io downloads (`ark-*` 0.5.0): **owner approval needed before
  adding them.**

circom + snarkjs works too, with more porting (§9.3); gnark works, with a different Poseidon2 (§9.4).

### 9.2 Poseidon / Poseidon2 over the BLS12-381 scalar field

`r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001` (255 bits). circomlib's Poseidon constants
are generated for BN254 and **must not** be reused with `--prime bls12381` (the Foundation's `groth16` README says
the same).

| Parameter set | Field | Width / rounds | Constants | Implementations |
|---|---|---|---|---|
| **Poseidon reference `poseidonperm_x5_255_3`** (authors: Grassi et al.) | BLS12-381 Fr | t = 3 (2 inputs), x⁵, R_F = 8, R_P = 57 | Grain LFSR (`find_poseidon_ark_and_mds` in arkworks) | arkworks `ark-crypto-primitives` (native + R1CS gadget); Foundation `poseidon-onchain` (sBPF, ~1.24M CU per hash) |
| Poseidon2, HorizenLabs reference | BLS12-381 Fr | t = 2, 3, 4 with R_F = 8, R_P = 56; t = 8 with R_P = 57; x⁵ | published constant tables (`poseidon2_instance_bls12.rs`) | HorizenLabs plain Rust implementation (no circuit gadget there) |
| Poseidon2, gnark default | BLS12-381 Fr | t = 2, R_F = 6, R_P = 50 | **derived by Keccak-256 from a seed** (`initRC`), so different from HorizenLabs | gnark-crypto native, gnark `std/permutation/poseidon2` gadget |
| Neptune (Filecoin) | BLS12-381 Fr | several arities | own generation, different constants | Rust (`neptune`) |

**Checked:** the reference vector for `poseidonperm_x5_255_3` (input `[0, 1, 2]`) gives element 1 =
`0x51f3e312c95343a896cfd8945ea82ba956c1118ce9b9859b6ea56637b4b1ddc4`, read directly from the authors'
`test_vectors.txt`, and the Foundation's test (`poseidon_matches_the_reference_vector`) asserts the same value for
both its sBPF code and arkworks.

Conventions to copy (Foundation `poseidon` README): the arkworks CRH starts from state `[0, a, b]`, returns
**element 1** (circomlib returns element 0), and does **not pad**, so `hash([7]) = hash([7, 0])`: always hash a
fixed number of inputs. For us: `com(x) = H(1, x)` and `nf(x) = H(2, x)` (domain tag + secret: exactly 2 inputs),
all inside the circuit. We do no on-chain hashing.

### 9.3 circom + snarkjs over BLS12-381

* **circom v2.2.3:** `--prime bls12381` is supported (`constants.rs`: `P_BLS12381` = r in decimal, checked equal).
* **snarkjs v0.7.6:** curve-generic. `getCurveFromName` accepts `bls12-381` / `bls12381` (`powersoftau new
  bls12-381 …`), and `groth16 setup/prove/verify` pick the curve from the field order (`getCurveFromR`), with no
  BN254-only branch in the Groth16 path. **So Groth16 over BLS12-381 is supported end to end.**
* **No public BLS12-381 `.ptau`** found: the well-known `powersOfTau28_hez_final_*.ptau` files are BN254 only, and
  the other BLS12-381 ceremonies I know of (Zcash Sapling, Filecoin, Ethereum KZG) are not published as snarkjs
  `.ptau` files and I found no converted one (not verified from their primary sources); the KZG ceremony also has no
  α/β powers, which Groth16's phase 1 needs. A demo would run its own `powersoftau new bls12-381` (single party, T5).
* **circomlib needs porting** (Foundation README): `AliasCheck`, `Num2Bits_strict`, `CompConstant`, `Sign` hardcode
  254 bits, and its Poseidon constants are BN254's. We would also have to write a converter from snarkjs's
  `proof.json` (decimal, Fp2 as `[c0, c1]`) to the byte layout of §9.5, including negating A.
* Verdict: works, but more porting and more places to get a constant wrong than arkworks.

### 9.4 gnark (Go)

* Groth16 over BLS12-381 is supported (`backend/groth16/bls12-381`).
* Point bytes: gnark-crypto's `RawBytes()` for G1/G2 is the Zcash uncompressed big-endian layout with
  `X.A1 ‖ X.A0` (same as SIMD-0388 `_BE`; flag bits are `0b000` for an uncompressed finite point), so conversion is
  simple. Its default `WriteTo` is compressed: use the raw form.
* Caveat (Foundation `groth16` README): circuits that use `api.Commit`, which gnark's range checks use internally,
  produce proofs whose verifier must also check a Pedersen commitment. The Foundation verifier (and ours) does not:
  such circuits must be avoided or the verifier extended.
* Poseidon2 here is gnark's own instance (§9.2), so off-chain hashing must also use gnark-crypto.
* Verdict: a good fallback if Go is preferred; arkworks is closer to the example we follow.

### 9.5 Exact format the Foundation's BLS12-381 Groth16 verifier expects

From `groth16/after/pinocchio/program/src/lib.rs` and `tests/vectors.rs`:

| Item | Bytes | Layout |
|---|---|---|
| G1 point | 96 | `x ‖ y`, each a 48-byte big-endian Fq; uncompressed, no flags (Zcash) |
| G2 point | 192 | `x.c1 ‖ x.c0 ‖ y.c1 ‖ y.c0` (Fp2 written `c1 ‖ c0`, each 48-byte big-endian) |
| Proof | 384 | `−A (G1) ‖ B (G2) ‖ C (G1)`: **the client negates A** (`groth16-solana` convention) |
| Public input | 32 each | big-endian scalar; the program rejects any `≥ r` (`PublicInputNotCanonical`) |
| Verifying key | 96 + 3·192 + 96·(n+1) | `alpha (G1) ‖ beta (G2) ‖ gamma (G2) ‖ delta (G2) ‖ ic[0..=n] (G1)`, compiled into the program; n = 12 for us → **1,920 bytes** |
| Instruction (example) | 1 + 384 + 32n | `0 ‖ proof ‖ inputs` (ours differs: the program builds the inputs from the pool account, §4.4) |

Verification steps: `L = ic[0] + Σ inputᵢ · ic[i+1]` with `sol_curve_group_op(BLS12_381_G1_BE = 0x85, MUL = 2,
scalar, point, out)` (**scalar first**) and `ADD = 0`; then `sol_curve_pairing_map(BLS12_381_BE = 0x84, 4, g1s, g2s,
out)` with `g1s = −A ‖ alpha ‖ L ‖ C` (384 bytes) and `g2s = B ‖ beta ‖ gamma ‖ delta` (768 bytes). Accept iff the
576-byte result is **575 zero bytes then `0x01`** (Gt identity, `_BE`: coefficients `c11 … c0`). SIMD-0388: ADD/SUB
check on-curve only, MUL and pairing also check the subgroup, at most 8 pairs.

Cost: measured 74,523 CU for 2 public inputs (Foundation, LiteSVM); each extra input adds one G1 MUL + one G1 ADD
(4,627 + 128 CU in Agave 4.4.2, §8.2), so 12 inputs ≈ 74.5k + 10 × 4.76k ≈ **122k CU**, as estimated in SPEC §4.4.

Recipient binding: the Foundation's `poseidon` example splits a 32-byte address into two public inputs, each the
16 bytes in the low half of a 32-byte big-endian scalar (`address_halves`). We use the same split (SPEC §4.4).

### 9.6 lean-svm fork plan (done in Phase 4c step 1; results in §9.8)

Goal: lean-svm can compile and model `sol_curve_group_op` and `sol_curve_pairing_map`, no new axiom.

1. **Model** (`LeanSVM/Runtime.lean`): two `@[noinline]` intrinsics in the style of `sysSha256`:
   * `sysCurveGroupOp (curveId groupOp leftPtr rightPtr outPtr : UInt64) : SolanaM UInt64`
   * `sysCurvePairingMap (curveId numPairs g1Ptr g2Ptr outPtr : UInt64) : SolanaM UInt64`

   Their meaning is two **`opaque`** Lean functions of the input bytes (`curveGroupOpFn : UInt64 → UInt64 →
   ByteArray → ByteArray → Option ByteArray`, `curvePairingFn : UInt64 → ByteArray → ByteArray → Option ByteArray`).
   `opaque` adds no axiom (`#print axioms` unchanged). `some out` writes `out` (96/192/576 bytes) at `outPtr` and
   returns 0; `none` returns 1 and changes nothing. Input lengths follow SIMD-0388 (G1 96, G2 192, scalar 32,
   pairs ≤ 8). Frame theorems like `sysSha256_spec`: only `[outPtr, outPtr + len)` changes.
   *Why opaque functions, not a field of `SvmState` like `cpiHandler`:* then the concrete `V.verify` can be
   *defined* with the same functions, and A3 for our routine becomes a theorem about the program (left unproven:
   the circuit, A1).
2. **Compiler** (`LeanSVM/Compiler/Lower.lean`): lower both to `.syscall (some res) "sol_curve_group_op" #[r0..r4]`
   and `"sol_curve_pairing_map"`, and add them to the two syscall lists (`n == ``LeanSVM.sysSha256 …`). sBPF v3
   calls syscalls by `murmur3_32(name)` (`SBPF/ISA.lean`), so the names are all that is needed.
3. **Check against Agave:** a small program calling each syscall on the Foundation's vectors
   (`groth16/after/.../tests/vectors/bls12_381.json`, 2 inputs), run on `solana-test-validator` 4.4.2 (feature
   `b1sgUiJ3…PCQ` must be active locally: verify), expecting the same accept/reject as the Foundation program.
4. **lsk bytecode prover** (`Spec/Sbpf.lean`): it steps only the syscalls it models, so pool builds stay
   **NOT PROVEN** unless the two syscalls are added there too (as upstream issues, per §8.5).
5. **Pinning:** fork `aeyakovenko/lean-svm` at the commit lsk v0.2.0 pins (`0b534f9`), and require the fork by commit
   in our `lakefile.toml`. To verify before relying on it: that Lake lets the root package's `require` of
   `lean-svm` override the one inherited from lsk (otherwise fork lsk too, changing only its manifest).
6. Not modelled: compute cost of the syscalls (lean-svm has no meter; measured on the validator, PR7).

### 9.7 Still to confirm (in Phase 4 work, not here)

* ~~That the local `solana-test-validator` 4.4.2 activates the SIMD-0388 feature by default.~~ **Confirmed** (§9.8).
* Whether `sol_curve_group_op` MUL itself rejects scalars `≥ r` (the Foundation checks in the program anyway; we do
  too, as part of `verify`). Still open; it does not matter for us since the program refuses them first.
* ~~The Lake override in step 5 of §9.6.~~ **Confirmed** (§9.8): no lsk fork needed.

### 9.8 Fork results (Phase 4c step 1, 2026-12-09)

**Lake override.** A root `[[require]] name = "lean-svm"` overrides the lean-svm lsk inherits: tested on a scratch
project requiring lsk plus a marked fork (the fork's marker constant evaluated); in our manifest lean-svm is now one
entry, `inherited: false`, URL the fork. lsk is unchanged.

**Fork:** https://github.com/wali-hu/lean-svm, branch `bls12-381-syscalls`, off `0b534f9`, pinned in `lakefile.toml`
at `47a3379`. Changes, `LeanSVM/Runtime.lean` and `LeanSVM/Compiler/Lower.lean` only:

* `Curve` constants (ids `0x84`/`4` pairing, `0x85`/`5` G1, `0x86`/`6` G2; ops ADD 0, SUB 1, MUL 2; sizes 96 / 192 /
  32 / 576; at most 8 pairs).
* `opaque curveGroupOpFn : UInt64 → UInt64 → ByteArray → ByteArray → Option ByteArray` and
  `opaque curvePairingFn : UInt64 → ByteArray → ByteArray → Option ByteArray`, as planned.
* `sysCurveGroupOp`, `sysCurvePairingMap` (`@[noinline]`) and the `curveGroupOp` / `curvePairingMap` wrappers,
  following Agave 4.4.2 (`SyscallCurveGroupOps`, `SyscallCurvePairingMap`): a valid call reads its inputs and returns
  `0` with the result written at `outPtr`, or `1` with nothing written; an unknown op on a BLS12-381 id, or a pairing
  id other than `BLS12_381_LE`/`_BE`, aborts (Agave `Err(InvalidAttribute)`, an `.err` in the model). More than 8
  pairs returns `1`. Modelled as abort although Agave would run them: the curve25519 ids (not used by us; no proof
  can rely on them succeeding). A result of the wrong length from the opaque function counts as `1`.
* Theorems `sysCurveGroupOp_spec`, `sysCurvePairingMap_spec`: the abort cases; the exact result as a function of the
  opaque function on the bytes read; frame (on `.ok rc s'` only `[outPtr, outPtr + len)` may change, every
  non-`mem` field is unchanged, `rc ≠ 0 → s' = s`; on `.err` nothing changes). Plus `writeBytes_only_mem`.
  `#print axioms`: `propext, Classical.choice, Quot.sound` only.
* Lowering: both to 5-register `.syscall` with the Agave names; listed as fallible (like `sol_invoke_signed_c`) and
  as syscalls in `containsSyscall`.
* **Modelling choices** (SPEC §2, T7, owner-approved 2026-12-09; from Agave's source and SIMD-0388, not tested on
  the validator): more than 8 pairs returns `1`; the curve25519 ids of `sol_curve_group_op` count as an abort; a
  result of the wrong length from the opaque function counts as failure (`1`, no write).
  **Open:** whether MUL itself rejects a scalar `≥ r` (we refuse such inputs before any curve call, so it does not
  matter for the pool).
* A finding: `opaque` without a value gets a compiled default that ignores some arguments, so Lean's compiler
  dropped `leftPtr` and emitted `sysCurveGroupOp._redArg`, which the lowering does not match ("dynamic closure call"
  at build). Fix: each opaque gets an explicit native stand-in that uses every argument (`curveGroupOpNative`,
  `curvePairingNative`); proofs don't see it (the constant stays opaque), sBPF builds don't run it.

**Validator.** `solana-test-validator` 4.4.2: `b1sgUiJ3qu7hYm3tNDyyqZNQd6gLGJmJppnLNa93PCQ` (SIMD-0388) and
`FuS3FPfJDKSNot99ECLXtp3rueq36hMNStJkPJwWodLh` (SIMD-0137, abort on invalid curve id) are **active since epoch 0**.

**Smoke program** `Smoke/Groth16.lean` (7,224-byte ELF, 3,088-byte stack frame, no heap): the Foundation's 2-input
key compiled in as `storeU64` immediates, the steps of the Foundation `lib.rs` (inputs `< r`, `L` by MUL then ADD,
4-pair pairing, compare with the `Gt` identity). `scripts/test-smoke.sh` (7/7 pass):

| Case | Result | CU (program; tx total − 150 for the compute-budget ix) |
|---|---|---|
| Foundation vector (inputs 15, 8) | accepted | **74,729** (Foundation, LiteSVM: 74,523) |
| input 8 → 9 | rejected, pairing check (`Custom 4`) | 74,628 |
| `A` instead of `−A` in the proof | rejected, pairing check (`Custom 4`) | 74,628 |
| last byte of `−A.y` flipped (off the curve) | rejected, the pairing syscall returns 1 (`Custom 3`) | 74,596 |
| input `= r`, and `8 + r` | refused before any curve call (`Custom 2`) | 562 |
| wrong length | refused (`Custom 1`) | – |

### 9.9 Circuit results (Phase 4c step 2, 2026-12-09)

Crate `circuit/` (Rust 1.96.0 via `rust-toolchain.toml`): arkworks 0.5 pinned exactly in `Cargo.toml` (`=0.5.0`;
`ark-relations`, `ark-snark` `=0.5.1`), all transitive versions in `Cargo.lock`, the same ark versions as the
Foundation's lockfile at `afbb92d`. Rules CR0–CR7 (SPEC §4.7) are `circuit/tests/rules.rs`, written before the code
(first run: does not compile, nothing implemented); now 13/13 pass (`cargo test --locked`, ~4 s of proving).

* **CR0 toolchain:** the Foundation's vector (proof, inputs and 960-byte key) reproduced **byte for byte** from their
  circuit and seed (`circuit/src/foundation.rs`).
* **CR1 Poseidon:** `find_poseidon_ark_and_mds::<Fr>(255, 2, 8, 57, 0)` + `PoseidonConfig::new(8, 57, 5, …, 2, 1)`;
  arkworks' sponge (absorb `a, b`, squeeze 1) equals `poseidonperm_x5_255_3([0, a, b])[1]`: `H(1, 2)` matches the
  reference vector `0x51f3…ddc4`.
* **Circuit:** 756 constraints, 751 witness variables, 12 public inputs. One-hot index bits (sum 1); `com = H(1, x)`,
  `com ≠ 0` (inverse), `Σ bₖ·slotₖ = com`; `depositCount − i − 1` in 3 bits (so `i < depositCount`); `nf = H(2, x)`
  equals the public nullifier; each recipient half decomposed into 128 bits (range `< 2¹²⁸`, and bound).
* **Must-fail tests** (each: constraints unsatisfied *and* no proof from that witness verifies): commitment not in
  the list, wrong secret, `i ≥ depositCount` (with `slot[i]` really `com(x)`), empty slot (incl. `depositCount = 8`
  over a zero slot), wrong nullifier (`+1`, another note's), recipient half `≥ 2¹²⁸`; and an honest proof checked
  with another nullifier or recipient (one half changed is enough) does not verify.
* **Mutation check** (each constraint deleted in turn): membership, `i < depositCount`, `nf`, and recipient range
  are each caught by their own test. Deleting the one-hot sum or `com ≠ 0` is caught only by the committed-vector
  test: exploiting either needs a Poseidon preimage of 0 or a sum of two commitments equal to a third, which an
  honest witness generator cannot build. They stay as defence in depth. Recipient binding without the range check
  still holds, because ark-groth16 binds every public input in the QAP.
* **CR7 output:** `cargo run --bin export` writes `circuit/vectors/withdraw.json` (demo key 1,920 bytes, proof 384,
  inputs 12 × 32; 3 deposits, withdraw note 1) and generates `Smoke/Withdraw.lean`, a Lean verifier with that key
  compiled in (a test checks both files are current). **Demo setup from a public seed: anyone can forge proofs for
  this key** (T5).
* **On the validator** (`scripts/test-smoke.sh`, 13/13 with step 1's): the real proof is **accepted at 123,629 CU**
  (program only; 25,544-byte ELF, 2,952-byte stack frame); the same proof with another recipient, nullifier,
  commitment list (a later deposit) or deposit count is rejected by the pairing; a nullifier `= r` is refused first.
  MUL by a zero scalar (5 empty slots) works. The 12-input unrolled entrypoint needs `maxHeartbeats 2000000` to
  compile.
* **Independent review** (a fresh reviewer given only SPEC §4.4/§4.7, §9.5 and the diff): **no soundness break
  found**. Checked against the arkworks source: one-hot selector, the 3-bit gap (no wraparound: `index + 1 + gap ≤ 15
  < r`), `com ≠ 0` (inverse constraint), sponge = `perm([0, a, b])[1]` with no length prefix, setup mode changes only
  witness values, the encoding. Follow-ups done: the test profile turns debug assertions off so every must-fail
  case also proves that a proof from the bad witness does not verify (12 such proofs, all rejected; before, the
  prover's `debug_assert` stopped them); the validator test covers both recipient halves `= r`, not only the
  nullifier; the CR0 vector was re-fetched from upstream `afbb92d` and matches byte for byte. Known limits, kept:
  `com ≠ 0` and the one-hot sum cannot be made to fail alone with an honest witness generator (that needs a Poseidon
  preimage of 0); must-fail cases use honest-generator witnesses, not arbitrary assignments. The 3-bit gap makes
  honest proofs impossible if `depositCount > index + 8`; the program caps the count at N = 8 (R's `Decodes`).
* **ZK hygiene** (owner request after a public finding where a ZK backend did not hide the witness by default):
  before, the committed proof was made with a fixed prover seed (`PROVE_SEED = 1`, the tests with 99), so its
  blinding was public, and `withdraw.json` exported the demo secrets and the withdrawn index. Now `crate::prove` draws
  `(r, s)` from `OsRng` (ark-std's `getrandom` feature: adds `getrandom 0.2.17` and `wasi`, pinned in `Cargo.lock`) on
  every call; the setup seed feeds only `export::setup`; the export carries no secret or index, and its secrets are
  31-byte values (the old 6-digit ones could be brute-forced from the commitments). Rules ZK1–ZK3
  (`circuit/tests/zk_hygiene.rs`, 4 tests), each caught by a mutant: putting the seeded prover back fails ZK1 and
  both ZK3 tests; putting a secret back in the JSON fails ZK2. The committed-vector test (CR7) now checks every field
  but the proof byte for byte, and that the committed proof verifies. Zero knowledge itself is tested, not proven
  (SPEC §5).

---

## 7. Sources

* lean-svm: https://github.com/aeyakovenko/lean-svm · lean-svm-jit: https://github.com/aeyakovenko/lean-svm-jit
* percolator: https://github.com/aeyakovenko/percolator · percolator-cli: https://github.com/aeyakovenko/percolator-cli · percolator-lean: https://github.com/aeyakovenko/percolator-lean
* lean-solana-kit (lsk): https://github.com/MidTermDev/lean-solana-kit · lean-Solana-client: https://github.com/MidTermDev/lean-Solana-client
* solanalib: https://github.com/solana-foundation/leanprover-solanalib
* groth16-solana: https://github.com/Lightprotocol/groth16-solana · https://docs.rs/groth16-solana · Chainstack on ZK proofs on Solana: https://docs.chainstack.com/docs/solana-zk-proofs
* Helius Rings: https://www.helius.dev/blog/solana-privacy-rings · https://www.helius.dev/docs/privacy/concepts/architecture.md · https://solana.com/news/solana-privacy-rings-bring-programmable-privacy-onchain · https://github.com/helius-labs/zolana
* StarkWare STRK20 Lean verification: https://starkware.co/blog/strk20-formal-verification/ · https://github.com/starkware-libs/starknet-privacy/tree/main/lean
* Lean books: https://lean-lang.org/functional_programming_in_lean/ · https://lean-lang.org/theorem_proving_in_lean4/
* Agave releases: https://github.com/anza-xyz/agave/releases · Lean releases: https://github.com/leanprover/lean4/releases
* BN254 warning: https://blog.ethereum.org/en/2026/12/06/bn254-security-warning (via coverage) · https://solanacompass.com/news/ethereum-foundation-warns-bn254-is-insecure-what-it-means-for-solanas-zk-compression-and-groth16-apps · https://www.cryptotimes.io/2026/12/06/tornado-cash-at-risk-ethereum-foundation-calls-bn254-insecure-urges-user-withdrawals/
* BLS12-381 migration: https://github.com/solana-foundation/program-examples/tree/main/cryptography/bn254-to-bls12-381 · https://solanacompass.com/news/solana-developers-say-consensus-doesnt-rely-on-bn254-publish-bls12-381-migration-guide-for-zk-apps · SIMD-0388: https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0388-bls12-381-syscalls.md
* Agave v4.4.2 source (syscalls, costs, feature ids): https://github.com/anza-xyz/agave/tree/v4.4.2
* STARK on Solana measurement: https://eprint.iacr.org/2025/1741
* lsk CHANGELOG / AUTO.md: https://github.com/MidTermDev/lean-solana-kit/blob/v0.2.0/CHANGELOG.md · https://github.com/MidTermDev/lean-solana-kit/blob/v0.2.0/Spec/AUTO.md
* Circuit toolchain research (§9): Foundation examples at commit `afbb92d`: https://github.com/solana-foundation/program-examples/tree/afbb92d6a6d00b94e240cc0cc1d1985474a6c8d2/cryptography/bn254-to-bls12-381 · snarkjs v0.7.6 `src/curves.js`: https://github.com/iden3/snarkjs/blob/v0.7.6/src/curves.js · circom v2.2.3 `constants.rs`: https://github.com/iden3/circom/blob/v2.2.3/program_structure/src/utils/constants.rs · gnark v0.16.5: https://github.com/consensys/gnark/tree/v0.16.5/backend/groth16 · gnark-crypto v0.22.0 `marshal.go` and `fr/poseidon2`: https://github.com/consensys/gnark-crypto/tree/v0.22.0/ecc/bls12-381 · HorizenLabs Poseidon2 BLS12-381 instances: https://github.com/HorizenLabs/poseidon2/blob/main/plain_implementations/src/poseidon2/poseidon2_instance_bls12.rs · Poseidon reference test vectors: https://extgit.isec.tugraz.at/krypto/hadeshash/-/blob/master/code/test_vectors.txt · Poseidon paper: https://eprint.iacr.org/2019/458 · Poseidon2 paper: https://eprint.iacr.org/2023/323 · arkworks crypto-primitives: https://github.com/arkworks-rs/crypto-primitives
* Secondary, not relied on (no public BLS12-381 ptau): https://permissionless-technologies.com/blog/migrating-zk-circuits-bn254-to-bls12381-plonk
