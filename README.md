# lean-shielded-pool

[![CI](https://github.com/wali-hu/lean-shielded-pool/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/wali-hu/lean-shielded-pool/actions/workflows/ci.yml)

A minimal Solana shielded pool (deposit a commitment, withdraw with a nullifier and a zero-knowledge proof),
written in **Lean 4**, with its safety properties stated, and being proven, in Lean.
It is a small proof of concept of the idea that a privacy pool like Helius Privacy Rings could be rebuilt in Lean.

> **Work in progress. Not audited. Not for real funds.**
> The vault warm-up is proven (V1–V3, and its build refines its source). The pool's model is proven (P1–P4 and
> their non-vacuity), and the pool program's handlers are proven to refine it, so P1–P4 hold for every history of
> successful program runs from a fresh pool account, under the layout, System Transfer and account-ownership
> assumptions (T4, T6, T8), for every verifier routine meeting A3. For the deployed Groth16 routine, A3's frame half
> is proven (it changes nothing in the input region); its answer half (it answers `V.verify` of the decoded inputs)
> is tested, not proven. The pool's compiled program (`pool.so`) is **not** proven to refine its source. P4 rests on
> Groth16's classical soundness and is **not post-quantum** ([SPEC §5](docs/SPEC.md)).

[![What is proven, assumed, tested and not proven](docs/judge.png)](docs/judge.png)

*The JUDGE table as an image: data in [docs/judge.json](docs/judge.json), regenerate with `python3 -I scripts/judge-image.py`.*

## Status

| Phase | State |
|---|---|
| 1. Research (toolchain choice) | done: [docs/RESEARCH.md](docs/RESEARCH.md) |
| 2. Spec (theorem statements) | **done, frozen**: [docs/SPEC.md](docs/SPEC.md) |
| 3. Vault warm-up (funds conserved, owner-only withdraw) | **done**: proven, bytecode proven, validator-tested |
| 4. Shielded pool | **done**: P1–P4 proven on the model; the program written, R proven for it, P1–P4 carried to every history of successful program runs; entrypoint routing proven; validator-tested (PR1–PR9); bytecode not proven |
| 5. Adversarial review | **done** (v0.2.0; owner's verdict: ship): circuit fuzzed (CR8), exact entrypoint shapes (PR8), on-chain solvency check (PR9), compute bound by analysis; see the image above |
| 6. Demo | devnet deployment of v0.2.1, verified build, smoke run: [docs/DEVNET.md](docs/DEVNET.md) |

## Roadmap

Open limitations, in the order planned (owner's decisions of 2026-12-11; estimates, not commitments):

1. **Bounded build statements (now).** lsk's `spec-gen` states a build as one Lean module whose checking grows
   faster than linearly with its size; for `pool.so` it did not finish on 5 GB. Work: write the build in chunks, on
   our own branch of lean-solana-kit, as a possible upstream PR. It proves nothing new by itself; it is measured on
   the vault (same `PROVEN` result) and on `pool.so` (time and memory of stating the build).
2. **Then, depending on those numbers:** a proof about the deployed `pool.so` with the Groth16 routine as a stated
   hypothesis (lsk's `CallDoes`); a multi-party trusted setup in place of the demo one; possibly the circuit
   written and proven in Lean (Clean). Each changes `pool.so` and needs a new deployment.
3. **Not planned:** the Groth16 routine's own bytecode proof (beyond lsk's current reach), a proof of zero knowledge
   (no Groth16 in Lean yet), a post-quantum verifier (proof sizes far beyond Solana's transaction limits).

## What is proven, and what is assumed

**Pool properties** (`Pool/Spec.lean`), **proven on the model** in `Pool/Theorems.lean`. P1–P3 hold for *any*
proof system plugged in as the verifier; P4 for any verifier meeting A1/A2. No curve appears in the model or the
theorems:

* **P1** A nullifier is never used twice.
* **P2** The pool as a whole never pays out more than was deposited, even if the proof system is broken.
* **P3** Only a proof the verifier accepts, for exactly the current commitments, nullifier and recipient, can withdraw.
* **P4** Given A1/A2, every withdrawal is backed by its own, distinct, really deposited note. It does not say *who*
  withdraws a note: "only the depositor can withdraw their note" is not proven (a knowledge property, SPEC §5).

**Pool program** (`Pool/Program.lean`: deposit, withdraw, and the generated BLS12-381 Groth16 verifier
`Pool/Verifier.lean`), **proven** to refine the model (`Pool/ProgramRefines.lean`): whenever a handler succeeds, its
checks held, the model's `step` succeeds on the decoded instruction, the 528-byte pool account decodes to the result,
exactly 0.1 SOL moved between exactly the two named accounts, and no other byte of the input changed (given the
loader's layout T4, and T6 for deposit's System Transfer). From that, **P1–P4 hold for every history of successful
program runs** from a fresh pool account (`Pool/ProgramHistory.lean`, also given T8), with withdrawals checked by
any verifier routine meeting A3. For the deployed one, `Pool/VerifierFrame.lean` proves
A3's frame half and that A3 follows from its answer half alone, which is tested.
Each handler has a concrete successful run meeting every hypothesis (`Pool/ProgramExamples.lean`; the withdrawal is
checked by a toy verifier meeting A1/A2, not an accept-all one, and not the deployed Groth16 routine, which Lean
cannot run: its curve functions are opaque).

**Vault warm-up** (`Vault/Spec.lean`), **proven** in `Vault/Theorems.lean` for the real handlers: V1 funds are
conserved by withdraw, V2 init touches no lamports, V3 only the stored owner can withdraw. Each has a concrete
witness, and a buggy handler for which it is proven false. The compiled program (`build/vault.so`, sBPF v3) is proven
to refine its Lean source by lean-solana-kit's `refine_auto` (`Proof/vault.lean`; see
[docs/UPSTREAM-ISSUES.md](docs/UPSTREAM-ISSUES.md) for what that covers), and tested on `solana-test-validator`.

**Assumed, not proven:**

* **A1/A2:** the proof system is sound, and commitments are binding. These are written as explicit hypotheses of
  P4, not as Lean axioms. P1–P3 don't use them. They are shown satisfiable by a concrete example. For the deployed
  verifier, A1 is Groth16's soundness over BLS12-381, a classical pairing-based assumption: **not post-quantum**.
  An attacker able to compute discrete logarithms could forge proofs; P4 would fail, while P1–P3 still hold.
* **A3:** the deployed verifier and circuit do what the model's verifier says (tested, not proven), including
  rejecting non-canonical public inputs. R is proven for *every* verifier routine meeting A3. For the deployed one,
  the frame half of A3 is proven (`verify_frame`); its answer is the part that is tested, not proven (SPEC §5).
* **T4, T6, T8:** the loader lays out the accounts and the instruction apart, in the input region; the System
  program's `Transfer` moves exactly the amount asked; only the pool program writes the pool account's data, which
  starts all zero (Solana's account rules). The full list (T1–T8) is SPEC §2's trust table.
* The lean-svm compiler (and the curve syscalls we add to it), the sBPF model used by the bytecode prover, and the
  Groth16 trusted setup (a local, insecure demo setup).
* **Not proven:** that `pool.so` refines its Lean source (on a 5 GB machine the bytecode check did not finish loading
  the build, and lsk's sBPF model lacks the curve syscalls; see [docs/UPSTREAM-ISSUES.md](docs/UPSTREAM-ISSUES.md));
  privacy/anonymity, and zero knowledge (only its hygiene is tested: ZK1–ZK3); "only the depositor can withdraw their
  note"; liveness; compute limits (tested: PR7; cu-bound's analysis plus Agave's curve prices: a withdrawal of
  v0.2.0's build ≤ 125,364 CU, measured 124,263; v0.2.1's measured 124,262); that lean-svm's parser finds the
  accounts where the loader puts them (the entrypoint's routing to the handlers is proven, `Pool/Dispatch.lean`;
  malformed instructions are tested, PR8); the circuit (tested: CR0–CR8).
* **Defence in depth (tested, PR9):** after paying out, withdraw checks on-chain that the pool still holds at least
  `denom × (deposits − withdrawals)` lamports (error 11). Rent is left to the runtime, which enforces rent-exemption
  itself: up to v0.2.0 the check also included a hard-coded rent minimum, which Solana's lower rent (SIMD-0437 stage
  3, active on mainnet since epoch 1110) had made too high. R and the history corollary are proven for the program
  with this check. That it never fires for a pool changed only by the program follows from the exact amounts (PR6);
  that is tested, not proven.

P1–P4, V1–V3 and R each come with a concrete example satisfying their hypotheses and a deliberately buggy version
of the rules for which they are proven **false**, so none of them can be true by saying nothing. The history
corollary has a concrete history (`nv_history`). The verifier's frame lemmas have concrete refusals but no Lean run
in which the deployed routine succeeds (SPEC §5).

Only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are allowed.

## Toolchain

* [Lean Solana Kit (lsk)](https://github.com/MidTermDev/lean-solana-kit) v0.2.0, on
  [lean-svm](https://github.com/aeyakovenko/lean-svm) (Lean 4 → sBPF v3 compiler) through our fork
  [wali-hu/lean-svm](https://github.com/wali-hu/lean-svm/tree/bls12-381-syscalls) (branch `bls12-381-syscalls`,
  pinned by commit in `lakefile.toml`): lsk's pin `0b534f9` plus the BLS12-381 syscalls `sol_curve_group_op` and
  `sol_curve_pairing_map`, modelled as opaque byte functions with frame theorems (no new axiom), and toly's removal
  of `bv_decide` (`323d5da`, with the rest of its port), so no declaration in lean-svm rests on `bv_decide`'s
  native-evaluation axioms (lean.directory's audit checks every declaration we import).
* Lean 4.36.0 through [elan](https://github.com/leanprover/elan).
* Verifier: Groth16 over **BLS12-381** through Solana's curve syscalls (SIMD-0388); checked end to end by a small
  Lean program on the Solana Foundation's test vector (`Smoke/Groth16.lean`, ~74.7k CU), and on a real proof of our
  withdraw circuit (`Smoke/Withdraw.lean`, 12 public inputs, ~123.6k CU).
* Circuit: Rust, [arkworks](https://github.com/arkworks-rs) 0.5 (`circuit/`), Poseidon with the reference parameters
  `poseidonperm_x5_255_3`. Its keys come from a **demo setup with a public seed** (insecure). No BN254, after the
  December 2026 warning about BN254's security. The pool's theorems don't depend on this choice.
* Tests run against `solana-test-validator` (Agave 4.4.2), no mocks; Node 24, `@solana/web3.js` 1.98.4 (pinned).

## Build

```sh
lake build                       # checks the spec and every proof (no `sorry`)
scripts/check-axioms.sh          # P1–P4, R for the program, and their non-vacuity use only Lean's three standard axioms
lake build 2>&1 | tee build.log && scripts/check-sorry.sh build.log   # no `sorry` beyond scripts/sorry-allowed.txt
scripts/check-frozen.sh          # fails if any frozen theorem statement changed
scripts/prove-bytecode.sh vault Vault.Program Vault   # builds build/vault.so and proves it refines the source (~2.5 GB RAM)
(cd tests && npm ci) && scripts/test-vault.sh          # vault rules VR1–VR3 on a fresh solana-test-validator
(cd circuit && cargo test --locked)                   # circuit rules CR0–CR8 (CR8: fuzzed, arbitrary witnesses) and ZK1–ZK3
lake exe lean-svm build Pool.Program PoolProgram.entrypoint -o build/pool.so
scripts/test-pool.sh             # pool rules PR1–PR9 on a fresh solana-test-validator (real proofs from circuit/)
lake exe lean-svm build Smoke.Groth16 Smoke.Groth16.entrypoint -o build/groth16_smoke.so
lake exe lean-svm build Smoke.Withdraw Smoke.Withdraw.entrypoint -o build/withdraw_smoke.so
scripts/test-smoke.sh            # Foundation vector + a real withdraw proof, through the forked syscalls, on the validator
scripts/test-devnet-smoke.sh     # the devnet smoke run (docs/DEVNET.md) against a local validator, with a throwaway key
scripts/prove-pool-bytecode.sh v0.2.0   # the pool's bytecode proof attempt from a clean clone, timed per stage: needs a
                                          # large machine and, to succeed, lsk support for the curve syscalls (docs/UPSTREAM-ISSUES.md)
```

**CI** ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)), on every push and pull request to `main`: `lake build`,
the `sorry` check, `check-frozen.sh` and `check-axioms.sh`; and `cargo test --locked` in `circuit/`. **Not in CI** (too heavy; run locally before a release):
bytecode proving (`prove-bytecode.sh`, ~10 min and ~2.5 GB for the vault) and the `solana-test-validator` tests
(`test-vault.sh`, `test-pool.sh`, `test-smoke.sh`).

## Layout

| Path | Contents |
|---|---|
| `Pool/Model.lean` | the pool's state, instructions and rules, with the verifier as a parameter |
| `Pool/Spec.lean` | properties P1–P4 and assumptions A1–A2 |
| `Pool/Buggy.lean` | one deliberately buggy rule set per property |
| `Pool/Examples.lean` | concrete examples and non-vacuity obligations |
| `Pool/Theorems.lean` | proofs of P1–P4 and of the non-vacuity obligations |
| `Pool/Refinement*.lean` | refinement R (program ↔ model) over the 528-byte pool account: statement (frozen), a buggy handler, non-vacuity |
| `Pool/Program.lean`, `Pool/Verifier.lean` | the pool program (deposit, withdraw, entrypoint) and its Groth16 verifier (generated by `circuit/`) |
| `Pool/Bytes.lean`, `Pool/ProgramLemmas.lean` | byte, word and address lemmas; the System Transfer CPI under T6 |
| `Pool/ProgramRefines.lean` | R proven for the program |
| `Pool/ProgramExamples.lean`, `Pool/ProgramHistory.lean` | R's concrete witnesses; P1–P4 for every history of program runs |
| `Pool/VerifierFrame.lean` | the deployed verifier: A3's frame half proven, and A3 from its answer half alone |
| `Pool/Dispatch.lean` | the entrypoint routes exactly 3 accounts / tag 0 to deposit and exactly 2 / tag 1 to withdraw; all else errors |
| `Vault/Spec.lean` | the vault warm-up's properties |
| `Vault/Program.lean` | the vault program (init, withdraw) |
| `Vault/Buggy.lean`, `Vault/Theorems.lean` | buggy handlers; proofs of V1–V3, witnesses and counterexamples |
| `Smoke/Groth16.lean` | a tiny BLS12-381 Groth16 verifier (Foundation test vector), the fork's check on the validator |
| `Smoke/Withdraw.lean` | generated verifier for our withdraw circuit's demo key (a real proof is checked on the validator) |
| `circuit/` | the withdraw circuit and prover (Rust, arkworks 0.5, pinned by `Cargo.lock`); rules CR0–CR7 in `tests/rules.rs`, CR8 (arbitrary-witness fuzzing) in `tests/fuzz.rs` |
| `Proof/` | the vault's build as Lean, and the proof that it refines the source (generated) |
| `tests/`, `scripts/` | validator tests; freeze, axiom and `sorry` checks, bytecode proof and test runners |
| `.github/workflows/` | CI |
| `docs/` | research notes, spec, bytecode-prover results |

## License

Apache-2.0, like lean-svm and lean-solana-kit. See [LICENSE](LICENSE).
