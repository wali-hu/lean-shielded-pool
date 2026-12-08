# lean-shielded-pool

[![CI](https://github.com/wali-hu/lean-shielded-pool/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/wali-hu/lean-shielded-pool/actions/workflows/ci.yml)

A minimal Solana shielded pool (deposit a commitment, withdraw with a nullifier and a zero-knowledge proof),
written in **Lean 4**, with its safety properties stated, and being proven, in Lean.
It is a small proof of concept of the idea that a privacy pool like Helius Privacy Rings could be rebuilt in Lean.

> **Work in progress. Not audited. Not for real funds.**
> The vault warm-up is proven (V1–V3, and its build refines its source). The pool's model is proven (P1–P4 and
> their non-vacuity); the on-chain pool program and its refinement proof come next.

## Status

| Phase | State |
|---|---|
| 1. Research (toolchain choice) | done: [docs/RESEARCH.md](docs/RESEARCH.md) |
| 2. Spec (theorem statements) | **done, frozen**: [docs/SPEC.md](docs/SPEC.md) |
| 3. Vault warm-up (funds conserved, owner-only withdraw) | **done**: proven, bytecode proven, validator-tested |
| 4. Shielded pool | in progress: **P1–P4 proven on the model** (with non-vacuity); refinement R stated and frozen; program next |
| 5. Adversarial review | planned |
| 6. Demo | planned |

## What is proven, and what is assumed

**Pool properties** (`Pool/Spec.lean`), **proven on the model** in `Pool/Theorems.lean`. Each holds for *any*
proof system plugged in as the verifier; no curve appears in the model or the theorems:

* **P1** A nullifier is never used twice.
* **P2** The pool as a whole never pays out more than was deposited, even if the proof system is broken.
* **P3** Only a proof the verifier accepts, for exactly the current commitments, nullifier and recipient, can withdraw.
* **P4** Every withdrawal is backed by its own, really deposited note (so nobody can take someone else's deposit, given A1/A2).

**Vault warm-up** (`Vault/Spec.lean`), **proven** in `Vault/Theorems.lean` for the real handlers: V1 funds are
conserved by withdraw, V2 init touches no lamports, V3 only the stored owner can withdraw. Each has a concrete
witness, and a buggy handler for which it is proven false. The compiled program (`build/vault.so`, sBPF v3) is proven
to refine its Lean source by lean-solana-kit's `refine_auto` (`Proof/vault.lean`; see
[docs/UPSTREAM-ISSUES.md](docs/UPSTREAM-ISSUES.md) for what that covers), and tested on `solana-test-validator`.

**Assumed, not proven:**

* **A1/A2:** the proof system is sound, and commitments are binding. These are written as explicit hypotheses of
  P4, not as Lean axioms. P1–P3 don't use them. They are shown satisfiable by a concrete example.
* **A3:** the deployed verifier and circuit do what the model's verifier says (tested, not proven), including
  rejecting non-canonical public inputs.
* The lean-svm compiler (and the curve syscalls we add to it), the sBPF model used by the bytecode prover, and the
  Groth16 trusted setup (a local, insecure demo setup).
* Not covered at all: privacy/anonymity, "only the depositor can withdraw their note", liveness, compute limits.

Every theorem comes with a concrete example satisfying its hypotheses and a deliberately buggy version of the rules
for which it is proven **false**, so no theorem can be true by saying nothing.

Only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are allowed.

## Toolchain

* [Lean Solana Kit (lsk)](https://github.com/MidTermDev/lean-solana-kit) v0.2.0, on
  [lean-svm](https://github.com/aeyakovenko/lean-svm) (Lean 4 → sBPF v3 compiler) through our fork
  [wali-hu/lean-svm](https://github.com/wali-hu/lean-svm/tree/bls12-381-syscalls) (branch `bls12-381-syscalls`,
  pinned by commit in `lakefile.toml`): lsk's pin `0b534f9` plus the BLS12-381 syscalls `sol_curve_group_op` and
  `sol_curve_pairing_map`, modelled as opaque byte functions with frame theorems (no new axiom).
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
scripts/check-axioms.sh          # P1–P4 and their non-vacuity use only Lean's three standard axioms
lake build 2>&1 | tee build.log && scripts/check-sorry.sh build.log   # no `sorry` beyond scripts/sorry-allowed.txt
scripts/check-frozen.sh          # fails if any frozen theorem statement changed
scripts/prove-bytecode.sh vault Vault.Program Vault   # builds build/vault.so and proves it refines the source (~2.5 GB RAM)
(cd tests && npm ci) && scripts/test-vault.sh          # vault rules VR1–VR3 on a fresh solana-test-validator
(cd circuit && cargo test --locked)                   # circuit rules CR0–CR7 (Poseidon, membership, nullifier, recipient)
lake exe lean-svm build Smoke.Groth16 Smoke.Groth16.entrypoint -o build/groth16_smoke.so
lake exe lean-svm build Smoke.Withdraw Smoke.Withdraw.entrypoint -o build/withdraw_smoke.so
scripts/test-smoke.sh            # Foundation vector + a real withdraw proof, through the forked syscalls, on the validator
```

**CI** ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)), on every push and pull request to `main`: `lake build`,
the `sorry` check, `check-frozen.sh` and `check-axioms.sh`; and `cargo test --locked` in `circuit/`. **Not in CI** (too heavy; run locally before a release):
bytecode proving (`prove-bytecode.sh`, ~10 min and ~2.5 GB) and the `solana-test-validator` tests (`test-vault.sh`, `test-smoke.sh`).

## Layout

| Path | Contents |
|---|---|
| `Pool/Model.lean` | the pool's state, instructions and rules, with the verifier as a parameter |
| `Pool/Spec.lean` | properties P1–P4 and assumptions A1–A2 |
| `Pool/Buggy.lean` | one deliberately buggy rule set per property |
| `Pool/Examples.lean` | concrete examples and non-vacuity obligations |
| `Pool/Theorems.lean` | proofs of P1–P4 and of the non-vacuity obligations |
| `Pool/Refinement*.lean` | refinement R (program ↔ model) over the 528-byte pool account: statement (frozen), a buggy handler, non-vacuity |
| `Vault/Spec.lean` | the vault warm-up's properties |
| `Vault/Program.lean` | the vault program (init, withdraw) |
| `Vault/Buggy.lean`, `Vault/Theorems.lean` | buggy handlers; proofs of V1–V3, witnesses and counterexamples |
| `Smoke/Groth16.lean` | a tiny BLS12-381 Groth16 verifier (Foundation test vector), the fork's check on the validator |
| `Smoke/Withdraw.lean` | generated verifier for our withdraw circuit's demo key (a real proof is checked on the validator) |
| `circuit/` | the withdraw circuit and prover (Rust, arkworks 0.5, pinned by `Cargo.lock`); rules CR0–CR7 in `tests/rules.rs` |
| `Proof/` | the vault's build as Lean, and the proof that it refines the source (generated) |
| `tests/`, `scripts/` | validator tests; freeze, axiom and `sorry` checks, bytecode proof and test runners |
| `.github/workflows/` | CI |
| `docs/` | research notes, spec, bytecode-prover results |

## License

Apache-2.0, like lean-svm and lean-solana-kit. See [LICENSE](LICENSE).
