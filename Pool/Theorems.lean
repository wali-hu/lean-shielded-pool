import Pool.Examples

/-!
# The theorems to prove (statements frozen once approved)

`sorry` is allowed here only during Phase 2 (spec). Phase 4 replaces every `sorry` with a proof and changes
nothing else in this file. `#print axioms` of each must show only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Pool

open Examples

/-- P1 -/
theorem nullifier_once (cfg : Config) (V : Verifier) : NullifierOnce (step cfg V) := by
  sorry

/-- P2 (holds for every verifier: no crypto assumption) -/
theorem withdrawn_le_deposited (cfg : Config) (V : Verifier) : WithdrawnLeDeposited cfg (step cfg V) := by
  sorry

/-- P3 -/
theorem only_valid_proof (cfg : Config) (V : Verifier) : OnlyValidProof (step cfg V) := by
  sorry

/-- P4 (the only theorem that uses A1 and A2) -/
theorem backed_by_distinct_deposits (cfg : Config) (V : Verifier) {Secret : Type} (com nf : Secret → Word)
    (h : CryptoAssumptions V com nf) : BackedByDistinctDeposits com nf (step cfg V) := by
  sorry

/-! Non-vacuity -/
theorem nv1a : NV1a := by sorry
theorem nv1b : NV1b := by sorry
theorem nv2a : NV2a := by sorry
theorem nv2b : NV2b := by sorry
theorem nv3a : NV3a := by sorry
theorem nv3b : NV3b := by sorry
theorem nv4a : NV4a := by sorry
theorem nv4b : NV4b := by sorry

end Pool
