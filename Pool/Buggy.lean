import Pool.Model

/-!
# Deliberately buggy rules (for the non-vacuity check)

Each is `step` with one mistake. Each theorem in `Pool.Theorems` must FAIL for its buggy version; if it still
held, the theorem would not be saying anything about that mistake.
-/

namespace Pool.Buggy

open Pool

/-- BUG (for P1): the withdrawal never records its nullifier. -/
def noInsert (cfg : Config) (V : Verifier) : StepFn V := fun s i =>
  match i with
  | .deposit c => step cfg V s (.deposit c)
  | .withdraw nf r π =>
    if nf ∉ s.nullifiers ∧ s.nullifiers.length < s.commitments.length ∧
        V.verify ⟨s.commitments, nf, r⟩ π = true then
      some s
    else none

/-- BUG (for P2): no check that fewer notes were withdrawn than deposited. -/
def noCountCheck (cfg : Config) (V : Verifier) : StepFn V := fun s i =>
  match i with
  | .deposit c => step cfg V s (.deposit c)
  | .withdraw nf r π =>
    if nf ∉ s.nullifiers ∧ V.verify ⟨s.commitments, nf, r⟩ π = true then
      some { s with nullifiers := s.nullifiers ++ [nf] }
    else none

/-- BUG (for P3): the proof is never checked. -/
def noVerify (cfg : Config) (V : Verifier) : StepFn V := fun s i =>
  match i with
  | .deposit c => step cfg V s (.deposit c)
  | .withdraw nf _ _ =>
    if nf ∉ s.nullifiers ∧ s.nullifiers.length < s.commitments.length then
      some { s with nullifiers := s.nullifiers ++ [nf] }
    else none

/-- BUG (for P4): the nullifier is not a public input of the proof (it is checked as `0`), so one proof can be
replayed under any fresh nullifier. A real bug class in ZK apps. -/
def unboundNullifier (cfg : Config) (V : Verifier) : StepFn V := fun s i =>
  match i with
  | .deposit c => step cfg V s (.deposit c)
  | .withdraw nf r π =>
    if nf ∉ s.nullifiers ∧ s.nullifiers.length < s.commitments.length ∧
        V.verify ⟨s.commitments, 0, r⟩ π = true then
      some { s with nullifiers := s.nullifiers ++ [nf] }
    else none

end Pool.Buggy
