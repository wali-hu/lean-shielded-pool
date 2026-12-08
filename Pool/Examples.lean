import Pool.Spec
import Pool.Buggy

/-!
# Concrete examples and the non-vacuity obligations

* `(a)` statements: a concrete, realistic run satisfies every hypothesis of the theorem, and the conclusion is
  about something that really happened (withdrawals really took place).
* `(b)` statements: the theorem is false for the buggy rules.
-/

namespace Pool.Examples

open Pool

/-- A pool of 4 notes of 0.1 SOL. -/
def cfgEx : Config := { capacity := 4, denom := 100_000_000 }

/-- Toy hash functions (injective, so A2 holds): a secret `x` commits to `2x+1` and has nullifier `2x`. -/
def toyCom (x : Nat) : Word := 2 * x + 1
def toyNf  (x : Nat) : Word := 2 * x

/-- A sound (but not private) proof system: the "proof" is the secret itself. It satisfies A1 exactly. -/
abbrev Vex : Verifier :=
  { Proof := Nat, verify := fun p x => decide (toyCom x ∈ p.commitments ∧ toyNf x = p.nullifier) }

/-- Accepts everything. -/
abbrev Vall : Verifier := { Proof := Unit, verify := fun _ _ => true }

/-- Accepts nothing. -/
abbrev Vnone : Verifier := { Proof := Unit, verify := fun _ _ => false }

/-! ## Non-vacuity obligations -/

/-- P1 (a): a real history with two withdrawals. -/
def NV1a : Prop := ∃ tr s, execWith (step cfgEx Vex) init tr = some s ∧ 2 ≤ (spent tr).length
/-- P1 (b): with `noInsert`, a nullifier can be used twice. -/
def NV1b : Prop := ¬ NullifierOnce (Buggy.noInsert cfgEx Vex)

/-- P2 (a): a real history that paid something out. -/
def NV2a : Prop := ∃ tr s, execWith (step cfgEx Vex) init tr = some s ∧ 0 < withdrawnTotal cfgEx tr
/-- P2 (b): with `noCountCheck`, more can be withdrawn than was deposited (P2 assumes nothing about the
verifier, so the counterexample may use one that accepts everything). -/
def NV2b : Prop := ¬ WithdrawnLeDeposited cfgEx (Buggy.noCountCheck cfgEx Vall)

/-- P3 (a): a withdrawal can succeed at all. -/
def NV3a : Prop := ∃ (s : State) (nf r : Word) (π : Vex.Proof) (s' : State),
  step cfgEx Vex s (.withdraw nf r π) = some s'
/-- P3 (b): with `noVerify`, a withdrawal succeeds although the verifier rejects its proof. -/
def NV3b : Prop := ¬ OnlyValidProof (Buggy.noVerify cfgEx Vnone)

/-- P4 (a): the assumptions can all be true at once (so P4 is not vacuous by contradictory hypotheses), and a
real history under them has a withdrawal. -/
def NV4a : Prop :=
  CryptoAssumptions Vex toyCom toyNf ∧
  ∃ tr s, execWith (step cfgEx Vex) init tr = some s ∧ 1 ≤ (spent tr).length
/-- P4 (b): with `unboundNullifier`, a withdrawal is backed by no deposit. -/
def NV4b : Prop := ¬ BackedByDistinctDeposits toyCom toyNf (Buggy.unboundNullifier cfgEx Vex)

end Pool.Examples
