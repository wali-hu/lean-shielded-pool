import Pool.Model

/-!
# The pool's properties (frozen once approved)

Each property is a `Prop` that takes the step function `f` as an argument. That way the same statement can
be checked against the real rules (`step`) and against the deliberately buggy rules in `Pool.Buggy`.
-/

namespace Pool

/-- **P1. A nullifier can never be used twice.** In every history that happened, the withdrawals' nullifiers
are all different. -/
def NullifierOnce {V : Verifier} (f : StepFn V) : Prop :=
  ∀ (tr : List (Instr V)) (s : State), execWith f init tr = some s → (spent tr).Nodup

/-- **P2. Total withdrawn never exceeds total deposited.** (No assumption about the proof system.) -/
def WithdrawnLeDeposited (cfg : Config) {V : Verifier} (f : StepFn V) : Prop :=
  ∀ (tr : List (Instr V)) (s : State), execWith f init tr = some s →
    withdrawnTotal cfg tr ≤ depositedTotal cfg tr

/-- **P3. Only a valid proof can withdraw.** Whenever a withdrawal succeeds, the verifier accepted its proof for
exactly the pool's commitments at that moment, its nullifier and its recipient. -/
def OnlyValidProof {V : Verifier} (f : StepFn V) : Prop :=
  ∀ (s : State) (nf r : Word) (π : V.Proof) (s' : State),
    f s (.withdraw nf r π) = some s' → V.verify ⟨s.commitments, nf, r⟩ π = true

/-- **The assumptions (A1, A2)** about the proof system and the two hash functions inside the circuit.
`com x` is the commitment of a note secret `x`, `nf x` its nullifier. They are *hypotheses* that theorems take
as inputs, not Lean `axiom`s: `#print axioms` stays at Lean's standard three.

* A1 `sound`: an accepted proof means some secret opens one of the listed commitments and has this nullifier.
* A2 `binding`: two secrets with the same commitment have the same nullifier.

Both are idealisations of computational facts (real hashes have collisions that nobody can find; a real
proof system can be fooled with negligible probability). Read every theorem that uses them as: "unless someone
broke the proof system or found a hash collision, …". -/
structure CryptoAssumptions (V : Verifier) {Secret : Type} (com nf : Secret → Word) : Prop where
  sound   : ∀ (p : PubInputs) (π : V.Proof), V.verify p π = true →
              ∃ x, com x ∈ p.commitments ∧ nf x = p.nullifier
  binding : ∀ x y, com x = com y → nf x = nf y

/-- **P4. Every withdrawal is backed by its own deposit.** In every history there is a list of commitments,
one per withdrawal, all different, each one actually deposited, and each one opening (with some secret) to
that withdrawal's nullifier. So nobody can withdraw a note that was never deposited, and one deposit cannot
pay for two withdrawals. -/
def BackedByDistinctDeposits {V : Verifier} {Secret : Type} (com nf : Secret → Word) (f : StepFn V) : Prop :=
  ∀ (tr : List (Instr V)) (s : State), execWith f init tr = some s →
    ∃ backing : List Word,
      backing.length = (spent tr).length ∧
      backing.Nodup ∧
      (∀ c ∈ backing, c ∈ deposits tr) ∧
      (∀ p ∈ backing.zip (spent tr), ∃ x, com x = p.1 ∧ nf x = p.2)

end Pool
