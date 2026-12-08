/-!
# The shielded pool, as a model

What the pool *means*, with no bytes, no accounts and no elliptic curve. The on-chain program (Phase 4) must
behave exactly like `step` (that is the refinement theorem, SPEC.md §4.3).

* A **deposit** adds a commitment `c` (a 32-byte value) to the pool's list and pays `denom` lamports in.
* A **withdraw** names a nullifier `nf`, a recipient and a proof. It succeeds only if `nf` was never used, fewer
  notes were withdrawn than deposited, and the verifier accepts the proof for
  (all commitments so far, `nf`, recipient). It pays `denom` lamports to the recipient.

The proof system is a parameter (`Verifier`): any curve, any scheme.
-/

namespace Pool

/-- A 32-byte value (a commitment, a nullifier, an account key), read as a big-endian number. -/
abbrev Word := Nat

/-- What a withdrawal proof is checked against. -/
structure PubInputs where
  commitments : List Word
  nullifier   : Word
  recipient   : Word
  deriving DecidableEq, Repr

/-- Any proof system: its type of proofs and its checking function. Nothing here names a curve. -/
structure Verifier where
  Proof  : Type
  verify : PubInputs → Proof → Bool

/-- Fixed when the pool is created. -/
structure Config where
  capacity : Nat   -- at most this many deposits, ever
  denom    : Nat   -- lamports per note (every note is worth the same)

/-- What the pool stores. -/
structure State where
  commitments : List Word   -- every deposit, in order
  nullifiers  : List Word   -- every spent note's nullifier, in order
  deriving DecidableEq, Repr

def init : State := ⟨[], []⟩

/-- An instruction. A withdraw carries a proof of the verifier's type. -/
inductive Instr (V : Verifier) where
  | deposit  (c : Word)
  | withdraw (nf : Word) (recipient : Word) (proof : V.Proof)

/-- How an instruction changes the state; `none` means the instruction is refused (and, on Solana, rolled back). -/
abbrev StepFn (V : Verifier) := State → Instr V → Option State

/-- The pool's rules. -/
def step (cfg : Config) (V : Verifier) : StepFn V := fun s i =>
  match i with
  | .deposit c =>
    if s.commitments.length < cfg.capacity then
      some { s with commitments := s.commitments ++ [c] }
    else none
  | .withdraw nf r π =>
    if nf ∉ s.nullifiers ∧ s.nullifiers.length < s.commitments.length ∧
        V.verify ⟨s.commitments, nf, r⟩ π = true then
      some { s with nullifiers := s.nullifiers ++ [nf] }
    else none

/-- Run a history of instructions that all succeeded. (A refused instruction changes nothing on Solana, so a
history of successful instructions is everything that ever happened to the pool.) -/
def execWith {V : Verifier} (f : StepFn V) : State → List (Instr V) → Option State
  | s, [] => some s
  | s, i :: is =>
    match f s i with
    | some s' => execWith f s' is
    | none => none

/-- The nullifiers of every withdrawal in a history, in order. -/
def spent {V : Verifier} (tr : List (Instr V)) : List Word :=
  tr.filterMap fun
    | .withdraw nf _ _ => some nf
    | .deposit _ => none

/-- The commitments of every deposit in a history, in order. -/
def deposits {V : Verifier} (tr : List (Instr V)) : List Word :=
  tr.filterMap fun
    | .deposit c => some c
    | .withdraw _ _ _ => none

/-- Lamports paid in by a history: every successful deposit pays `denom`. -/
def depositedTotal (cfg : Config) {V : Verifier} (tr : List (Instr V)) : Nat :=
  cfg.denom * (deposits tr).length

/-- Lamports paid out by a history: every successful withdrawal pays `denom`. -/
def withdrawnTotal (cfg : Config) {V : Verifier} (tr : List (Instr V)) : Nat :=
  cfg.denom * (spent tr).length

end Pool
