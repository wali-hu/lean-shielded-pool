import Pool.RefinementBuggy
import Pool.Examples

/-!
# R's non-vacuity obligations

* **Hypotheses satisfiable** (proven now, `Pool.RefinementTheorems`): T6 holds of lean-svm's own CPI model, A3 holds
  of some routine for *every* verifier, and a fresh pool account (528 zero bytes) decodes to the model's `init`.
* **(a) witness runs**, `NV_Ra_deposit` and `NV_Ra_withdraw`: a run of the handler that meets every hypothesis of R
  and succeeds. They take the handler as an argument and are proven with the real program (they can't be before it
  exists). The withdraw witness must use a verifier meeting A1/A2, so it is a real proof check, not accept-all.
* **(b)** `NV_Rb`: R is false for `Buggy.withdrawNoRecord` (pays without recording the nullifier). Proven now.
-/

namespace PoolProgram.Examples

open LeanSVM Kit Pool PoolProgram

/-! ## A concrete pool -/

def poolAcc : AccountView := 0x400000008
def recipAcc : AccountView := poolAcc + 20000
def nfAt : Ptr := poolAcc + 40000
def proofAt : Ptr := poolAcc + 40032
def progKey : Ptr := poolAcc + 50000

/-- Byte `x` of the little-endian u64 `v` stored at `a` (for `a ≤ x < a + 8`). -/
def leByte (v a x : UInt64) : UInt8 := (v >>> (8 * (x - a))).toUInt8

/-- A pool with `dc` deposits holding `0x0101…01` each and no withdrawal: 1 SOL, owned by `progKey`, 528 data bytes,
slots past the deposit count and all nullifier slots zero. Every other byte is `0x01` (so both accounts are writable
and signed, every key is `0x0101…01`, the pool's owner field equals `progKey`, the recipient holds
`0x0101010101010101` lamports). -/
def poolImage (dc : UInt64) : SvmState :=
  { mem := fun x =>
      let d := poolAcc + ABI.accDataOffset
      if d ≤ x && x < d + 8 then leByte dc d x
      else if d + 8 ≤ x && x < d + 16 then 0
      else if d + 16 + 32 * dc ≤ x && x < d + 528 then 0
      else if poolAcc + 80 ≤ x && x < poolAcc + 88 then leByte 528 (poolAcc + 80) x
      else if poolAcc + 72 ≤ x && x < poolAcc + 80 then leByte 1_000_000_000 (poolAcc + 72) x
      else 1 }

/-- A fresh pool: 528 zero data bytes. -/
def sFresh : SvmState := poolImage 0
/-- A pool with one deposit. -/
def sOne : SvmState := poolImage 1

/-- The model state a pool account decodes to (when it decodes at all). -/
def decoded (s : SvmState) (pool : AccountView) : State :=
  ⟨(List.range (depositCount s pool)).map (fun k => word s.mem (commitSlot pool k)),
   (List.range (withdrawCount s pool)).map (fun k => word s.mem (nullifierSlot pool k))⟩

/-- A verifier routine that accepts everything and changes nothing (meets A3 for `Examples.Vall`). -/
def acceptAll : VerifyFn := fun _ _ _ _ s => .ok true s

/-! ## Obligations -/

/-- T6 is satisfiable: lean-svm's own model of the System program (and of SPL Token) meets it. -/
def NV_R_T6 : Prop := SystemTransferSpec defaultCpiHandler

/-- A3 is satisfiable for every verifier and every proof decoding. -/
def NV_R_A3 : Prop := ∀ (V : Verifier) (decProof : ByteArray → V.Proof), ∃ vr, VerifierRoutineSpec V decProof vr

/-- A fresh pool account decodes to the model's `init`, so a pool's history starts where the model's does. -/
def NV_R_fresh : Prop := Decodes sFresh poolAcc init

/-- R (a), deposit: a run that meets every hypothesis of `DepositRefines` and succeeds. -/
def NV_Ra_deposit (dep : DepositFn) : Prop :=
  ∃ (pool depositor sys : AccountView) (progId cPtr : Ptr) (s s' : SvmState) (u : Unit) (st : State),
    DepositLayout pool depositor sys cPtr ∧ SystemTransferSpec s.cpiHandler ∧ Decodes s pool st ∧
    dep pool depositor sys progId cPtr s = .ok u s'

/-- R (a), withdraw: a verifier meeting A1/A2 and A3, and a run that meets every hypothesis of `WithdrawRefines`
and succeeds. -/
def NV_Ra_withdraw (wd : WithdrawFn) : Prop :=
  ∃ (V : Verifier) (decProof : ByteArray → V.Proof) (vr : VerifyFn) (Secret : Type) (com nf : Secret → Word),
    CryptoAssumptions V com nf ∧ VerifierRoutineSpec V decProof vr ∧
    ∃ (pool recipient : AccountView) (progId nfPtr proofPtr : Ptr) (s s' : SvmState) (u : Unit) (st : State),
      WithdrawLayout pool recipient nfPtr proofPtr ∧ Decodes s pool st ∧
      wd vr pool recipient progId nfPtr proofPtr s = .ok u s'

/-- R (b): R is false for the withdraw that pays without recording the nullifier. -/
def NV_Rb : Prop := ¬ WithdrawRefines Pool.Examples.Vall (fun _ => ()) Buggy.withdrawNoRecord

end PoolProgram.Examples
