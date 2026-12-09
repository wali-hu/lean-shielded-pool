import Pool.ProgramRefines
import Pool.ProgramExamples

/-!
# P1–P4 for every history of successful program runs

`History V decProof s pool tr`: the pool account at `pool` in state `s` is what the successful program runs `tr`
made of a fresh pool account. The pool account starts with 528 zero bytes; between transactions it may move to
another address, and only the program changes its data bytes (Solana lets only an account's owner program write
its data). `history_decodes` lifts R from one run to a history: the model's `execWith` succeeds on `tr` and the pool
decodes to its result, so the model theorems P1–P4 hold for every history (`history_p1` … `history_p4`).
`nv_history` is a real history (fresh pool, a deposit, a withdrawal checked by a sound verifier).
-/

namespace PoolProgram

open LeanSVM Kit Pool

theorem execWith_append {V : Verifier} (f : StepFn V) (s : State) (a b : List (Instr V)) :
    execWith f s (a ++ b) = (execWith f s a).bind (fun st => execWith f st b) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih =>
    show (match f s i with | some s' => execWith f s' (a ++ b) | none => none) =
      (match f s i with | some s' => execWith f s' a | none => none).bind _
    cases f s i with
    | none => rfl
    | some s' => exact ih s'

/-- The histories of the pool account (see the module doc). -/
inductive History (V : Verifier) (decProof : ByteArray → V.Proof) : SvmState → AccountView → List (Instr V) → Prop
  /-- A fresh pool account: 528 zero data bytes. -/
  | fresh {s : SvmState} {pool : AccountView} :
      (∀ j < poolDataLen, s.mem (pool + ABI.accDataOffset + j.toUInt64) = 0) → History V decProof s pool []
  /-- Between program runs the pool's data bytes do not change; the account may sit at another address. -/
  | carry {s s2 : SvmState} {pool pool2 : AccountView} {tr : List (Instr V)} :
      History V decProof s pool tr →
      (∀ j < poolDataLen,
        s2.mem (pool2 + ABI.accDataOffset + j.toUInt64) = s.mem (pool + ABI.accDataOffset + j.toUInt64)) →
      History V decProof s2 pool2 tr
  /-- A successful deposit (accounts as the loader lays them out, System Transfer as T6 describes). -/
  | deposit {s s' : SvmState} {pool depositor sys : AccountView} {progId cPtr : Ptr} {u : Unit}
      {tr : List (Instr V)} :
      History V decProof s pool tr → DepositLayout pool depositor sys cPtr → SystemTransferSpec s.cpiHandler →
      PoolProgram.deposit pool depositor sys progId cPtr s = .ok u s' →
      History V decProof s' pool (tr ++ [.deposit (word s.mem cPtr)])
  /-- A successful withdrawal, with any verifier routine meeting A3. -/
  | withdraw {s s' : SvmState} {pool recipient : AccountView} {progId nfPtr proofPtr : Ptr} {u : Unit}
      {vr : VerifyFn} {tr : List (Instr V)} :
      History V decProof s pool tr → VerifierRoutineSpec V decProof vr →
      WithdrawLayout pool recipient nfPtr proofPtr →
      PoolProgram.withdraw vr pool recipient progId nfPtr proofPtr s = .ok u s' →
      History V decProof s' pool (tr ++ [.withdraw (word s.mem nfPtr) (word s.mem (recipient + ABI.accKeyOffset))
        (decProof (bytesAt s.mem proofPtr proofLen))])

/-- **R over a history**: the model accepts the history and the pool account decodes to the model's state. -/
theorem history_decodes {V : Verifier} {decProof : ByteArray → V.Proof} {s : SvmState} {pool : AccountView}
    {tr : List (Instr V)} (h : History V decProof s pool tr) :
    ∃ st, execWith (step poolCfg V) init tr = some st ∧ Decodes s pool st := by
  induction h with
  | fresh hz => exact ⟨init, rfl, decodes_fresh hz⟩
  | carry _ hb ih =>
    obtain ⟨st, he, hd⟩ := ih
    exact ⟨st, he, decodes_transport hd hb⟩
  | deposit _ hL hT hrun ih =>
    obtain ⟨st, he, hd⟩ := ih
    obtain ⟨-, ⟨st', hs, hd'⟩, -⟩ := deposit_refines V _ _ _ _ _ _ _ _ _ hL hT hd hrun
    refine ⟨st', ?_, hd'⟩
    rw [execWith_append, he]
    show (match step poolCfg V st _ with | some s' => execWith _ s' [] | none => none) = _
    rw [hs]; rfl
  | withdraw _ hA3 hL hrun ih =>
    obtain ⟨st, he, hd⟩ := ih
    obtain ⟨-, ⟨st', hs, hd'⟩, -⟩ := withdraw_refines V decProof _ hA3 _ _ _ _ _ _ _ _ _ hL hd hrun
    refine ⟨st', ?_, hd'⟩
    rw [execWith_append, he]
    show (match step poolCfg V st _ with | some s' => execWith _ s' [] | none => none) = _
    rw [hs]; rfl

/-- **P1 for the program**: no nullifier is spent twice in any history. -/
theorem history_p1 {V : Verifier} {decProof : ByteArray → V.Proof} {s : SvmState} {pool : AccountView}
    {tr : List (Instr V)} (h : History V decProof s pool tr) : (spent tr).Nodup := by
  obtain ⟨st, he, -⟩ := history_decodes h
  exact nullifier_once poolCfg V tr st he

/-- **P2 for the program**: in any history, the total withdrawn never exceeds the total deposited. -/
theorem history_p2 {V : Verifier} {decProof : ByteArray → V.Proof} {s : SvmState} {pool : AccountView}
    {tr : List (Instr V)} (h : History V decProof s pool tr) : withdrawnTotal poolCfg tr ≤ depositedTotal poolCfg tr := by
  obtain ⟨st, he, -⟩ := history_decodes h
  exact withdrawn_le_deposited poolCfg V tr st he

/-- **P3 for the program**: every withdrawal in a history was accepted by the verifier for exactly the pool's
commitments at that moment, its nullifier and its recipient. -/
theorem history_p3 {V : Verifier} {decProof : ByteArray → V.Proof} {s : SvmState} {pool : AccountView}
    {tr : List (Instr V)} (h : History V decProof s pool tr) :
    ∀ (pre post : List (Instr V)) (nf r : Word) (π : V.Proof), tr = pre ++ .withdraw nf r π :: post →
      ∃ st, execWith (step poolCfg V) init pre = some st ∧ V.verify ⟨st.commitments, nf, r⟩ π = true := by
  intro pre post nf r π htr
  obtain ⟨st, he, -⟩ := history_decodes h
  rw [htr, execWith_append] at he
  cases hp : execWith (step poolCfg V) init pre with
  | none => rw [hp] at he; cases he
  | some sp =>
    rw [hp] at he
    change (match step poolCfg V sp (.withdraw nf r π) with
      | some s' => execWith _ s' post | none => none) = some st at he
    cases hs : step poolCfg V sp (.withdraw nf r π) with
    | none => rw [hs] at he; cases he
    | some s' => exact ⟨sp, rfl, only_valid_proof poolCfg V sp nf r π s' hs⟩

/-- **P4 for the program**: under A1/A2, in any history every spent nullifier is backed by its own deposit. -/
theorem history_p4 {V : Verifier} {decProof : ByteArray → V.Proof} {Secret : Type} {com nf : Secret → Word}
    (hC : CryptoAssumptions V com nf) {s : SvmState} {pool : AccountView} {tr : List (Instr V)}
    (h : History V decProof s pool tr) :
    ∃ backing : List Word, backing.length = (spent tr).length ∧ backing.Nodup ∧ (∀ c ∈ backing, c ∈ deposits tr) ∧
      (∀ p ∈ backing.zip (spent tr), ∃ x, com x = p.1 ∧ nf x = p.2) := by
  obtain ⟨st, he, -⟩ := history_decodes h
  exact backed_by_distinct_deposits poolCfg V com nf hC tr st he

end PoolProgram

namespace PoolProgram.Examples

open LeanSVM Kit Pool PoolProgram
open Pool.Examples (Vex toyCom toyNf)

/-- **Non-vacuity of the history theorems**: a real history, from a fresh pool account, with one deposit and one
withdrawal, the withdrawal checked by a sound verifier (`Vex`, which meets A1/A2). -/
theorem nv_history : ∃ (s : SvmState) (pool : AccountView) (tr : List (Instr Vex)),
    History Vex decFirst32 s pool tr ∧ 1 ≤ (spent tr).length := by
  obtain ⟨u1, s1, h1, hp1⟩ := okWith_ok
    (p := fun s1 => (List.range poolDataLen).all fun j =>
      sWd.mem (poolAcc + ABI.accDataOffset + j.toUInt64) == s1.mem (poolAcc + ABI.accDataOffset + j.toUInt64))
    (r := deposit poolAcc recipAcc sysAcc progKey nfAt sDep) (by decide +kernel)
  obtain ⟨u2, s2, h2, -⟩ := okWith_ok (p := fun _ => true)
    (r := withdraw (verifyDecoded Vex decFirst32) poolAcc recipAcc progKey nfAt proofAt sWd) (by decide +kernel)
  have hfresh : ∀ j < poolDataLen, sDep.mem (poolAcc + ABI.accDataOffset + j.toUInt64) = 0 := by
    have : (List.range poolDataLen).all (fun j => sDep.mem (poolAcc + ABI.accDataOffset + j.toUInt64) == 0) := by
      decide +kernel
    intro j hj
    simpa using List.all_eq_true.mp this j (List.mem_range.mpr hj)
  have hcarry : ∀ j < poolDataLen,
      sWd.mem (poolAcc + ABI.accDataOffset + j.toUInt64) = s1.mem (poolAcc + ABI.accDataOffset + j.toUInt64) := by
    intro j hj
    simpa using List.all_eq_true.mp hp1 j (List.mem_range.mpr hj)
  have hD := History.deposit (V := Vex) (decProof := decFirst32) (History.fresh hfresh)
    (by unfold DepositLayout InInput Disjoint; decide) nv_r_t6 h1
  have hC := History.carry (pool2 := poolAcc) hD hcarry
  have hW := History.withdraw hC (verifyDecoded_spec Vex decFirst32)
    (by unfold WithdrawLayout InInput Disjoint; decide) h2
  exact ⟨_, _, _, hW, by simp [spent]⟩

end PoolProgram.Examples
