import Pool.RefinementExamples

/-!
# R's non-vacuity: the parts that can be proven before the program exists

* `nv_r_t6`, `nv_r_a3`, `nv_r_fresh`: R's hypotheses are satisfiable.
* `nv_rb`: R is false for `Buggy.withdrawNoRecord`.

R itself (`Refines blsR V decProof Program.deposit Program.withdraw`) and the (a) witnesses `NV_Ra_deposit`,
`NV_Ra_withdraw` are stated and proven with the program.
-/

namespace PoolProgram.Examples

open LeanSVM Kit Pool PoolProgram

/-- `p` of the final state of a successful run, `false` for a failed one (as in `Vault.Theorems`). -/
def okWith (p : SvmState → Bool) : SvmStep Unit → Bool
  | .ok _ s' => p s'
  | .err _ _ => false

theorem okWith_ok {p : SvmState → Bool} {r : SvmStep Unit} (h : okWith p r = true) :
    ∃ u s', r = .ok u s' ∧ p s' = true := by
  cases r with
  | ok u s' => exact ⟨u, s', rfl, h⟩
  | err _ _ => cases h

/-- T6 holds of lean-svm's own model of the System program's `Transfer`. -/
theorem nv_r_t6 : NV_R_T6 := by
  intro mem inv src dst rest hkey hlen hop hinfos hrc
  simp only [key, Prod.mk.injEq] at hkey
  obtain ⟨k0, k1, k2, k3⟩ := hkey
  have e : ∀ a, ({ mem := mem } : SvmState).readU64 a = memReadU64 mem a := fun _ => rfl
  simp only [e] at k0 k1 k2 k3
  have hsys : (memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0 := by
    rw [k0, k1, k2, k3]; rfl
  rw [UInt64.le_iff_toNat_le] at hlen
  have h4 : ¬ inv.dataLen < 4 := by rw [UInt64.lt_iff_toNat_lt]; simp at hlen ⊢; omega
  have h12 : ¬ inv.dataLen < 12 := by rw [UInt64.lt_iff_toNat_lt]; simp at hlen ⊢; omega
  unfold defaultCpiHandler at hrc ⊢
  simp only [hsys, ite_true, h4, h12, ite_false, hop, hinfos, show ((2 : UInt32) == 2) = true from rfl] at hrc ⊢
  split at hrc
  · simp at hrc
  rename_i hw
  split at hrc
  · simp at hrc
  rename_i hlt
  split at hrc
  · simp at hrc
  rename_i hov
  simp only [hw, hlt, hov, ite_false]
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hw
  refine ⟨hw.1, hw.2, ?_, ?_, rfl⟩
  · rw [UInt64.lt_iff_toNat_lt] at hlt; omega
  · have := UInt64.toNat_add (memReadU64 (memWriteU64 mem src.lamportsPtr
      (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr)
      (memReadU64 mem (inv.dataPtr + 4))
    rw [UInt64.lt_iff_toNat_lt] at hov
    have ha := (memReadU64 (memWriteU64 mem src.lamportsPtr
      (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr).toNat_lt_size
    have hb := (memReadU64 mem (inv.dataPtr + 4)).toNat_lt_size
    simp only [UInt64.size] at ha hb
    omega

/-- A fresh pool decodes to `init`. -/
theorem nv_r_fresh : NV_R_fresh := by
  unfold NV_R_fresh Decodes
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · show [] = _; rw [show depositCount sFresh poolAcc = 0 by decide +kernel]; rfl
  · show [] = _; rw [show withdrawCount sFresh poolAcc = 0 by decide +kernel]; rfl

/-- A3 holds of the routine that computes `V.verify` of what it reads, for every `V`. -/
theorem nv_r_a3 : NV_R_A3 := by
  intro V decProof
  refine ⟨fun pool nfPtr keyPtr proofPtr s =>
    .ok (V.verify ⟨(decoded s pool).commitments, word s.mem nfPtr, word s.mem keyPtr⟩
      (decProof (bytesAt s.mem proofPtr proofLen))) s, ?_⟩
  intro pool nfPtr keyPtr proofPtr s s' b st hd h
  simp only [SvmStep.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, fun _ _ => rfl, by cases s; rfl⟩
  rw [hd.2.2.1]; rfl

/-- R is false for the withdraw that never records the nullifier: on the one-deposit pool, with a verifier that
accepts every proof, it succeeds and leaves the withdrawal count at 0, while the model's step records one
nullifier. -/
theorem nv_rb : NV_Rb := by
  intro hR
  have hA3 : VerifierRoutineSpec Pool.Examples.Vall (fun _ => ()) acceptAll := by
    intro pool nfPtr keyPtr proofPtr s s' b st _ h
    simp only [acceptAll, SvmStep.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl, by cases s; rfl⟩
  have hlay : WithdrawLayout poolAcc recipAcc nfAt proofAt := by
    unfold WithdrawLayout InInput Disjoint; decide
  have hdec : Decodes sOne poolAcc (decoded sOne poolAcc) :=
    ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel⟩
  obtain ⟨u, s', hrun, hp⟩ := okWith_ok (p := fun s' => withdrawCount s' poolAcc == 0)
    (r := Buggy.withdrawNoRecord acceptAll poolAcc recipAcc progKey nfAt proofAt sOne) (by decide +kernel)
  obtain ⟨-, ⟨st', hstep, hdec'⟩, -⟩ := hR acceptAll hA3 _ _ _ _ _ _ _ _ _ hlay hdec hrun
  -- The model's step records the nullifier ...
  have hlen : st'.nullifiers.length = (decoded sOne poolAcc).nullifiers.length + 1 := by
    simp only [step] at hstep
    split at hstep
    · cases hstep; simp
    · cases hstep
  -- ... but the pool after the buggy run still counts no withdrawal.
  have h0 : withdrawCount s' poolAcc = 0 := by simpa using hp
  rw [hdec'.2.2.2.1] at hlen
  simp [h0] at hlen

end PoolProgram.Examples
