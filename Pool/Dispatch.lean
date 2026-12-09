import Pool.Program

/-!
# The entrypoint's dispatch (SPEC §4.6, PR8)

R and the history corollary are about the two handlers. This file closes the gap between them and the entrypoint
the loader calls, for the Lean source (the bytecode is a separate question, SPEC §5):

* `entrypoint_ok`: every successful run of the entrypoint is a run of exactly one handler: with exactly 3 accounts,
  33 data bytes and tag 0, `deposit` on the parsed accounts and `c` at data byte 1; with exactly 2 accounts, 417
  bytes and tag 1, `withdraw` with the deployed Groth16 routine on the parsed accounts, `nf` at data byte 1 and the
  proof at byte 33. The parse reads only (the state it hands the handler is the one the entrypoint got).
* `entrypoint_deposit`, `entrypoint_withdraw`: conversely, such an input runs exactly that handler (same result,
  success or error).
* `entrypoint_count`, `entrypoint_tag3`, `entrypoint_tag2`: so everything else errors: any other account count, or
  data of the wrong length or tag for the count.

The parsed accounts are lean-svm's (`Input.parseStrict2` / `parseStrict3`, with its own soundness theorems: the
accounts are full, non-duplicate entries, and the count is at least 2 / 3).
-/

namespace PoolProgram

open LeanSVM Kit Pool

private theorem rawLoadU64_eq (p : Ptr) (s : SvmState) : rawLoadU64 p s = .ok (s.readU64 p) s := rfl

private theorem loadU8_eq (p : Ptr) (s : SvmState) : loadU8 p 0 s = .ok (s.readU8 p) s := by
  simp [loadU8, rawLoadU8]

private theorem sbind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : SolanaM.bind m f s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := bind_ok h

/-- **Dispatch.** A successful run of the entrypoint is a successful run of exactly one handler, on the parsed
accounts and the instruction's fields, from the state the entrypoint was given. -/
theorem entrypoint_ok {input : Ptr} {s s' : SvmState} {u : Unit} (h : entrypoint input s = .ok u s') :
    (s.readU64 input = 3 ∧ ∃ pool depositor sys ix progId,
        Input.parseStrict3 input Err.invalidAccountData s = .ok (pool, depositor, sys, ix, progId) s ∧
        ix.len = 33 ∧ s.readU8 ix.ptr = 0 ∧
        deposit pool depositor sys progId (ix.ptr + 1) s = .ok () s') ∨
    (s.readU64 input = 2 ∧ ∃ pool recipient ix progId,
        Input.parseStrict2 input Err.invalidAccountData s = .ok (pool, recipient, ix, progId) s ∧
        ix.len = 417 ∧ s.readU8 ix.ptr = 1 ∧
        withdraw Groth16.verify pool recipient progId (ix.ptr + 1) (ix.ptr + 33) s = .ok () s') := by
  simp only [entrypoint, Input.numAccounts, Bind.bind, SolanaM.bind, rawLoadU64] at h
  split at h
  · -- three accounts: deposit
    rename_i h3
    obtain ⟨⟨pool, depositor, sys, ix, progId⟩, s1, hp, k1⟩ := sbind_ok h
    obtain ⟨_, s2, hl, k2⟩ := sbind_ok k1
    obtain ⟨hl, e2⟩ := require_ok hl
    obtain ⟨t, s3, ht, k3⟩ := sbind_ok k2
    rw [e2, loadU8_eq] at ht
    obtain ⟨_, s4, htag, k4⟩ := sbind_ok k3
    obtain ⟨htag, e4⟩ := require_ok htag
    have e1 := (Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1
    cases ht; subst e4 e2 e1
    exact Or.inl ⟨by simpa using h3, pool, depositor, sys, ix, progId, hp, by simpa using hl, by simpa using htag, k4⟩
  · split at h
    · -- two accounts: withdraw
      rename_i h2
      obtain ⟨⟨pool, recipient, ix, progId⟩, s1, hp, k1⟩ := sbind_ok h
      obtain ⟨_, s2, hl, k2⟩ := sbind_ok k1
      obtain ⟨hl, e2⟩ := require_ok hl
      obtain ⟨t, s3, ht, k3⟩ := sbind_ok k2
      rw [e2, loadU8_eq] at ht
      obtain ⟨_, s4, htag, k4⟩ := sbind_ok k3
      obtain ⟨htag, e4⟩ := require_ok htag
      have e1 := (Input.parseStrict2_sound _ _ _ _ _ _ _ _ hp).1
      cases ht; subst e4 e2 e1
      exact Or.inr ⟨by simpa using h2, pool, recipient, ix, progId, hp, by simpa using hl, by simpa using htag, k4⟩
    · split at h <;> simp [SolanaM.fail] at h

/-- Only 2 or 3 accounts can succeed: fewer fail with `NotEnoughAccountKeys`, more with `InvalidArgument`. -/
theorem entrypoint_count {input : Ptr} {s s' : SvmState} {u : Unit} (h : entrypoint input s = .ok u s') :
    s.readU64 input = 2 ∨ s.readU64 input = 3 := by
  rcases entrypoint_ok h with ⟨h3, -⟩ | ⟨h2, -⟩
  · exact Or.inr h3
  · exact Or.inl h2

/-- With 3 accounts, only 33 data bytes with tag 0 (a deposit) can succeed. -/
theorem entrypoint_tag3 {input : Ptr} {s s' : SvmState} {u : Unit} (h : entrypoint input s = .ok u s')
    (h3 : s.readU64 input = 3) :
    ∃ pool depositor sys ix progId,
      Input.parseStrict3 input Err.invalidAccountData s = .ok (pool, depositor, sys, ix, progId) s ∧
      ix.len = 33 ∧ s.readU8 ix.ptr = 0 := by
  rcases entrypoint_ok h with ⟨-, pool, depositor, sys, ix, progId, hp, hl, ht, -⟩ | ⟨h2, -⟩
  · exact ⟨pool, depositor, sys, ix, progId, hp, hl, ht⟩
  · rw [h3] at h2; cases h2

/-- With 2 accounts, only 417 data bytes with tag 1 (a withdrawal) can succeed. -/
theorem entrypoint_tag2 {input : Ptr} {s s' : SvmState} {u : Unit} (h : entrypoint input s = .ok u s')
    (h2 : s.readU64 input = 2) :
    ∃ pool recipient ix progId,
      Input.parseStrict2 input Err.invalidAccountData s = .ok (pool, recipient, ix, progId) s ∧
      ix.len = 417 ∧ s.readU8 ix.ptr = 1 := by
  rcases entrypoint_ok h with ⟨h3, -⟩ | ⟨-, pool, recipient, ix, progId, hp, hl, ht, -⟩
  · rw [h2] at h3; cases h3
  · exact ⟨pool, recipient, ix, progId, hp, hl, ht⟩

/-- **Routing, deposit.** Three accounts, 33 data bytes, tag 0: the entrypoint *is* `deposit` on the parsed accounts
and `c` at data byte 1 (the same result, success or error). -/
theorem entrypoint_deposit {input : Ptr} {s : SvmState} {pool depositor sys : AccountView} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} (h3 : s.readU64 input = 3)
    (hp : Input.parseStrict3 input Err.invalidAccountData s = .ok (pool, depositor, sys, ix, progId) s)
    (hl : ix.len = 33) (ht : s.readU8 ix.ptr = 0) :
    entrypoint input s = deposit pool depositor sys progId (ix.ptr + 1) s := by
  simp only [entrypoint, Input.numAccounts, Bind.bind, SolanaM.bind, rawLoadU64_eq, h3, beq_self_eq_true,
    ↓reduceIte]
  rw [hp]
  simp only [hl, SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure, loadU8_eq, ht]

/-- **Routing, withdraw.** Two accounts, 417 data bytes, tag 1: the entrypoint *is* `withdraw` with the deployed
Groth16 routine on the parsed accounts, `nf` at data byte 1 and the proof at byte 33. -/
theorem entrypoint_withdraw {input : Ptr} {s : SvmState} {pool recipient : AccountView} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} (h2 : s.readU64 input = 2)
    (hp : Input.parseStrict2 input Err.invalidAccountData s = .ok (pool, recipient, ix, progId) s)
    (hl : ix.len = 417) (ht : s.readU8 ix.ptr = 1) :
    entrypoint input s = withdraw Groth16.verify pool recipient progId (ix.ptr + 1) (ix.ptr + 33) s := by
  simp only [entrypoint, Input.numAccounts, Bind.bind, SolanaM.bind, rawLoadU64_eq, h2,
    show ((2 : UInt64) == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [hp]
  simp only [hl, SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure, loadU8_eq, ht]

end PoolProgram
