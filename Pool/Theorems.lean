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
  -- One step appends its nullifier (if any) to a list that stays duplicate-free.
  have hstep : ∀ (s : State) (i : Instr V) (s' : State), step cfg V s i = some s' →
      s'.nullifiers = s.nullifiers ++ spent [i] ∧ (s.nullifiers.Nodup → s'.nullifiers.Nodup) := by
    intro s i s' h
    cases i with
    | deposit c =>
      simp only [step] at h
      split at h
      · cases h; simp [spent]
      · cases h
    | withdraw n r π =>
      simp only [step] at h
      split at h
      · rename_i hc
        cases h
        refine ⟨by simp [spent], fun hn => ?_⟩
        rw [List.nodup_append]
        refine ⟨hn, by simp, fun a ha b hb e => ?_⟩
        simp only [List.mem_singleton] at hb
        exact hc.1 (hb ▸ e ▸ ha)
      · cases h
  have key : ∀ (tr : List (Instr V)) (s₀ s : State), execWith (step cfg V) s₀ tr = some s →
      s.nullifiers = s₀.nullifiers ++ spent tr ∧ (s₀.nullifiers.Nodup → s.nullifiers.Nodup) := by
    intro tr
    induction tr with
    | nil => intro s₀ s h; cases h; simp [spent]
    | cons i is ih =>
      intro s₀ s h
      simp only [execWith] at h
      split at h
      · rename_i s₁ h₁
        obtain ⟨e₁, n₁⟩ := hstep s₀ i s₁ h₁
        obtain ⟨e, n⟩ := ih s₁ s h
        refine ⟨?_, fun hn => n (n₁ hn)⟩
        rw [e, e₁, List.append_assoc]
        congr 1
        simp [spent, List.filterMap_cons]
        cases i <;> rfl
      · cases h
  intro tr s h
  obtain ⟨e, n⟩ := key tr init s h
  have : s.nullifiers = spent tr := by simpa [init] using e
  exact this ▸ n List.nodup_nil

/-- P2 (holds for every verifier: no crypto assumption) -/
theorem withdrawn_le_deposited (cfg : Config) (V : Verifier) : WithdrawnLeDeposited cfg (step cfg V) := by
  -- One step appends its commitment or its nullifier, and a withdraw needs fewer withdrawals than deposits.
  have hstep : ∀ (s : State) (i : Instr V) (s' : State), step cfg V s i = some s' →
      s'.commitments = s.commitments ++ deposits [i] ∧ s'.nullifiers = s.nullifiers ++ spent [i] ∧
      (s.nullifiers.length ≤ s.commitments.length → s'.nullifiers.length ≤ s'.commitments.length) := by
    intro s i s' h
    cases i with
    | deposit c =>
      simp only [step] at h
      split at h
      · cases h; simp [deposits, spent]; omega
      · cases h
    | withdraw n r π =>
      simp only [step] at h
      split at h
      · rename_i hc
        cases h
        simp [deposits, spent]; omega
      · cases h
  have key : ∀ (tr : List (Instr V)) (s₀ s : State), execWith (step cfg V) s₀ tr = some s →
      s.commitments = s₀.commitments ++ deposits tr ∧ s.nullifiers = s₀.nullifiers ++ spent tr ∧
      (s₀.nullifiers.length ≤ s₀.commitments.length → s.nullifiers.length ≤ s.commitments.length) := by
    intro tr
    induction tr with
    | nil => intro s₀ s h; cases h; simp [deposits, spent]
    | cons i is ih =>
      intro s₀ s h
      simp only [execWith] at h
      split at h
      · rename_i s₁ h₁
        obtain ⟨c₁, e₁, l₁⟩ := hstep s₀ i s₁ h₁
        obtain ⟨c, e, l⟩ := ih s₁ s h
        refine ⟨?_, ?_, fun hl => l (l₁ hl)⟩
        · rw [c, c₁, List.append_assoc]; cases i <;> rfl
        · rw [e, e₁, List.append_assoc]; cases i <;> rfl
      · cases h
  intro tr s h
  obtain ⟨c, e, l⟩ := key tr init s h
  simp only [init, List.nil_append] at c e l
  have hlen : (spent tr).length ≤ (deposits tr).length := c ▸ e ▸ l (Nat.le_refl 0)
  exact Nat.mul_le_mul_left cfg.denom hlen

/-- P3 -/
theorem only_valid_proof (cfg : Config) (V : Verifier) : OnlyValidProof (step cfg V) := by
  intro s n r π s' h
  simp only [step] at h
  split at h
  · rename_i hc; exact hc.2.2
  · cases h

/-- P4 (the only theorem that uses A1 and A2) -/
theorem backed_by_distinct_deposits (cfg : Config) (V : Verifier) {Secret : Type} (com nf : Secret → Word)
    (h : CryptoAssumptions V com nf) : BackedByDistinctDeposits com nf (step cfg V) := by
  -- The invariant: a backing list for the nullifiers recorded so far. Besides what P4 asks, every backing
  -- commitment opens to *some* recorded nullifier; with A2 that keeps the list duplicate-free when it grows.
  let Inv : State → Prop := fun s => ∃ b : List Word,
    b.length = s.nullifiers.length ∧ b.Nodup ∧ (∀ c ∈ b, c ∈ s.commitments) ∧
    (∀ c ∈ b, ∃ x, com x = c ∧ nf x ∈ s.nullifiers) ∧
    (∀ p ∈ b.zip s.nullifiers, ∃ x, com x = p.1 ∧ nf x = p.2)
  have hstep : ∀ (s : State) (i : Instr V) (s' : State), step cfg V s i = some s' →
      s'.commitments = s.commitments ++ deposits [i] ∧ s'.nullifiers = s.nullifiers ++ spent [i] ∧
      (Inv s → Inv s') := by
    intro s i s' hs
    cases i with
    | deposit c =>
      simp only [step] at hs
      split at hs
      · cases hs
        refine ⟨by simp [deposits], by simp [spent], ?_⟩
        rintro ⟨b, hl, hd, hm, ho, hz⟩
        exact ⟨b, hl, hd, fun c' hc' => List.mem_append_left _ (hm c' hc'), ho, hz⟩
      · cases hs
    | withdraw n r π =>
      simp only [step] at hs
      split at hs
      · rename_i hc
        obtain ⟨hn, -, hv⟩ := hc
        cases hs
        refine ⟨by simp [deposits], by simp [spent], ?_⟩
        rintro ⟨b, hl, hd, hm, ho, hz⟩
        -- A1: the accepted proof gives a secret x whose commitment is listed and whose nullifier is n.
        obtain ⟨x, hxc, hxn⟩ := h.sound _ π hv
        dsimp only at hxc hxn ⊢
        refine ⟨b ++ [com x], by simp [hl], ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hd, by simp, fun a ha c hc e => ?_⟩
          simp only [List.mem_singleton] at hc
          subst hc; subst e
          -- com x was already backing an earlier nullifier nf y; A2 gives n = nf y, already recorded.
          obtain ⟨y, hy, hyn⟩ := ho _ ha
          have : nf x = nf y := h.binding x y hy.symm
          exact hn (hxn ▸ this ▸ hyn)
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hm c hc
          · simp only [List.mem_singleton] at hc; subst hc; exact hxc
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨y, hy, hyn⟩ := ho c hc; exact ⟨y, hy, List.mem_append_left _ hyn⟩
          · simp only [List.mem_singleton] at hc; subst hc; exact ⟨x, rfl, by simp [hxn]⟩
        · intro p hp
          rw [List.zip_append hl] at hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hz p hp
          · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
            subst hp; exact ⟨x, rfl, hxn⟩
      · cases hs
  have key : ∀ (tr : List (Instr V)) (s₀ s : State), execWith (step cfg V) s₀ tr = some s →
      s.commitments = s₀.commitments ++ deposits tr ∧ s.nullifiers = s₀.nullifiers ++ spent tr ∧
      (Inv s₀ → Inv s) := by
    intro tr
    induction tr with
    | nil => intro s₀ s h; cases h; simp [deposits, spent]
    | cons i is ih =>
      intro s₀ s h
      simp only [execWith] at h
      split at h
      · rename_i s₁ h₁
        obtain ⟨c₁, e₁, l₁⟩ := hstep s₀ i s₁ h₁
        obtain ⟨c, e, l⟩ := ih s₁ s h
        refine ⟨?_, ?_, fun hl => l (l₁ hl)⟩
        · rw [c, c₁, List.append_assoc]; cases i <;> rfl
        · rw [e, e₁, List.append_assoc]; cases i <;> rfl
      · cases h
  intro tr s hx
  obtain ⟨c, e, l⟩ := key tr init s hx
  have h0 : Inv init := ⟨[], rfl, List.nodup_nil, by simp, by simp, by simp⟩
  obtain ⟨b, hl, hd, hm, -, hz⟩ := l h0
  simp only [init, List.nil_append] at c e
  rw [c] at hm; rw [e] at hl hz
  exact ⟨b, hl, hd, hm, hz⟩

/-! Non-vacuity -/
theorem nv1a : NV1a := by
  -- Deposits 1 and 3 (secrets 0 and 1), then both are withdrawn: nullifiers 0 and 2, proofs 0 and 1.
  exact ⟨[.deposit 1, .deposit 3, .withdraw 0 7 0, .withdraw 2 7 1], _, rfl, by decide⟩
theorem nv1b : NV1b := by
  -- Without recording the nullifier, secret 0 withdraws twice with nullifier 0.
  intro h
  exact absurd (h [.deposit 1, .withdraw 0 7 0, .withdraw 0 7 0] _ rfl) (by decide)
theorem nv2a : NV2a := by
  exact ⟨[.deposit 1, .deposit 3, .withdraw 0 7 0, .withdraw 2 7 1], _, rfl, by decide⟩
theorem nv2b : NV2b := by
  -- Without the count check: one deposit, two withdrawals.
  intro h
  exact absurd (h [.deposit 1, .withdraw 0 7 (), .withdraw 2 7 ()] _ rfl) (by decide)
theorem nv3a : NV3a := by
  exact ⟨⟨[1], []⟩, 0, 7, 0, _, rfl⟩
theorem nv3b : NV3b := by
  -- Without the proof check, a withdrawal succeeds although `Vnone` rejects everything.
  intro h
  exact absurd (h ⟨[1], []⟩ 0 7 () _ rfl) (by decide)
theorem nv4a : NV4a := by
  refine ⟨⟨fun p x hv => ⟨x, ?_⟩, fun x y e => ?_⟩, ?_⟩
  · simpa using hv
  · exact Nat.add_right_cancel (e : 2 * x + 1 = 2 * y + 1)
  · exact ⟨[.deposit 1, .withdraw 0 7 0], _, rfl, by decide⟩
theorem nv4b : NV4b := by
  -- Proof 0 (secret 0) is replayed with nullifiers 100 and 102. A backing for nullifier 100 would be the
  -- commitment of secret 50, which is 101; only 1 and 3 were deposited.
  intro h
  obtain ⟨b, hl, -, hm, hz⟩ :=
    h [.deposit 1, .deposit 3, .withdraw 100 7 0, .withdraw 102 7 0] _ rfl
  match b, hl with
  | [c₁, c₂], _ =>
    obtain ⟨x, hx, hxn⟩ := hz (c₁, 100) (by simp [spent])
    have hc := hm c₁ (by simp)
    simp only [deposits, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    have hx : 2 * x + 1 = c₁ := hx
    have hxn : 2 * x = 100 := hxn
    rw [hxn] at hx
    rcases hc with rfl | rfl <;> exact absurd hx (by decide)

end Pool
