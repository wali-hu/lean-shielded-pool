import Pool.ProgramLemmas

/-!
# R for the pool program

`deposit_refines` and `withdraw_refines`: the real handlers (`Pool.Program`) refine the model (SPEC §4.3), so
`program_refines : Refines blsR V decProof deposit withdraw` for every verifier `V` and proof decoding.
-/

namespace PoolProgram

open LeanSVM LeanSVM.CPI Kit Pool

set_option maxHeartbeats 2000000 in
/-- **R for deposit**, for the deployed bound `blsR` and every verifier. -/
theorem deposit_refines (V : Verifier) : DepositRefines blsR V deposit := by
  intro pool depositor sys progId cPtr s s' u st hL hT hD h
  obtain ⟨LP, LD, LS, LC, dPD, dPS, dDS, dCP, dCD, dCS⟩ := hL
  unfold deposit at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨c0, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, hc0⟩ := beLimb_ok h1; rw [hs] at h
  obtain ⟨c1, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, hc1⟩ := beLimb_ok h1; rw [hs] at h
  obtain ⟨c2, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, hc2⟩ := beLimb_ok h1; rw [hs] at h
  obtain ⟨c3, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, hc3⟩ := beLimb_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hR, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hZ, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hF, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, hA⟩ := absent_ok h1; rw [hs] at h
  obtain ⟨_, s2, hT2, h⟩ := bind_ok h
  obtain ⟨_, s3, hM, h⟩ := bind_ok h
  -- the count, the layout as numbers
  rw [UInt64.add_zero] at hF hA hM h
  have hdcN : depositCount s pool = (s.readU64 (pool + ABI.accDataOffset)).toNat := rfl
  generalize s.readU64 (pool + ABI.accDataOffset) = dc at hF hA hM h hdcN
  have hdc8 : dc.toNat < 8 := by simpa [UInt64.lt_iff_toNat_lt] using hF
  simp only [InInput, Disjoint, header, poolDataLen, N, inputStart, UInt64.reduceToNat] at LP LD LS LC dPD dPS dDS dCP dCD dCS
  have hP88 : (pool + ABI.accDataOffset).toNat = pool.toNat + 88 := data_nat (by omega)
  have hdst : (pool + ABI.accDataOffset + (16 + 32 * dc)).toNat = pool.toNat + 104 + 32 * dc.toNat := by
    have e1 : (32 * dc).toNat = 32 * dc.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (16 + 32 * dc).toNat = 16 + 32 * dc.toNat := by rw [UInt64.toNat_add, e1]; simp; omega
    rw [UInt64.toNat_add, hP88, e2]; omega
  have hDl : (depositor + ABI.accLamportsOffset).toNat = depositor.toNat + 72 :=
    add_nat (by simp [ABI.accLamportsOffset]; omega)
  have hPl : (pool + ABI.accLamportsOffset).toNat = pool.toNat + 72 :=
    add_nat (by simp [ABI.accLamportsOffset]; omega)
  -- the System transfer
  have hkey : key s (sys + 8) = (0, 0, 0, 0) := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := hk
    simp only [key, UInt64.add_assoc, UInt64.reduceAdd, k0, k1, k2, k3]
  obtain ⟨t1, t2, t3, tF, tR⟩ := transferIn_ok (sys := sys) LS LD ⟨LP.1, by simp only [header]; omega⟩ hT hkey
    (apart_of_nat (by rw [hDl]; omega) (by rw [hPl]; omega) (by rw [hDl, hPl]; omega)) hT2
  -- the slot copy
  obtain ⟨m1, mF, mR⟩ := memcpy_ok hM (by rw [hdst]; simp; omega) (by simp; omega) (by rw [hdst]; simp; omega)
  -- the count
  simp only [AccountView.writeDataU64, rawStoreU64, UInt64.add_zero, SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hIS : inputStart.toNat = 17179869184 := rfl
  -- what changed: the two balances, the slot, the count
  have F2 : ∀ x : UInt64, (x.toNat < pool.toNat + 104 + 32 * dc.toNat ∨ pool.toNat + 136 + 32 * dc.toNat ≤ x.toNat) →
      (x.toNat < pool.toNat + 88 ∨ pool.toNat + 96 ≤ x.toNat) →
      (s3.writeU64 (pool + ABI.accDataOffset) (dc + 1)).mem x = s2.mem x := by
    intro x h3 h4
    rw [mem_writeU64_off _ _ _ _ (by rw [hP88]; omega) (by rw [hP88]; omega), mF x (by rw [hdst]; simp; omega)]
  have F : ∀ x : UInt64, 17179869184 ≤ x.toNat →
      (x.toNat < depositor.toNat + 72 ∨ depositor.toNat + 80 ≤ x.toNat) →
      (x.toNat < pool.toNat + 72 ∨ pool.toNat + 80 ≤ x.toNat) →
      (x.toNat < pool.toNat + 104 + 32 * dc.toNat ∨ pool.toNat + 136 + 32 * dc.toNat ≤ x.toNat) →
      (x.toNat < pool.toNat + 88 ∨ pool.toNat + 96 ≤ x.toNat) →
      (s3.writeU64 (pool + ABI.accDataOffset) (dc + 1)).mem x = s.mem x := by
    intro x h0 h1 h2 h3 h4
    rw [F2 x h3 h4]
    exact tF x (by rw [hIS]; exact h0) (outside_of_nat (by rw [hDl]; omega) (by rw [hDl]; omega))
      (outside_of_nat (by rw [hPl]; omega) (by rw [hPl]; omega))
  have hbD : bal (s3.writeU64 (pool + ABI.accDataOffset) (dc + 1)) depositor = bal s2 depositor :=
    readU64_congr2 fun k hk => by
      have e := toNat_add_nat (a := depositor + ABI.accLamportsOffset) (j := k) (by rw [hDl]; omega)
      rw [hDl] at e; exact F2 _ (by omega) (by omega)
  have hbP : bal (s3.writeU64 (pool + ABI.accDataOffset) (dc + 1)) pool = bal s2 pool :=
    readU64_congr2 fun k hk => by
      have e := toNat_add_nat (a := pool + ABI.accLamportsOffset) (j := k) (by rw [hPl]; omega)
      rw [hPl] at e; exact F2 _ (by omega) (by omega)
  -- the commitment
  rw [UInt64.add_zero] at hc0
  have hw : word s.mem cPtr = c0.toNat * 2 ^ 192 + c1.toNat * 2 ^ 128 + c2.toNat * 2 ^ 64 + c3.toNat := by
    rw [word_limbs, hc0, hc1, hc2, hc3]
  have hlenC : st.commitments.length = dc.toNat := by rw [hD.2.2.1]; simp [hdcN]
  have eslot : commitSlot pool dc.toNat = pool + ABI.accDataOffset + (16 + 32 * dc) := by
    unfold commitSlot; congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_mul]
  have hA' : ∀ k < 8, k < dc.toNat → key s (commitSlot pool k) ≠ key s cPtr := fun k h1 h2 => by
    have e := slot_addr pool 16 k
    simp only [show ((16 : Nat).toUInt64 : UInt64) = 16 from rfl] at e
    rw [commitSlot, ← e]; exact hA k h1 h2
  dsimp only
  refine ⟨⟨hown, by rw [beq_iff_eq.mp hlen]; rfl, hkey, ?_, ?_, ?_⟩,
    ⟨⟨st.commitments ++ [word s.mem cPtr], st.nullifiers⟩, ?_, ?_⟩, ⟨t1, by rw [hbD, t2], by rw [hbP, t3]⟩, ?_, ?_⟩
  · rw [hw]; exact limbsBelowR_lt hR
  · rw [hw]
    show c0.toNat * 2 ^ 192 + c1.toNat * 2 ^ 128 + c2.toNat * 2 ^ 64 + c3.toNat ≠ (0 : Nat)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hZ
    have z : ∀ c : UInt64, ¬ c = 0 → c.toNat ≠ 0 := fun c hc e => hc (UInt64.toNat_inj.mp e)
    have q : ∀ a b : Nat, a ≠ 0 → 0 < a * 2 ^ b := fun a b h => Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.two_pow_pos b)
    rcases hZ with ((h0 | h0) | h0) | h0
    · have := q _ 192 (z _ h0); omega
    · have := q _ 128 (z _ h0); omega
    · have := q _ 64 (z _ h0); omega
    · have := z _ h0; omega
  · intro hm
    rw [hD.2.2.1] at hm
    obtain ⟨k, hk, hwk⟩ := List.mem_map.mp hm
    rw [List.mem_range, hdcN] at hk
    exact hA' k (by omega) hk (key_eq_of_word_eq hwk)
  · simp [step, poolCfg, hlenC, hdc8]
  · refine decodes_deposit hD (by omega) (by rw [hdcN]; exact hdc8) ?_ ?_ ?_ ?_
    · show ((s3.writeU64 _ (dc + 1)).readU64 (pool + ABI.accDataOffset)).toNat = _
      rw [readU64_writeU64_same, hdcN, UInt64.toNat_add]; simp; omega
    · have h96 : (pool + ABI.accDataOffset + 8).toNat = pool.toNat + 96 := by
        rw [UInt64.toNat_add, hP88]; simp; omega
      have r : (s3.writeU64 (pool + ABI.accDataOffset) (dc + 1)).readU64 (pool + ABI.accDataOffset + 8) =
          s.readU64 (pool + ABI.accDataOffset + 8) := readU64_congr2 fun k hk => by
        have e := toNat_add_nat (a := pool + ABI.accDataOffset + 8) (j := k) (by rw [h96]; omega)
        rw [h96] at e
        exact F _ (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold withdrawCount; rw [r]
    · intro j hj
      rw [hdcN, eslot]
      have ey : (pool + ABI.accDataOffset + (16 + 32 * dc) + j.toUInt64).toNat = pool.toNat + 104 + 32 * dc.toNat + j := by
        rw [toNat_add_nat (by rw [hdst]; omega), hdst]
      have ec : (cPtr + j.toUInt64).toNat = cPtr.toNat + j := toNat_add_nat (by omega)
      rw [mem_writeU64_off _ _ _ _ (by rw [hP88]; omega) (by rw [hP88, ey]; omega), m1 j (by simpa using hj)]
      exact tF _ (by rw [hIS, ec]; omega) (outside_of_nat (by rw [hDl]; omega) (by rw [hDl, ec]; omega))
        (outside_of_nat (by rw [hPl]; omega) (by rw [hPl, ec]; omega))
    · intro x a b c
      rw [hdcN] at c
      exact F x (by omega) (by omega) (by omega) c (by omega)
  · intro x h0 o1 o2 o3
    unfold Off at o1 o2 o3
    rw [hPl] at o1; rw [hDl] at o2; rw [hP88] at o3
    simp only [poolDataLen, N] at o3
    exact F x (by rw [hIS] at h0; exact h0) (by omega) (by omega) (by omega) (by omega)
  · have e4 : { s3 with mem := s.mem } = s := (congrArg (fun t : SvmState => { t with mem := s.mem }) mR).trans tR
    exact (congrArg (fun t : SvmState => { t with stackSp := s.stackSp }) e4 : _)

set_option maxHeartbeats 2000000 in
/-- **R for withdraw**, for every verifier and proof decoding (and every verifier routine meeting A3). -/
theorem withdraw_refines (V : Verifier) (decProof : ByteArray → V.Proof) : WithdrawRefines V decProof withdraw := by
  intro vr hA3 pool recipient progId nfPtr proofPtr s s' u st hL hD h
  obtain ⟨LP, LR, LN, LQ, dPR, dNP, dNR, dQP, dQR, dNQ⟩ := hL
  unfold withdraw at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hlen, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  have h := load64_ok h; have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hW, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, hA⟩ := absent_ok h1; rw [hs] at h
  obtain ⟨ok, s1, hV, h⟩ := bind_ok h
  obtain ⟨hb, vF, vR⟩ := hA3 pool nfPtr _ proofPtr s s1 ok st hD hV
  obtain ⟨_, s1', h1, h⟩ := bind_ok h; obtain ⟨hok, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s2, hM, h⟩ := bind_ok h
  obtain ⟨_, s3, hC, h⟩ := bind_ok h
  simp only [AccountView.writeDataU64, rawStoreU64, SvmStep.ok.injEq] at hC
  obtain ⟨-, rfl⟩ := hC
  have e8 : pool + (ABI.accDataOffset + 8) = pool + ABI.accDataOffset + 8 := (UInt64.add_assoc _ _ _).symm
  rw [UInt64.add_zero] at hW
  simp only [e8] at hW hA hM h
  have hdcN : depositCount s pool = (s.readU64 (pool + ABI.accDataOffset)).toNat := rfl
  have hwcN : withdrawCount s pool = (s.readU64 (pool + ABI.accDataOffset + 8)).toNat := rfl
  generalize s.readU64 (pool + ABI.accDataOffset) = dc at hW hdcN
  generalize s.readU64 (pool + ABI.accDataOffset + 8) = wc at hW hA hM h hwcN
  have hwc : wc.toNat < dc.toNat := by simpa [UInt64.lt_iff_toNat_lt] using hW
  have hd8 : depositCount s pool ≤ N := hD.1
  have hwc8 : wc.toNat < 8 := by simp only [N] at hd8; omega
  simp only [InInput, Disjoint, header, poolDataLen, N, proofLen, inputStart, UInt64.reduceToNat]
    at LP LR LN LQ dPR dNP dNR dQP dQR dNQ
  have hIS : inputStart.toNat = 17179869184 := rfl
  have hP88 : (pool + ABI.accDataOffset).toNat = pool.toNat + 88 := data_nat (by omega)
  have h96 : (pool + ABI.accDataOffset + 8).toNat = pool.toNat + 96 := by
    rw [UInt64.toNat_add, hP88]; simp; omega
  have hdst : (pool + ABI.accDataOffset + (272 + 32 * wc)).toNat = pool.toNat + 360 + 32 * wc.toNat := by
    have e1 : (32 * wc).toNat = 32 * wc.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (272 + 32 * wc).toNat = 272 + 32 * wc.toNat := by rw [UInt64.toNat_add, e1]; simp; omega
    rw [UInt64.toNat_add, hP88, e2]; omega
  have hRl : (recipient + ABI.accLamportsOffset).toNat = recipient.toNat + 72 :=
    add_nat (by simp [ABI.accLamportsOffset]; omega)
  have hPl : (pool + ABI.accLamportsOffset).toNat = pool.toNat + 72 :=
    add_nat (by simp [ABI.accLamportsOffset]; omega)
  obtain ⟨m1, mF, mR⟩ := memcpy_ok hM (by rw [hdst]; simp; omega) (by simp; omega) (by rw [hdst]; simp; omega)
  -- the solvency check after paying out (PR9) reads only: the state after it is the state after the payout
  obtain ⟨_, s4, hML, h⟩ := bind_ok h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨-, hs⟩ := require_ok h; rw [← hs] at hML
  obtain ⟨l1, l2, l3, -, lF, lR⟩ :=
    moveLamports_ok (apart_of_nat (by rw [hPl]; omega) (by rw [hRl]; omega) (by rw [hPl, hRl]; omega)) hML
  have F : ∀ x : UInt64, 17179869184 ≤ x.toNat →
      (x.toNat < pool.toNat + 72 ∨ pool.toNat + 80 ≤ x.toNat) →
      (x.toNat < recipient.toNat + 72 ∨ recipient.toNat + 80 ≤ x.toNat) →
      (x.toNat < pool.toNat + 360 + 32 * wc.toNat ∨ pool.toNat + 392 + 32 * wc.toNat ≤ x.toNat) →
      (x.toNat < pool.toNat + 96 ∨ pool.toNat + 104 ≤ x.toNat) → s'.mem x = s.mem x := by
    intro x h0 h1 h2 h3 h4
    rw [lF x (outside_of_nat (by rw [hPl]; omega) (by rw [hPl]; omega))
        (outside_of_nat (by rw [hRl]; omega) (by rw [hRl]; omega)),
      mem_writeU64_off _ _ _ _ (by rw [h96]; omega) (by rw [h96]; omega), mF x (by rw [hdst]; simp; omega)]
    exact vF x (by rw [hIS]; exact h0)
  have hb3P : bal (s2.writeU64 (pool + ABI.accDataOffset + 8) (wc + 1)) pool = bal s pool :=
    readU64_congr2 fun k hk => by
      have e := toNat_add_nat (a := pool + ABI.accLamportsOffset) (j := k) (by rw [hPl]; omega)
      rw [hPl] at e
      rw [mem_writeU64_off _ _ _ _ (by rw [h96]; omega) (by rw [h96]; omega),
        mF _ (by rw [hdst, e]; simp; omega)]
      exact vF _ (by rw [hIS]; omega)
  have hb3R : bal (s2.writeU64 (pool + ABI.accDataOffset + 8) (wc + 1)) recipient = bal s recipient :=
    readU64_congr2 fun k hk => by
      have e := toNat_add_nat (a := recipient + ABI.accLamportsOffset) (j := k) (by rw [hRl]; omega)
      rw [hRl] at e
      rw [mem_writeU64_off _ _ _ _ (by rw [h96]; omega) (by rw [h96]; omega),
        mF _ (by rw [hdst, e]; simp; omega)]
      exact vF _ (by rw [hIS]; omega)
  have eslot : nullifierSlot pool wc.toNat = pool + ABI.accDataOffset + (272 + 32 * wc) := by
    unfold nullifierSlot; congr 1; apply UInt64.toNat_inj.mp
    simp [N, UInt64.toNat_add, UInt64.toNat_mul] <;> omega
  have hA' : ∀ k < 8, k < wc.toNat → key s (nullifierSlot pool k) ≠ key s nfPtr := fun k h1 h2 => by
    have e := slot_addr pool 272 k
    simp only [show ((272 : Nat).toUInt64 : UInt64) = 272 from rfl] at e
    have e2 : nullifierSlot pool k = pool + ABI.accDataOffset + (272 + 32 * k).toUInt64 := by
      unfold nullifierSlot; rw [show 16 + 32 * N + 32 * k = 272 + 32 * k by simp only [N] <;> omega]
    rw [e2, ← e]; exact hA k h1 h2
  have hlenC : st.commitments.length = dc.toNat := by rw [hD.2.2.1]; simp [hdcN]
  have hlenN : st.nullifiers.length = wc.toNat := by rw [hD.2.2.2.1]; simp [hwcN]
  have hnot : word s.mem nfPtr ∉ st.nullifiers := by
    intro hm; rw [hD.2.2.2.1] at hm
    obtain ⟨k, hk, hwk⟩ := List.mem_map.mp hm
    rw [List.mem_range, hwcN] at hk
    exact hA' k (by omega) hk (key_eq_of_word_eq hwk)
  have hver : V.verify ⟨st.commitments, word s.mem nfPtr, word s.mem (recipient + ABI.accKeyOffset)⟩
      (decProof (bytesAt s.mem proofPtr proofLen)) = true := hb ▸ hok
  dsimp only
  refine ⟨⟨hown, by rw [beq_iff_eq.mp hlen]; rfl⟩, ⟨⟨st.commitments, st.nullifiers ++ [word s.mem nfPtr]⟩, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [step]
    split
    · rfl
    · rename_i hn; exact absurd ⟨hnot, by rw [hlenN, hlenC]; exact hwc, hver⟩ hn
  · refine decodes_withdraw hD (by omega) (by rw [hwcN]; exact hwc8) ?_ ?_ ?_ ?_
    · have r : s'.readU64 (pool + ABI.accDataOffset + 8) = wc + 1 := by
        rw [← readU64_writeU64_same s2 (pool + ABI.accDataOffset + 8) (wc + 1)]
        exact readU64_congr2 fun k hk => by
          have e := toNat_add_nat (a := pool + ABI.accDataOffset + 8) (j := k) (by rw [h96]; omega)
          rw [h96] at e
          exact lF _ (outside_of_nat (by rw [hPl]; omega) (by rw [hPl]; omega))
            (outside_of_nat (by rw [hRl]; omega) (by rw [hRl]; omega))
      show (s'.readU64 (pool + ABI.accDataOffset + 8)).toNat = withdrawCount s pool + 1
      rw [r, hwcN, UInt64.toNat_add]; simp; omega
    · have r : s'.readU64 (pool + ABI.accDataOffset) = s.readU64 (pool + ABI.accDataOffset) :=
        readU64_congr2 fun k hk => by
          have e := toNat_add_nat (a := pool + ABI.accDataOffset) (j := k) (by rw [hP88]; omega)
          rw [hP88] at e
          exact F _ (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold depositCount; rw [r]
    · intro j hj
      rw [hwcN, eslot]
      have ey : (pool + ABI.accDataOffset + (272 + 32 * wc) + j.toUInt64).toNat =
          pool.toNat + 360 + 32 * wc.toNat + j := by
        rw [toNat_add_nat (by rw [hdst]; omega), hdst]
      have ec : (nfPtr + j.toUInt64).toNat = nfPtr.toNat + j := toNat_add_nat (by omega)
      rw [lF _ (outside_of_nat (by rw [hPl]; omega) (by rw [hPl, ey]; omega))
          (outside_of_nat (by rw [hRl]; omega) (by rw [hRl, ey]; omega)),
        mem_writeU64_off _ _ _ _ (by rw [h96]; omega) (by rw [h96, ey]; omega), m1 j (by simpa using hj)]
      exact vF _ (by rw [hIS, ec]; omega)
    · intro x a b c
      rw [hwcN] at c
      exact F x (by omega) (by omega) (by omega) c (by omega)
  · rw [← hb3P]; simpa [denom] using l2
  · rw [l1, hb3P]; rfl
  · rw [l3, hb3R]; rfl
  · intro x h0 o1 o2 o3
    unfold Off at o1 o2 o3
    rw [hPl] at o1; rw [hRl] at o2; rw [hP88] at o3
    simp only [poolDataLen, N] at o3
    exact F x (by rw [hIS] at h0; exact h0) (by omega) (by omega) (by omega) (by omega)
  · have e1 : { s2 with mem := s.mem, stackSp := s.stackSp } = s :=
      (congrArg (fun t : SvmState => { t with mem := s.mem, stackSp := s.stackSp }) mR).trans vR
    exact (congrArg (fun t : SvmState => { t with mem := s.mem, stackSp := s.stackSp }) lR).trans e1

/-- **R**: the pool program refines the model, for every verifier and proof decoding. -/
theorem program_refines (V : Verifier) (decProof : ByteArray → V.Proof) :
    Refines blsR V decProof deposit withdraw :=
  ⟨deposit_refines V, withdraw_refines V decProof⟩

end PoolProgram
