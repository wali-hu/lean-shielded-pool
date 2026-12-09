import Pool.Program
import Pool.Bytes

/-!
# Lemmas about the pool program's pieces

* `beLimb_ok`, `limbsBelowR_lt`: the canonical check reads four big-endian limbs and compares them with r.
* `absent_ok`, `key_eq_of_word_eq`: the duplicate scans compare keys; equal words are equal keys.
* `transferIn_ok`: the System program call, under T6, moves exactly `denom` between the two balances.
* `outside_of_nat`, `apart_of_nat`: Kit's address side conditions from facts about `toNat`.
-/

namespace PoolProgram
open LeanSVM LeanSVM.CPI Kit Pool

theorem beNat_eight (m : Mem) (p : Ptr) : beNat m p 8 =
    ((((((((m p).toNat * 256 + (m (p + 1)).toNat) * 256 + (m (p + 2)).toNat) * 256 + (m (p + 3)).toNat) * 256 +
      (m (p + 4)).toNat) * 256 + (m (p + 5)).toNat) * 256 + (m (p + 6)).toNat) * 256 + (m (p + 7)).toNat) := by
  rw [beNat_succ m p 7, beNat_succ m p 6, beNat_succ m p 5, beNat_succ m p 4, beNat_succ m p 3,
    beNat_succ m p 2, beNat_succ m p 1, beNat_succ m p 0, beNat_zero]
  simp only [show ((0 : Nat).toUInt64 : UInt64) = 0 from rfl, show ((1 : Nat).toUInt64 : UInt64) = 1 from rfl,
    show ((2 : Nat).toUInt64 : UInt64) = 2 from rfl, show ((3 : Nat).toUInt64 : UInt64) = 3 from rfl,
    show ((4 : Nat).toUInt64 : UInt64) = 4 from rfl, show ((5 : Nat).toUInt64 : UInt64) = 5 from rfl,
    show ((6 : Nat).toUInt64 : UInt64) = 6 from rfl, show ((7 : Nat).toUInt64 : UInt64) = 7 from rfl,
    UInt64.add_zero, Nat.zero_mul, Nat.zero_add]

theorem beLimb_ok {p : Ptr} {off v : UInt64} {s s' : SvmState} (h : beLimb p off s = .ok v s') :
    s' = s ∧ v.toNat = beNat s.mem (p + off) 8 := by
  simp only [beLimb, loadU8, bind_apply, rawLoadU8_apply, pure_apply, SvmStep.ok.injEq, SvmState.readU8] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  rw [beNat_eight]
  simp only [UInt64.add_assoc, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]
  have := (s.mem (p + off)).toNat_lt; have := (s.mem (p + (off + 1))).toNat_lt
  have := (s.mem (p + (off + 2))).toNat_lt; have := (s.mem (p + (off + 3))).toNat_lt
  have := (s.mem (p + (off + 4))).toNat_lt; have := (s.mem (p + (off + 5))).toNat_lt
  have := (s.mem (p + (off + 6))).toNat_lt; have := (s.mem (p + (off + 7))).toNat_lt
  omega

theorem limbsBelowR_lt {w0 w1 w2 w3 : UInt64} (h : limbsBelowR w0 w1 w2 w3 = true) :
    w0.toNat * 2 ^ 192 + w1.toNat * 2 ^ 128 + w2.toNat * 2 ^ 64 + w3.toNat < blsR := by
  unfold limbsBelowR at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    ← UInt64.toNat_inj, UInt64.reduceToNat] at h
  have := w1.toNat_lt_size; have := w2.toNat_lt_size; have := w3.toNat_lt_size
  simp only [UInt64.size] at *
  unfold blsR
  omega

theorem absentAt_ok {pool p : Ptr} {off n k err : UInt64} {s s' : SvmState} {u : Unit}
    (h : absentAt pool p off n k err s = .ok u s') :
    s' = s ∧ (k < n → key s (pool + ABI.accDataOffset + (off + 32 * k)) ≠ key s p) := by
  unfold absentAt at h
  split at h
  · rename_i hk
    simp only [bind_apply, pubkeyEq_eq, require_apply] at h
    split at h
    · rename_i he; cases h
      refine ⟨rfl, fun _ e => ?_⟩
      simp [e] at he
    · cases h
  · rename_i hk
    simp only [pure_apply, SvmStep.ok.injEq] at h
    exact ⟨h.2.symm, fun h' => absurd h' hk⟩

/-- The 8-slot scan: the 32 bytes at `p` differ (as a key) from each slot below `n`. -/
theorem absent_ok {pool p : Ptr} {off n err : UInt64} {s s' : SvmState} {u : Unit}
    (h : absent pool p off n err s = .ok u s') :
    s' = s ∧ ∀ k : Nat, k < 8 → k < n.toNat →
      key s (pool + ABI.accDataOffset + (off + 32 * k.toUInt64)) ≠ key s p := by
  unfold absent at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a0⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a1⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a2⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a3⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a4⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a5⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hs, a6⟩ := absentAt_ok h1; rw [hs] at h
  obtain ⟨hs, a7⟩ := absentAt_ok h; subst hs
  refine ⟨rfl, fun k hk hn => ?_⟩
  have lt : ∀ c : UInt64, c.toNat = k → c < n := fun c hc => by rw [UInt64.lt_iff_toNat_lt, hc]; exact hn
  match k, hk with
  | 0, _ => exact a0 (lt 0 rfl)
  | 1, _ => exact a1 (lt 1 rfl)
  | 2, _ => exact a2 (lt 2 rfl)
  | 3, _ => exact a3 (lt 3 rfl)
  | 4, _ => exact a4 (lt 4 rfl)
  | 5, _ => exact a5 (lt 5 rfl)
  | 6, _ => exact a6 (lt 6 rfl)
  | 7, _ => exact a7 (lt 7 rfl)

/-- Equal words are equal keys (both are the same 32 bytes). -/
theorem key_eq_of_word_eq {s : SvmState} {a b : Ptr} (h : word s.mem a = word s.mem b) : key s a = key s b := by
  have hb := beNat_inj (m := s.mem) (m' := s.mem) (p := b) (q := a) h
  have r : ∀ c : Nat, c + 8 ≤ 32 → s.readU64 (a + c.toUInt64) = s.readU64 (b + c.toUInt64) := fun c hc =>
    readU64_congr2 fun k hk => by rw [UInt64.add_assoc, UInt64.add_assoc, ← toUInt64_add]; exact hb _ (by omega)
  unfold key
  have r0 := r 0 (by decide); have r1 := r 8 (by decide); have r2 := r 16 (by decide); have r3 := r 24 (by decide)
  simp only [show ((0 : Nat).toUInt64 : UInt64) = 0 from rfl, UInt64.add_zero] at r0
  exact Prod.ext r0 (Prod.ext r1 (Prod.ext r2 r3))

/-- The slot addresses as the program computes them. -/
theorem slot_addr (pool : AccountView) (off : Nat) (k : Nat) :
    pool + ABI.accDataOffset + ((off.toUInt64 : UInt64) + 32 * k.toUInt64) =
      pool + ABI.accDataOffset + (off + 32 * k).toUInt64 := by
  congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_mul]

set_option linter.unusedSimpArgs false in
/-- lean-svm's raw `memWriteU64` (the form T6 states the System program's effect in) writes the same bytes as
`SvmState.writeU64`. -/
theorem memWriteU64_eq (m : Mem) (a v : UInt64) :
    memWriteU64 m a v = (({ mem := m } : SvmState).writeU64 a v).mem := by
  have hv := v.toNat_lt
  have t (x y : UInt8) (h : x.toNat = y.toNat) : x = y := UInt8.toNat_inj.mp h
  have b0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8] <;> omega)
  have b1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  have b2 : (v.toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  have b3 : ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  have b4 : (v >>> 32).toUInt32.toUInt16.toUInt8 = (v >>> 32).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  have b5 : ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 40).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  have b6 : ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 48).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  have b7 : (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 56).toUInt8 := t _ _ (by
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, UInt32.toNat_shiftRight, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> omega)
  unfold memWriteU64 memWriteU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [UInt64.add_assoc, UInt64.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]


/-! ## The System transfer through the heap buffer -/

theorem add_sub_cancel_left' (a k : UInt64) : a + k - a = k := by
  apply UInt64.toNat_inj.mp; have := k.toNat_lt; have := a.toNat_lt
  simp [UInt64.toNat_sub, UInt64.toNat_add]; omega

theorem out_sub {x a : UInt64} (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (o : Outside x a) : ¬ x - a < 8 := by
  intro h'
  have := UInt64.lt_iff_toNat_lt.mp h'
  have hx := x.toNat_lt
  have ha' := UInt64.le_iff_toNat_le.mp ha
  rcases o with o | o
  · have o' := UInt64.lt_iff_toNat_lt.mp o
    simp [UInt64.toNat_sub] at this ha'; omega
  · have o' := UInt64.le_iff_toNat_le.mp o
    rw [UInt64.toNat_add] at o'
    simp [UInt64.toNat_sub] at this ha' o'; omega

/-- Outside its 8 bytes (counted modulo 2^64), `memWriteU64` changes nothing. -/
theorem memWriteU64_out (m : Mem) (a v x : UInt64) (h : ¬ x - a < 8) : memWriteU64 m a v x = m x := by
  rw [memWriteU64_eq]
  exact mem_writeU64_outside' _ _ _ _ fun k hk e => h (by
    rw [e, add_sub_cancel_left']; exact UInt64.lt_iff_toNat_lt.mpr (by simpa using hk))

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem transferIn_ok {sys depositor pool : AccountView} {s s' : SvmState} {u : Unit}
    (hsys : InInput sys header) (hdep : InInput depositor header) (hpool : InInput pool header)
    (hT : SystemTransferSpec s.cpiHandler) (hkey : key s (sys + 8) = (0, 0, 0, 0))
    (hap : Apart (depositor + ABI.accLamportsOffset) (pool + ABI.accLamportsOffset))
    (h : transferIn sys depositor pool s = .ok u s') :
    denom ≤ (bal s depositor).toNat ∧
    (bal s' depositor).toNat = (bal s depositor).toNat - denom ∧
    (bal s' pool).toNat = (bal s pool).toNat + denom ∧
    (∀ x : UInt64, inputStart.toNat ≤ x.toNat → Outside x (depositor + ABI.accLamportsOffset) →
      Outside x (pool + ABI.accLamportsOffset) → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem } = s := by
  unfold transferIn writeMeta writeAccountInfo writeInstruction storeU64 storeU8 storeU32
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  have hbN : cpiBuf.toNat = 0x300000000 := rfl
  generalize cpiBuf = b at h hbN
  have ex (a : UInt64) (ha : InInput a header) (c : UInt64) (hc : c.toNat ≤ 80) :
      b.toNat + 200 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; simp only [inputStart, header, UInt64.reduceToNat] at h1 h2 ⊢
    rw [UInt64.toNat_add]; omega
  obtain ⟨dp80, dp80'⟩ := ex _ hdep 80 (by decide)
  obtain ⟨pp80, pp80'⟩ := ex _ hpool 80 (by decide)
  have xo (a : UInt64) (ha : InInput a header) (c : UInt64) (hc : c.toNat ≤ 80) :
      (a + c).toNat < b.toNat ∨ b.toNat + 200 ≤ (a + c).toNat := Or.inr (ex a ha c hc).1
  have xd1 := xo _ hdep 1 (by decide); have xd2 := xo _ hdep 2 (by decide); have xd3 := xo _ hdep 3 (by decide)
  have xp1 := xo _ hpool 1 (by decide); have xp2 := xo _ hpool 2 (by decide); have xp3 := xo _ hpool 3 (by decide)
  have hbR : b.toNat + 4096 < 2 ^ 64 := by omega
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hv, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, rd_w32_above, m_w64_out, m_w8_out, m_w32_out]
         at hv
       subst hv)
  obtain ⟨rc, s1, heq, h⟩ := bind_ok h
  have hrc : rc = 0 := by
    by_cases h0 : rc = 0
    · exact h0
    · simp [require_apply, h0] at h
  subst hrc
  simp [require_apply] at h
  subst h
  obtain ⟨t, ht, heq⟩ : ∃ t : SvmState, t = _ ∧ sysInvokeSignedC b (b + 72) 2 0 0 t = .ok 0 s1 := ⟨_, rfl, heq⟩
  have tH : t.cpiHandler = s.cpiHandler := by rw [ht]; simp only [cpiHandler_writeU64, cpiHandler_writeU8,
    cpiHandler_writeU32]
  have tS : t.stackSp = s.stackSp := by rw [ht]; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have tR : { t with mem := s.mem } = s := by rw [ht]; rfl
  have frT : ∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 200 ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx; rw [ht]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have r0 : t.readU64 (b + 0) = sys + 8 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [UInt64.add_zero] at r0
  have r24 : t.readU64 (b + 24) = b + 184 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r32 : t.readU64 (b + 32) = 12 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r80 : t.readU64 (b + 80) = depositor + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r136 : t.readU64 (b + 136) = pool + 72 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r188 : t.readU64 (b + 188) = 100000000 := by
    rw [ht]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have m184 : t.mem (b + 184) = 2 ∧ t.mem (b + 185) = 0 ∧ t.mem (b + 186) = 0 ∧ t.mem (b + 187) = 0 := by
    rw [ht]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3];
       decide)
  have fw : ∀ a : UInt64, b.toNat + 200 ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → t.readU64 a = s.readU64 a :=
    fun a h1 h2 => readU64_congr fun k hk => frT _ (Or.inr (by
      have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this; omega))
  have rd : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  obtain ⟨hs0, hs1⟩ := sysInvoke_ran heq
  have hinfos : (decodeCpiInvocation t.mem b (b + 72) 2 0 0).infos = decodeCpiInfos t.mem (b + 72) 2 := rfl
  simp only [decodeCpiInfos, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd] at hinfos
  have hT' : SystemTransferSpec t.cpiHandler := tH ▸ hT
  have sysF : ∀ c : UInt64, c.toNat ≤ 80 → b.toNat + 200 ≤ (sys + c).toNat ∧ (sys + c).toNat + 8 < 2 ^ 64 :=
    fun c hc => ex _ hsys c hc
  have hk : key { mem := t.mem } (decodeCpiInvocation t.mem b (b + 72) 2 0 0).progKeyPtr = (0, 0, 0, 0) := by
    show key t (memReadU64 t.mem b) = _
    rw [rd, r0, ← hkey]; unfold key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [fw _ (sysF 8 (by decide)).1 (sysF 8 (by decide)).2, fw _ (sysF 16 (by decide)).1 (sysF 16 (by decide)).2,
      fw _ (sysF 24 (by decide)).1 (sysF 24 (by decide)).2, fw _ (sysF 32 (by decide)).1 (sysF 32 (by decide)).2]
  have hlen : 12 ≤ (decodeCpiInvocation t.mem b (b + 72) 2 0 0).dataLen := by
    show 12 ≤ memReadU64 t.mem (b + 32); rw [rd, r32]; decide
  have hdp : (decodeCpiInvocation t.mem b (b + 72) 2 0 0).dataPtr = b + 184 := by
    show memReadU64 t.mem (b + 24) = _; rw [rd, r24]
  have hop : memReadU32 t.mem (decodeCpiInvocation t.mem b (b + 72) 2 0 0).dataPtr = 2 := by
    rw [hdp]; unfold memReadU32; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [m184.1, m184.2.1, m184.2.2.1, m184.2.2.2]; decide
  obtain ⟨w1, w2, hle, hov, hP⟩ := hT' t.mem _ _ _ [] hk hlen hop hinfos (by simpa using hs0)
  simp only [hdp, rd, UInt64.add_assoc, UInt64.reduceAdd, r80, r136, r188] at w1 w2 hle hov hP
  have tD : t.readU64 (depositor + 72) = s.readU64 (depositor + 72) :=
    fw _ (ex _ hdep 72 (by decide)).1 (ex _ hdep 72 (by decide)).2
  have tQ : t.readU64 (pool + 72) = s.readU64 (pool + 72) :=
    fw _ (ex _ hpool 72 (by decide)).1 (ex _ hpool 72 (by decide)).2
  simp only [ABI.accLamportsOffset] at hap
  obtain ⟨hDQ, hDb, hQb⟩ := hap
  have hm : ∀ a, s1.mem a = memWriteU64 (memWriteU64 t.mem (depositor + 72) (t.readU64 (depositor + 72) - 100000000))
      (pool + 72) (memReadU64 (memWriteU64 t.mem (depositor + 72) (t.readU64 (depositor + 72) - 100000000))
        (pool + 72) + 100000000) a := by
    intro a; rw [hs1]; dsimp only; simp only [hP]
    split
    · rfl
    · rename_i hw
      by_cases hd : a - (depositor + 72) < 8
      · exfalso; apply hw; rw [hinfos]; simp [cpiAddrWritable, cpiAccountWritable, w1, rd, r80, hd]
      by_cases hq : a - (pool + 72) < 8
      · exfalso; apply hw; rw [hinfos]; simp [cpiAddrWritable, cpiAccountWritable, w2, rd, r136, hq]
      rw [memWriteU64_out _ _ _ _ hq, memWriteU64_out _ _ _ _ hd]
  have hmf := funext hm
  rw [memWriteU64_eq, memWriteU64_eq] at hmf
  have rS : ∀ x, s1.readU64 x = SvmState.readU64 { mem := (SvmState.writeU64 { mem := (SvmState.writeU64 { mem := t.mem }
      (depositor + 72) (t.readU64 (depositor + 72) - 100000000)).mem } (pool + 72)
      (memReadU64 (SvmState.writeU64 { mem := t.mem } (depositor + 72) (t.readU64 (depositor + 72) - 100000000)).mem
        (pool + 72) + 100000000)).mem } x := fun x => readU64_congr2 fun k _ => by rw [hmf]
  have hQ1 : memReadU64 (SvmState.writeU64 { mem := t.mem } (depositor + 72)
      (t.readU64 (depositor + 72) - 100000000)).mem (pool + 72) = s.readU64 (pool + 72) := by
    rw [← tQ]; exact readU64_writeU64_disjoint _ _ _ _ hDQ hDb hQb
  rw [memWriteU64_eq] at hov
  have eD : s1.readU64 (depositor + 72) = s.readU64 (depositor + 72) - 100000000 := by
    rw [rS, ← tD]
    exact (readU64_writeU64_disjoint _ _ _ _ hDQ.symm hQb hDb).trans (readU64_writeU64_same _ _ _)
  have eQ : s1.readU64 (pool + 72) = s.readU64 (pool + 72) + 100000000 := by
    rw [rS, ← hQ1]; exact readU64_writeU64_same _ _ _
  have hle' : 100000000 ≤ (s.readU64 (depositor + 72)).toNat := by rw [← tD]; simpa using hle
  have hov' : (s.readU64 (pool + 72)).toNat + 100000000 < 2 ^ 64 := by rw [← hQ1]; simpa using hov
  simp only [bal, ABI.accLamportsOffset, denom]
  refine ⟨hle', ?_, ?_, ?_, ?_⟩
  · rw [eD, sub_toNat (by simpa using hle')]; rfl
  · rw [eQ, add_toNat (by simpa using hov')]; rfl
  · intro x hx o1 o2
    rw [hm, memWriteU64_out _ _ _ _ (out_sub hQb o2), memWriteU64_out _ _ _ _ (out_sub hDb o1)]
    have : inputStart.toNat = 17179869184 := rfl
    exact frT x (Or.inr (by omega))
  · rw [hs1]; exact tR
/-! ## Addresses as numbers -/

theorem outside_of_nat {x a : UInt64} (ha : a.toNat + 8 < 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : Outside x a := by
  unfold Outside
  rcases h with h | h
  · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
  · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega))

theorem apart_of_nat {a b : UInt64} (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : Apart a b := by
  unfold Apart
  refine ⟨?_, UInt64.le_iff_toNat_le.mpr (by simp; omega), UInt64.le_iff_toNat_le.mpr (by simp; omega)⟩
  rcases h with h | h
  · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega))
  · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega))

theorem add_nat {a : UInt64} {c : UInt64} (h : a.toNat + c.toNat < 2 ^ 64) : (a + c).toNat = a.toNat + c.toNat := by
  rw [UInt64.toNat_add]; omega

/-- A u64 write changes no byte outside its 8 (stated on `toNat`, without wrap-around). The same as lean-svm's
`CPI.mem_writeU64_outside_nat`, proven from Kit's `mem_writeU64_outside'` so as not to rest on `bv_decide`'s
native axioms. -/
theorem mem_writeU64_off (s : SvmState) (a x v : UInt64) (ha : a.toNat + 8 < 2 ^ 64)
    (hd : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside' s a x v fun k hk e => by
    have : (a + k).toNat = a.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
    rw [e, this] at hd; omega

end PoolProgram
