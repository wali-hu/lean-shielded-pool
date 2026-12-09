import Pool.Refinement

/-!
# Bytes, words and the pool account's layout: lemmas for the program's proofs

* `beNat mem p n`: the `n` bytes at `p` as a big-endian number (`word` is `beNat · · 32`); it is determined by
  the bytes and determines them (`beNat_congr`, `beNat_inj`), and splits into 8-byte limbs (`word_limbs`).
* `memcpy_ok`: what lean-svm's `sol_memcpy_` does to memory when source and destination do not overlap.
* `decodes_deposit`, `decodes_withdraw`: what appending one commitment or nullifier does to the decoding.
* `decodes_transport`, `decodes_fresh`: `Decodes` reads only the pool's 528 data bytes; zero bytes are `init`.
-/

namespace PoolProgram

open LeanSVM Kit Pool

/-! ## Big-endian numbers -/

/-- The `n` bytes at `p`, read as a big-endian number. -/
def beNat (mem : Mem) (p : Ptr) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc * 256 + (mem (p + k.toUInt64)).toNat) 0

theorem word_eq (mem : Mem) (p : Ptr) : word mem p = beNat mem p 32 := rfl

theorem beNat_zero (mem : Mem) (p : Ptr) : beNat mem p 0 = 0 := rfl

theorem beNat_succ (mem : Mem) (p : Ptr) (n : Nat) :
    beNat mem p (n + 1) = beNat mem p n * 256 + (mem (p + n.toUInt64)).toNat := by
  simp only [beNat, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem beNat_lt (mem : Mem) (p : Ptr) (n : Nat) : beNat mem p n < 256 ^ n := by
  induction n with
  | zero => simp [beNat_zero]
  | succ n ih =>
    rw [beNat_succ, Nat.pow_succ]
    have := (mem (p + n.toUInt64)).toNat_lt
    omega

theorem beNat_congr {m m' : Mem} {p q : Ptr} {n : Nat} (h : ∀ j < n, m' (q + j.toUInt64) = m (p + j.toUInt64)) :
    beNat m' q n = beNat m p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [beNat_succ, beNat_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem beNat_inj {m m' : Mem} {p q : Ptr} {n : Nat} (h : beNat m' q n = beNat m p n) :
    ∀ j < n, m' (q + j.toUInt64) = m (p + j.toUInt64) := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [beNat_succ, beNat_succ] at h
    have h1 := (m' (q + n.toUInt64)).toNat_lt
    have h2 := (m (p + n.toUInt64)).toNat_lt
    have hb : m' (q + n.toUInt64) = m (p + n.toUInt64) := UInt8.toNat_inj.mp (by omega)
    have hp : beNat m' q n = beNat m p n := by omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih hp j hj
    · exact hb

theorem toUInt64_add (n k : Nat) : (n + k).toUInt64 = n.toUInt64 + k.toUInt64 := by
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]

theorem beNat_add (mem : Mem) (p : Ptr) (n k : Nat) :
    beNat mem p (n + k) = beNat mem p n * 256 ^ k + beNat mem (p + n.toUInt64) k := by
  induction k with
  | zero => simp [beNat_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, beNat_succ, ih, beNat_succ, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
      Nat.add_assoc, UInt64.add_assoc, toUInt64_add]

theorem beNat_eq_zero {mem : Mem} {p : Ptr} {n : Nat} (h : beNat mem p n = 0) :
    ∀ j < n, mem (p + j.toUInt64) = 0 := by
  have h0 : beNat mem p n = beNat (fun _ => 0) p n := by
    rw [h]; induction n with
    | zero => rfl
    | succ n ih => rw [beNat_succ, ← ih (by rw [beNat_succ] at h; omega)]; rfl
  exact beNat_inj h0

/-- A word is its four 8-byte limbs. -/
theorem word_limbs (mem : Mem) (p : Ptr) :
    word mem p = beNat mem p 8 * 2 ^ 192 + beNat mem (p + 8) 8 * 2 ^ 128 + beNat mem (p + 16) 8 * 2 ^ 64 +
      beNat mem (p + 24) 8 := by
  rw [word_eq, show (32 : Nat) = 8 + 24 from rfl, beNat_add, show (24 : Nat) = 8 + 16 from rfl, beNat_add,
    show (16 : Nat) = 8 + 8 from rfl, beNat_add]
  simp only [UInt64.add_assoc, UInt64.reduceAdd, Nat.reduceAdd, Nat.reducePow,
    show ((8 : Nat).toUInt64 : UInt64) = 8 from rfl]
  simp only [Nat.add_assoc]

/-! ## Addresses without wrap-around -/

theorem toNat_add_nat {a : UInt64} {j : Nat} (h : a.toNat + j < 2 ^ 64) : (a + j.toUInt64).toNat = a.toNat + j := by
  rw [UInt64.toNat_add]; simp; omega

/-! ## `sol_memcpy_` -/

/-- lean-svm's memcpy loop, from offset `L - i` on: it copies those bytes and changes nothing else, when the two
ranges do not overlap or wrap. -/
theorem memcpy_loop {dst src len : UInt64} {L : Nat} (hL : len.toNat = L)
    (hd : dst.toNat + L < 2 ^ 64) (hs : src.toNat + L < 2 ^ 64)
    (hdis : dst.toNat + L ≤ src.toNat ∨ src.toNat + L ≤ dst.toNat) :
    ∀ i ≤ L, ∀ st : SvmState,
      (∀ x : UInt64, x.toNat < dst.toNat + (L - i) ∨ dst.toNat + L ≤ x.toNat →
        (sysMemcpy.loop dst src len i st).mem x = st.mem x) ∧
      (∀ j, L - i ≤ j → j < L → (sysMemcpy.loop dst src len i st).mem (dst + j.toUInt64) = st.mem (src + j.toUInt64)) ∧
      { sysMemcpy.loop dst src len i st with mem := st.mem } = st := by
  intro i
  induction i with
  | zero => intro _ st; exact ⟨fun _ _ => rfl, fun j h1 h2 => by omega, rfl⟩
  | succ n ih =>
    intro hn st
    simp only [sysMemcpy.loop, hL]
    obtain ⟨ia, ib, ic⟩ := ih (by omega) (st.writeU8 (dst + (L - (n + 1)).toUInt64) (st.readU8 (src + (L - (n + 1)).toUInt64)))
    have hoff : (dst + (L - (n + 1)).toUInt64).toNat = dst.toNat + (L - (n + 1)) := toNat_add_nat (by omega)
    refine ⟨fun x hx => ?_, fun j h1 h2 => ?_, ?_⟩
    · rw [ia x (by omega)]
      have : x ≠ dst + (L - (n + 1)).toUInt64 := by
        intro e; rw [← e] at hoff; omega
      simp [SvmState.writeU8, this]
    · by_cases hj : j = L - (n + 1)
      · subst hj
        rw [ia _ (by omega)]
        simp [SvmState.writeU8, SvmState.readU8]
      · rw [ib j (by omega) h2]
        have hsj : (src + j.toUInt64).toNat = src.toNat + j := toNat_add_nat (by omega)
        have : src + j.toUInt64 ≠ dst + (L - (n + 1)).toUInt64 := by
          intro e; rw [e] at hsj; omega
        simp [SvmState.writeU8, this]
    · have := congrArg (fun t : SvmState => { t with mem := st.mem }) ic
      exact this

/-- `memcpy dst src len`, the ranges not overlapping or wrapping: the `len` bytes at `dst` are those at `src`, no
other byte changed, and nothing in the state but memory. -/
theorem memcpy_ok {dst src len : UInt64} {s s' : SvmState} {u : Unit} (h : memcpy dst src len s = .ok u s')
    (hd : dst.toNat + len.toNat < 2 ^ 64) (hs : src.toNat + len.toNat < 2 ^ 64)
    (hdis : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    (∀ j < len.toNat, s'.mem (dst + j.toUInt64) = s.mem (src + j.toUInt64)) ∧
    (∀ x : UInt64, x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem } = s := by
  simp only [memcpy, sysMemcpy, SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨ha, hb, hc⟩ := memcpy_loop rfl hd hs hdis len.toNat (Nat.le_refl _) s
  exact ⟨fun j hj => hb j (by omega) hj, fun x hx => ha x (by omega), hc⟩

/-! ## Reading u64s across two places -/

/-- A u64 is determined by its 8 bytes, wherever they are. -/
theorem readU64_congr2 {s t : SvmState} {p q : Ptr} (h : ∀ k < 8, t.mem (q + k.toUInt64) = s.mem (p + k.toUInt64)) :
    t.readU64 q = s.readU64 p := by
  have e : ∀ k : Nat, k < 8 → ∀ (a b : UInt64), a = k.toUInt64 → b = k.toUInt64 → t.mem (q + a) = s.mem (p + b) := by
    intro k hk a b ha hb; subst ha hb; exact h k hk
  have h0 := h 0 (by decide); simp only [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at h0
  simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc, UInt64.reduceAdd, h0,
    e 1 (by decide) 1 1 rfl rfl, e 2 (by decide) 2 2 rfl rfl, e 3 (by decide) 3 3 rfl rfl,
    e 4 (by decide) 4 4 rfl rfl, e 5 (by decide) 5 5 rfl rfl, e 6 (by decide) 6 6 rfl rfl,
    e 7 (by decide) 7 7 rfl rfl]

/-! ## The pool account's decoding -/

theorem data_nat {pool : AccountView} (hP : pool.toNat + 616 < 2 ^ 64) :
    (pool + ABI.accDataOffset).toNat = pool.toNat + 88 := by
  simp only [ABI.accDataOffset]; rw [UInt64.toNat_add]; simp; omega

theorem cslot_nat {pool : AccountView} (hP : pool.toNat + 616 < 2 ^ 64) {k j : Nat} (hk : k < N) (hj : j < 32) :
    (commitSlot pool k + j.toUInt64).toNat = pool.toNat + 104 + 32 * k + j := by
  have h88 := data_nat hP
  simp only [N] at hk
  have e1 : (pool + ABI.accDataOffset + (16 + 32 * k).toUInt64).toNat = pool.toNat + 88 + (16 + 32 * k) := by
    rw [toNat_add_nat (by rw [h88]; omega), h88]
  unfold commitSlot
  rw [toNat_add_nat (by rw [e1]; omega), e1]; omega

theorem nslot_nat {pool : AccountView} (hP : pool.toNat + 616 < 2 ^ 64) {k j : Nat} (hk : k < N) (hj : j < 32) :
    (nullifierSlot pool k + j.toUInt64).toNat = pool.toNat + 360 + 32 * k + j := by
  have h88 := data_nat hP
  simp only [N] at hk
  have e1 : (pool + ABI.accDataOffset + (16 + 32 * 8 + 32 * k).toUInt64).toNat =
      pool.toNat + 88 + (16 + 32 * 8 + 32 * k) := by
    rw [toNat_add_nat (by rw [h88]; omega), h88]
  unfold nullifierSlot
  simp only [N]
  rw [toNat_add_nat (by rw [e1]; omega), e1]; omega

/-- **Deposit's effect on the decoding.** If only commitment slot `dc` (the deposit count) and the counts changed
in the pool's data, the slot now holds the 32 bytes at `cPtr` and the deposit count went up by one, the pool decodes
to the model state with `word s.mem cPtr` appended to the commitments. -/
theorem decodes_deposit {s s2 : SvmState} {pool : AccountView} {st : State} {cPtr : Ptr}
    (hD : Decodes s pool st) (hP : pool.toNat + 616 < 2 ^ 64) (hdc : depositCount s pool < N)
    (hcnt : depositCount s2 pool = depositCount s pool + 1) (hwc : withdrawCount s2 pool = withdrawCount s pool)
    (hslot : ∀ j < 32, s2.mem (commitSlot pool (depositCount s pool) + j.toUInt64) = s.mem (cPtr + j.toUInt64))
    (hfr : ∀ x : UInt64, pool.toNat + 104 ≤ x.toNat → x.toNat < pool.toNat + 616 →
      (x.toNat < pool.toNat + 104 + 32 * depositCount s pool ∨ pool.toNat + 136 + 32 * depositCount s pool ≤ x.toNat) →
      s2.mem x = s.mem x) :
    Decodes s2 pool ⟨st.commitments ++ [word s.mem cPtr], st.nullifiers⟩ := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD
  have hN : N = 8 := rfl
  have cs : ∀ k < N, k ≠ depositCount s pool → ∀ j < 32,
      s2.mem (commitSlot pool k + j.toUInt64) = s.mem (commitSlot pool k + j.toUInt64) := by
    intro k hk hne j hj
    have := cslot_nat hP hk hj
    exact hfr _ (by omega) (by omega) (by omega)
  have ns : ∀ k < N, ∀ j < 32,
      s2.mem (nullifierSlot pool k + j.toUInt64) = s.mem (nullifierSlot pool k + j.toUInt64) := by
    intro k hk j hj
    have := nslot_nat hP hk hj
    exact hfr _ (by omega) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · show st.commitments ++ [word s.mem cPtr] = _
    rw [hcnt, List.range_succ, List.map_append, d3]
    refine congr (congrArg HAppend.hAppend ?_) ?_
    · apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
      rw [word_eq, word_eq]; exact (beNat_congr fun j hj => cs k (by omega) (by omega) j hj).symm
    · simp only [List.map_cons, List.map_nil]
      rw [word_eq, word_eq, beNat_congr hslot]
  · show st.nullifiers = _
    rw [hwc, d4]
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [word_eq, word_eq]; exact (beNat_congr fun j hj => ns k (by omega) j hj).symm
  · intro k hk hge j hj
    rw [cs k hk (by omega) j hj]; exact d5 k hk (by omega) j hj
  · intro k hk hge j hj
    rw [ns k hk j hj]; exact d6 k hk (by omega) j hj

/-- **Withdraw's effect on the decoding**, the same for nullifier slot `wc` (the withdrawal count). -/
theorem decodes_withdraw {s s2 : SvmState} {pool : AccountView} {st : State} {nfPtr : Ptr}
    (hD : Decodes s pool st) (hP : pool.toNat + 616 < 2 ^ 64) (hwcN : withdrawCount s pool < N)
    (hcnt : withdrawCount s2 pool = withdrawCount s pool + 1) (hdc : depositCount s2 pool = depositCount s pool)
    (hslot : ∀ j < 32, s2.mem (nullifierSlot pool (withdrawCount s pool) + j.toUInt64) = s.mem (nfPtr + j.toUInt64))
    (hfr : ∀ x : UInt64, pool.toNat + 104 ≤ x.toNat → x.toNat < pool.toNat + 616 →
      (x.toNat < pool.toNat + 360 + 32 * withdrawCount s pool ∨
        pool.toNat + 392 + 32 * withdrawCount s pool ≤ x.toNat) →
      s2.mem x = s.mem x) :
    Decodes s2 pool ⟨st.commitments, st.nullifiers ++ [word s.mem nfPtr]⟩ := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD
  have hN : N = 8 := rfl
  have cs : ∀ k < N, ∀ j < 32,
      s2.mem (commitSlot pool k + j.toUInt64) = s.mem (commitSlot pool k + j.toUInt64) := by
    intro k hk j hj
    have := cslot_nat hP hk hj
    exact hfr _ (by omega) (by omega) (by omega)
  have ns : ∀ k < N, k ≠ withdrawCount s pool → ∀ j < 32,
      s2.mem (nullifierSlot pool k + j.toUInt64) = s.mem (nullifierSlot pool k + j.toUInt64) := by
    intro k hk hne j hj
    have := nslot_nat hP hk hj
    exact hfr _ (by omega) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · show st.commitments = _
    rw [hdc, d3]
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [word_eq, word_eq]; exact (beNat_congr fun j hj => cs k (by omega) j hj).symm
  · show st.nullifiers ++ [word s.mem nfPtr] = _
    rw [hcnt, List.range_succ, List.map_append, d4]
    refine congr (congrArg HAppend.hAppend ?_) ?_
    · apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
      rw [word_eq, word_eq]; exact (beNat_congr fun j hj => ns k (by omega) (by omega) j hj).symm
    · simp only [List.map_cons, List.map_nil]
      rw [word_eq, word_eq, beNat_congr hslot]
  · intro k hk hge j hj
    rw [cs k hk j hj]; exact d5 k hk (by omega) j hj
  · intro k hk hge j hj
    rw [ns k hk (by omega) j hj]; exact d6 k hk (by omega) j hj

theorem cslot_off (pool : AccountView) (k j : Nat) :
    commitSlot pool k + j.toUInt64 = pool + ABI.accDataOffset + (16 + 32 * k + j).toUInt64 := by
  unfold commitSlot; rw [UInt64.add_assoc, ← toUInt64_add]

theorem nslot_off (pool : AccountView) (k j : Nat) :
    nullifierSlot pool k + j.toUInt64 = pool + ABI.accDataOffset + (16 + 32 * N + 32 * k + j).toUInt64 := by
  unfold nullifierSlot; rw [UInt64.add_assoc, ← toUInt64_add]

/-- `Decodes` reads only the pool's 528 data bytes: the same bytes, wherever the account is, decode to the same
model state. (Between transactions the pool account may sit at another address.) -/
theorem decodes_transport {s s2 : SvmState} {p p2 : AccountView} {st : State} (hD : Decodes s p st)
    (h : ∀ j < poolDataLen, s2.mem (p2 + ABI.accDataOffset + j.toUInt64) = s.mem (p + ABI.accDataOffset + j.toUInt64)) :
    Decodes s2 p2 st := by
  have hN : N = 8 := rfl
  have hL : poolDataLen = 528 := rfl
  have e8 : ∀ k : Nat, (8 : UInt64) + k.toUInt64 = (8 + k).toUInt64 := fun k => by rw [toUInt64_add]; rfl
  have r0 : depositCount s2 p2 = depositCount s p := by
    have r := readU64_congr2 (s := s) (t := s2) (p := p + ABI.accDataOffset) (q := p2 + ABI.accDataOffset)
      fun k hk => h k (by omega)
    unfold depositCount; rw [r]
  have r8 : withdrawCount s2 p2 = withdrawCount s p := by
    have r := readU64_congr2 (s := s) (t := s2) (p := p + ABI.accDataOffset + 8) (q := p2 + ABI.accDataOffset + 8)
      fun k hk => by
        rw [UInt64.add_assoc (p2 + ABI.accDataOffset), UInt64.add_assoc (p + ABI.accDataOffset), e8]
        exact h _ (by omega)
    unfold withdrawCount; rw [r]
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD
  have cs : ∀ k < N, ∀ j < 32, s2.mem (commitSlot p2 k + j.toUInt64) = s.mem (commitSlot p k + j.toUInt64) := by
    intro k hk j hj; rw [cslot_off, cslot_off]; exact h _ (by omega)
  have ns : ∀ k < N, ∀ j < 32,
      s2.mem (nullifierSlot p2 k + j.toUInt64) = s.mem (nullifierSlot p k + j.toUInt64) := by
    intro k hk j hj; rw [nslot_off, nslot_off]; exact h _ (by omega)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [r0, d3]
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [word_eq, word_eq]; exact (beNat_congr fun j hj => cs k (by omega) j hj).symm
  · rw [r8, d4]
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    rw [word_eq, word_eq]; exact (beNat_congr fun j hj => ns k (by omega) j hj).symm
  · intro k hk hge j hj
    rw [cs k hk j hj]; exact d5 k hk (by omega) j hj
  · intro k hk hge j hj
    rw [ns k hk j hj]; exact d6 k hk (by omega) j hj

/-- All-zero memory decodes to the empty pool. -/
theorem decodes_zero (p : AccountView) : Decodes ({ mem := fun _ => 0 } : SvmState) p init := by
  have r : ∀ a, ({ mem := fun _ => 0 } : SvmState).readU64 a = 0 := fun _ => by
    simp [SvmState.readU64, SvmState.readU32]
  refine ⟨by simp [depositCount, r], by simp [withdrawCount, r], ?_, ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · simp [depositCount, r, init]
  · simp [withdrawCount, r, init]

/-- **A fresh pool account** (528 zero data bytes, as the System program creates it) decodes to the model's
`init`. -/
theorem decodes_fresh {s : SvmState} {p : AccountView}
    (h : ∀ j < poolDataLen, s.mem (p + ABI.accDataOffset + j.toUInt64) = 0) : Decodes s p init :=
  decodes_transport (decodes_zero p) h

end PoolProgram
