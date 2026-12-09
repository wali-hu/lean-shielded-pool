import Pool.Program
import Pool.Bytes

/-!
# What the deployed verifier routine is proven to do

`PoolProgram.Groth16.verify` (Pool/Verifier.lean) is the routine the deployed withdraw calls. A3
(`VerifierRoutineSpec`) asks two things of it: its answer is `V.verify` of the decoded inputs, and it changes no
byte of the input region and nothing but memory. This file proves the second half, for every successful run,
and that a run that succeeds had all of its inputs in the input region, apart from its scratch. The first half, the
answer, is not proven: it is tested on the validator (scripts/test-pool.sh). `a3_of_answer` shows it is all that is left of A3.

* `verify_frame`: on `.ok`, no byte at or above `inputStart` changed, and no field but `mem` did.
* `verify_guard`, `verify_inputs_apart`: on `.ok`, the pool's 528 data bytes, the nullifier, the key and the proof
  lie in the input region, so none of them overlaps the scratch (`scratch`, 2,980 bytes on the heap).
* `verify_refuses_*`: concrete runs where the guard refuses (custom error 10); `guard_of_layout`: it never refuses
  the pointers withdraw passes under T4's `WithdrawLayout`.
* `a3_of_answer`: the answer half of A3 alone gives A3 for the deployed routine.
-/

namespace PoolProgram

open LeanSVM Kit Pool

/-! ## Runs that leave the input region alone -/

/-- From `s` to `s'` no byte at or above `inputStart` changed, and no field but `mem` did. -/
def Below (s s' : SvmState) : Prop :=
  (∀ x : UInt64, inputStart.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s

theorem inputStart_nat : inputStart.toNat = 0x400000000 := rfl

theorem below_refl (s : SvmState) : Below s s := ⟨fun _ _ => rfl, rfl⟩

theorem below_trans {s s1 s2 : SvmState} (h1 : Below s s1) (h2 : Below s1 s2) : Below s s2 := by
  refine ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), ?_⟩
  have a := h1.2; have b := h2.2
  cases s; cases s1; cases s2
  simp only [SvmState.mk.injEq] at a b ⊢
  simp_all

theorem below_writeU8 (s : SvmState) {p : UInt64} (v : UInt8) (h : p.toNat < inputStart.toNat) :
    Below s (s.writeU8 p v) := by
  refine ⟨fun x hx => ?_, rfl⟩
  have : x ≠ p := fun e => by subst e; omega
  simp [SvmState.writeU8, this]

theorem toNat_add_lit {p : UInt64} (k : UInt64) (h : p.toNat + k.toNat ≤ inputStart.toNat) :
    (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add]; rw [inputStart_nat] at h; omega

theorem below_writeU16 (s : SvmState) {p : UInt64} (v : UInt16) (h : p.toNat + 2 ≤ inputStart.toNat) :
    Below s (s.writeU16 p v) := by
  have : (1 : UInt64).toNat = 1 := rfl
  have e := toNat_add_lit 1 (p := p) (by omega)
  show Below s ((s.writeU8 p v.toUInt8).writeU8 (p + 1) (v >>> 8).toUInt8)
  exact below_trans (below_writeU8 s v.toUInt8 (by omega)) (below_writeU8 _ _ (by omega))

theorem below_writeU32 (s : SvmState) {p : UInt64} (v : UInt32) (h : p.toNat + 4 ≤ inputStart.toNat) :
    Below s (s.writeU32 p v) := by
  have : (2 : UInt64).toNat = 2 := rfl
  have e := toNat_add_lit 2 (p := p) (by omega)
  show Below s ((s.writeU16 p v.toUInt16).writeU16 (p + 2) (v >>> 16).toUInt16)
  exact below_trans (below_writeU16 s v.toUInt16 (by omega)) (below_writeU16 _ _ (by omega))

theorem below_writeU64 (s : SvmState) {p : UInt64} (v : UInt64) (h : p.toNat + 8 ≤ inputStart.toNat) :
    Below s (s.writeU64 p v) := by
  have : (4 : UInt64).toNat = 4 := rfl
  have e := toNat_add_lit 4 (p := p) (by omega)
  show Below s ((s.writeU32 p v.toUInt32).writeU32 (p + 4) (v >>> 32).toUInt32)
  exact below_trans (below_writeU32 s v.toUInt32 (by omega)) (below_writeU32 _ _ (by omega))

theorem below_memcpyLoop (dst src len : UInt64) (h : dst.toNat + len.toNat ≤ inputStart.toNat) :
    ∀ i ≤ len.toNat, ∀ st : SvmState, Below st (sysMemcpy.loop dst src len i st) := by
  intro i
  induction i with
  | zero => intro _ st; exact below_refl st
  | succ n ih =>
    intro hn st
    simp only [sysMemcpy.loop]
    have e : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
      toNat_add_nat (by rw [inputStart_nat] at h; omega)
    exact below_trans (below_writeU8 st _ (by omega)) (ih (by omega) _)

theorem below_memsetLoop (dst val len : UInt64) (h : dst.toNat + len.toNat ≤ inputStart.toNat) :
    ∀ i ≤ len.toNat, ∀ st : SvmState, Below st (sysMemset.loop dst val len i st) := by
  intro i
  induction i with
  | zero => intro _ st; exact below_refl st
  | succ n ih =>
    intro hn st
    simp only [sysMemset.loop]
    have e : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
      toNat_add_nat (by rw [inputStart_nat] at h; omega)
    exact below_trans (below_writeU8 st _ (by omega)) (ih (by omega) _)

/-- Every successful run of `m` leaves the input region and every field but `mem` alone. -/
def Keeps {α : Type} (m : SolanaM α) : Prop := ∀ s a s', m s = .ok a s' → Below s s'

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : SolanaM α) := by
  intro s b s' h
  have h' : SvmStep.ok a s = SvmStep.ok b s' := h
  injection h' with _ h2; subst h2; exact below_refl _

theorem keeps_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : Keeps m) (hf : ∀ a, Keeps (f a)) :
    Keeps (m >>= f) := by
  intro s b s' h
  change SolanaM.bind m f s = _ at h
  unfold SolanaM.bind at h
  split at h
  next a s1 hs1 => exact below_trans (hm s a s1 hs1) (hf a s1 b s' h)
  next => cases h

theorem keeps_require (c : Bool) (code : UInt64) : Keeps (SolanaM.require c code) := by
  intro s a s' h
  unfold SolanaM.require at h
  split at h
  · exact keeps_pure () s a s' h
  · cases h

theorem keeps_load8 (p : Ptr) : Keeps (rawLoadU8 p) := by
  intro s a s' h; simp only [rawLoadU8, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact below_refl _

theorem keeps_load32 (p : Ptr) : Keeps (rawLoadU32 p) := by
  intro s a s' h; simp only [rawLoadU32, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact below_refl _

theorem keeps_load64 (p : Ptr) : Keeps (rawLoadU64 p) := by
  intro s a s' h; simp only [rawLoadU64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact below_refl _

theorem keeps_store8 (p : Ptr) (v : UInt8) (h : p.toNat < inputStart.toNat) : Keeps (rawStoreU8 p v) := by
  intro s a s' hr; simp only [rawStoreU8, SvmStep.ok.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  exact below_writeU8 s v h

theorem keeps_store64 (p : Ptr) (v : UInt64) (h : p.toNat + 8 ≤ inputStart.toNat) : Keeps (rawStoreU64 p v) := by
  intro s a s' hr; simp only [rawStoreU64, SvmStep.ok.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  exact below_writeU64 s v h

theorem keeps_memcpy (dst src len : UInt64) (h : dst.toNat + len.toNat ≤ inputStart.toNat) :
    Keeps (sysMemcpy dst src len) := by
  intro s a s' hr; simp only [sysMemcpy, SvmStep.ok.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  exact below_memcpyLoop dst src len h _ (Nat.le_refl _) s

theorem keeps_memset (dst val len : UInt64) (h : dst.toNat + len.toNat ≤ inputStart.toNat) :
    Keeps (sysMemset dst val len) := by
  intro s a s' hr; simp only [sysMemset, SvmStep.ok.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  exact below_memsetLoop dst val len h _ (Nat.le_refl _) s

theorem keeps_memcmp (a b len r : UInt64) (h : r.toNat + 4 ≤ inputStart.toNat) : Keeps (sysMemcmp a b len r) := by
  intro s u s' hr; simp only [sysMemcmp, SvmStep.ok.injEq] at hr; obtain ⟨-, rfl⟩ := hr
  exact below_writeU32 s _ h

theorem keeps_groupOp (c op l r o : UInt64) (h : o.toNat + Curve.pointLen c ≤ inputStart.toNat) :
    Keeps (sysCurveGroupOp c op l r o) := by
  intro s a s' hr
  obtain ⟨-, -, hf, -⟩ := sysCurveGroupOp_spec c op l r o s
  obtain ⟨h1, h2, -⟩ := hf a s' hr (by rw [inputStart_nat] at h; omega)
  exact ⟨fun x hx => h1 x (Or.inr (by rw [inputStart_nat] at hx h; omega)), h2⟩

theorem keeps_pairing (c n g1 g2 o : UInt64) (h : o.toNat + Curve.gtLen ≤ inputStart.toNat) :
    Keeps (sysCurvePairingMap c n g1 g2 o) := by
  intro s a s' hr
  obtain ⟨-, -, hf, -⟩ := sysCurvePairingMap_spec c n g1 g2 o s
  obtain ⟨h1, h2, -⟩ := hf a s' hr (by rw [inputStart_nat] at h; omega)
  exact ⟨fun x hx => h1 x (Or.inr (by rw [inputStart_nat] at hx h; omega)), h2⟩

/-! The wrappers the verifier calls, each matched by its head symbol only. -/

theorem keeps_loadU8 (p off : UInt64) : Keeps (loadU8 p off) := keeps_load8 _
theorem keeps_loadU32 (p off : UInt64) : Keeps (loadU32 p off) := keeps_load32 _
theorem keeps_readDataU64 (acc : AccountView) (off : UInt64) : Keeps (AccountView.readDataU64 acc off) :=
  keeps_load64 _
theorem keeps_storeU8 (p off : UInt64) (v : UInt8) (h : (p + off).toNat < inputStart.toNat) :
    Keeps (storeU8 p off v) := keeps_store8 _ _ h
theorem keeps_storeU64 (p off v : UInt64) (h : (p + off).toNat + 8 ≤ inputStart.toNat) :
    Keeps (storeU64 p off v) := keeps_store64 _ _ h
theorem keeps_memcpyW (dst src len : UInt64) (h : dst.toNat + len.toNat ≤ inputStart.toNat) :
    Keeps (memcpy dst src len) := keeps_memcpy _ _ _ h
theorem keeps_memsetW (dst val len : UInt64) (h : dst.toNat + len.toNat ≤ inputStart.toNat) :
    Keeps (memset dst val len) := keeps_memset _ _ _ h
theorem keeps_curveGroupOp (c op l r o : UInt64) (h : o.toNat + Curve.pointLen c ≤ inputStart.toNat) :
    Keeps (curveGroupOp c op l r o) := keeps_groupOp _ _ _ _ _ h
theorem keeps_curvePairingMap (c n g1 g2 o : UInt64) (h : o.toNat + Curve.gtLen ≤ inputStart.toNat) :
    Keeps (curvePairingMap c n g1 g2 o) := keeps_pairing _ _ _ _ _ h

/-- `belowR` only reads. -/
theorem keeps_belowR (p : Ptr) : Keeps (Smoke.Groth16.belowR p) := by
  unfold Smoke.Groth16.belowR Smoke.Groth16.loadBE64
  repeat (with_reducible first
    | refine keeps_bind ?_ (fun _ => ?_)
    | exact keeps_pure _
    | exact keeps_loadU8 _ _)

/-- Takes a `Keeps` goal apart: binds, then each primitive the verifier uses, matched by head symbol only
(`with_reducible`, so a mismatch fails at once rather than unfolding a copy loop), with its address side condition
closed by evaluation in the kernel (the addresses are fixed heap addresses). -/
macro "keeps_tac" : tactic => `(tactic| repeat (with_reducible first
  | refine keeps_bind ?_ (fun _ => ?_)
  | exact keeps_pure _
  | exact keeps_require _ _
  | exact keeps_belowR _
  | exact keeps_loadU8 _ _
  | exact keeps_loadU32 _ _
  | exact keeps_readDataU64 _ _
  | exact keeps_storeU8 _ _ _ (by decide +kernel)
  | exact keeps_storeU64 _ _ _ (by decide +kernel)
  | exact keeps_memcpyW _ _ _ (by decide +kernel)
  | exact keeps_memsetW _ _ _ (by decide +kernel)
  | exact keeps_memcmp _ _ _ _ (by decide +kernel)
  | exact keeps_curveGroupOp _ _ _ _ _ (by decide +kernel)
  | exact keeps_curvePairingMap _ _ _ _ _ (by decide +kernel)))

/-! ## The deployed routine -/

open Groth16 in
set_option maxRecDepth 100000 in
/-- Every successful run of the deployed verifier leaves the input region and every field but `mem` alone: its
writes all land in `scratch`, on the heap. -/
theorem verify_keeps (pool : AccountView) (nfPtr keyPtr proofPtr : Ptr) :
    Keeps (verify pool nfPtr keyPtr proofPtr) := by
  unfold verify
  dsimp only [storeAlpha, storeBetaGammaDelta, storeIc0, storeIc1, storeIc2, storeIc3, storeIc4, storeIc5,
    storeIc6, storeIc7, storeIc8, storeIc9, storeIc10, storeIc11, storeIc12]
  keeps_tac

/-- **The frame half of A3, proven.** A successful run of the deployed verifier changes no byte at or above
`inputStart` and no field but `mem` (so neither `stackSp`). -/
theorem verify_frame (pool : AccountView) (nfPtr keyPtr proofPtr : Ptr) (s s' : SvmState) (b : Bool)
    (h : Groth16.verify pool nfPtr keyPtr proofPtr s = .ok b s') :
    (∀ x : UInt64, inputStart.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem, stackSp := s.stackSp } = s := by
  obtain ⟨h1, h2⟩ := verify_keeps pool nfPtr keyPtr proofPtr s b s' h
  refine ⟨h1, ?_⟩
  cases s; cases s'
  simp only [SvmState.mk.injEq] at h2 ⊢
  simp_all

/-! ## Its inputs, on success -/

theorem bind_require_ok {β : Type} {c : Bool} {code : UInt64} {f : Unit → SolanaM β} {s s' : SvmState} {b : β}
    (h : (SolanaM.require c code >>= f) s = .ok b s') : c = true := by
  cases c
  · simp [bind, SolanaM.bind, SolanaM.require, SolanaM.fail] at h
  · rfl

/-- On success, the guard held: the four inputs lie in the input region (custom error 10 otherwise). -/
theorem verify_guard {pool : AccountView} {nfPtr keyPtr proofPtr : Ptr} {s s' : SvmState} {b : Bool}
    (h : Groth16.verify pool nfPtr keyPtr proofPtr s = .ok b s') :
    Groth16.inInput (AccountView.dataPtr pool) 528 = true ∧ Groth16.inInput nfPtr 32 = true ∧
      Groth16.inInput keyPtr 32 = true ∧ Groth16.inInput proofPtr 384 = true := by
  unfold Groth16.verify at h
  have := bind_require_ok h
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem inInput_nat {p n : UInt64} (hn : n.toNat < 1024) (h : Groth16.inInput p n = true) :
    inputStart.toNat ≤ p.toNat ∧ p.toNat + n.toNat < 2 ^ 64 := by
  simp only [Groth16.inInput, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
  obtain ⟨h1, h2⟩ := h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))] at h2
  simp at h1 h2
  rw [inputStart_nat]; omega

/-- The guard bites (concrete checks): a pool account below the input region (here at the heap's start), a
nullifier pointer into the scratch, and a proof that would wrap past the end of memory are each refused with
custom error 10, before any byte is written. -/
theorem verify_refuses_heap_pool :
    Groth16.verify (0x300000000 : AccountView) 0x400000000 0x400000000 0x400000000 SvmState.empty =
      .err (Err.custom 10) SvmState.empty := by rfl

theorem verify_refuses_scratch_nullifier :
    Groth16.verify (0x400000008 : AccountView) Groth16.scratch 0x400000000 0x400000000 SvmState.empty =
      .err (Err.custom 10) SvmState.empty := by rfl

theorem verify_refuses_wrapping_proof :
    Groth16.verify (0x400000008 : AccountView) 0x400000000 0x400000000 0xFFFFFFFFFFFFFF00 SvmState.empty =
      .err (Err.custom 10) SvmState.empty := by rfl

/-- The scratch: 2,980 bytes from `scratch`, all below `inputStart`. -/
theorem scratch_below : Groth16.scratch.toNat + 2980 ≤ inputStart.toNat := by decide

/-- **What A3 needs of the inputs, on success.** The pool's 528 data bytes, the 32 nullifier bytes, the 32 key
bytes and the 384 proof bytes lie in the input region without wrap-around, so none of them overlaps the scratch:
the routine read them as they were. -/
theorem verify_inputs_apart {pool : AccountView} {nfPtr keyPtr proofPtr : Ptr} {s s' : SvmState} {b : Bool}
    (h : Groth16.verify pool nfPtr keyPtr proofPtr s = .ok b s') :
    (Groth16.scratch.toNat + 2980 ≤ (AccountView.dataPtr pool).toNat ∧ (AccountView.dataPtr pool).toNat + 528 < 2 ^ 64) ∧
    (Groth16.scratch.toNat + 2980 ≤ nfPtr.toNat ∧ nfPtr.toNat + 32 < 2 ^ 64) ∧
    (Groth16.scratch.toNat + 2980 ≤ keyPtr.toNat ∧ keyPtr.toNat + 32 < 2 ^ 64) ∧
    (Groth16.scratch.toNat + 2980 ≤ proofPtr.toNat ∧ proofPtr.toNat + 384 < 2 ^ 64) := by
  obtain ⟨a, b, c, d⟩ := verify_guard h
  have a := inInput_nat (by decide) a; have b := inInput_nat (by decide) b
  have c := inInput_nat (by decide) c; have d := inInput_nat (by decide) d
  have sb := scratch_below
  simp only [show (528 : UInt64).toNat = 528 from rfl, show (32 : UInt64).toNat = 32 from rfl,
    show (384 : UInt64).toNat = 384 from rfl] at a b c d
  omega

theorem inInput_of_nat {p n : UInt64} (hn : n.toNat < 1024) (h1 : inputStart.toNat ≤ p.toNat)
    (h2 : p.toNat + n.toNat < 2 ^ 64) : Groth16.inInput p n = true := by
  simp only [Groth16.inInput, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp; rw [inputStart_nat] at h1; omega

/-- **The guard passes on loader-shaped inputs.** Under T4's `WithdrawLayout` (the accounts and the instruction
where the loader puts them), the pointers withdraw hands the verifier all pass its guard, so custom error 10 cannot
come from a loader-placed instruction. -/
theorem guard_of_layout {pool recipient : AccountView} {nfPtr proofPtr : Ptr}
    (h : WithdrawLayout pool recipient nfPtr proofPtr) :
    (Groth16.inInput (AccountView.dataPtr pool) 528 && Groth16.inInput nfPtr 32 &&
      Groth16.inInput (AccountView.keyPtr recipient) 32 && Groth16.inInput proofPtr 384) = true := by
  obtain ⟨⟨p1, p2⟩, ⟨r1, r2⟩, ⟨n1, n2⟩, ⟨q1, q2⟩, -⟩ := h
  simp only [header, poolDataLen, N, proofLen] at p2 r2 q2
  have ed : (AccountView.dataPtr pool).toNat = pool.toNat + 88 := by
    simp only [AccountView.dataPtr, ABI.accDataOffset]; rw [UInt64.toNat_add]; simp; omega
  have ek : (AccountView.keyPtr recipient).toNat = recipient.toNat + 8 := by
    simp only [AccountView.keyPtr, ABI.accKeyOffset]; rw [UInt64.toNat_add]; simp; omega
  have c528 : (528 : UInt64).toNat = 528 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  have c384 : (384 : UInt64).toNat = 384 := rfl
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨inInput_of_nat (by omega) (by omega) (by omega), inInput_of_nat (by omega) n1 (by omega)⟩,
    inInput_of_nat (by omega) (by omega) (by omega)⟩, inInput_of_nat (by omega) q1 (by omega)⟩

/-- **All that is left of A3 is its answer.** If the deployed routine's answer is `V.verify` of the decoded inputs
(tested, not proven), it meets A3: the frame half is `verify_frame`. -/
theorem a3_of_answer (V : Verifier) (decProof : ByteArray → V.Proof)
    (hans : ∀ (pool : AccountView) (nfPtr keyPtr proofPtr : Ptr) (s s' : SvmState) (b : Bool) (st : State),
      Decodes s pool st → Groth16.verify pool nfPtr keyPtr proofPtr s = .ok b s' →
      b = V.verify ⟨st.commitments, word s.mem nfPtr, word s.mem keyPtr⟩ (decProof (bytesAt s.mem proofPtr proofLen))) :
    VerifierRoutineSpec V decProof Groth16.verify := by
  intro pool nfPtr keyPtr proofPtr s s' b st hd hr
  exact ⟨hans pool nfPtr keyPtr proofPtr s s' b st hd hr, verify_frame pool nfPtr keyPtr proofPtr s s' b hr⟩

end PoolProgram
