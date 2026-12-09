import Pool.Program
import Pool.RefinementTheorems
import Pool.Theorems

/-!
# R's (a) witnesses with the real program

`nv_ra_deposit`, `nv_ra_withdraw`: concrete runs of the real handlers that meet every hypothesis of R and
succeed. The withdrawal is checked by `Vex`, which meets A1/A2 (a real proof check, not accept-all): the pool holds
one commitment `c`, the nullifier is that note's, and the proof decodes to its secret.
-/

namespace PoolProgram.Examples

open LeanSVM Kit Pool PoolProgram
open Pool.Examples (Vex toyCom toyNf)

/-! ## Deposit -/

/-- Where the example puts the System program's account. -/
def sysAcc : AccountView := poolAcc + 30000

/-- The fresh pool, with the System program's account at `sysAcc` (key all zero). The depositor is `recipAcc`
(signed, writable, `0x0101010101010101` lamports); the commitment is the 32 bytes at `nfAt`, `0x0101…01`. -/
def sDep : SvmState :=
  { sFresh with mem := fun x => if sysAcc + 8 ≤ x && x < sysAcc + 40 then 0 else sFresh.mem x }

theorem nv_ra_deposit : NV_Ra_deposit deposit := by
  obtain ⟨u, s', h, -⟩ := okWith_ok (p := fun _ => true)
    (r := deposit poolAcc recipAcc sysAcc progKey nfAt sDep) (by decide +kernel)
  refine ⟨poolAcc, recipAcc, sysAcc, progKey, nfAt, sDep, s', u, decoded sDep poolAcc, ?_, nv_r_t6, ?_, h⟩
  · unfold DepositLayout InInput Disjoint; decide
  · exact ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-! ## Withdraw -/

/-- The example's proof decoding: the big-endian value of the first 32 bytes. -/
def decFirst32 (b : ByteArray) : Nat := (List.range 32).foldl (fun acc k => acc * 256 + (b.get! k).toNat) 0

/-- The verifier routine that answers `V.verify` of what it reads and changes nothing. -/
def verifyDecoded (V : Verifier) (decProof : ByteArray → V.Proof) : VerifyFn := fun pool nfPtr keyPtr proofPtr s =>
  .ok (V.verify ⟨(decoded s pool).commitments, word s.mem nfPtr, word s.mem keyPtr⟩
    (decProof (bytesAt s.mem proofPtr proofLen))) s

theorem verifyDecoded_spec (V : Verifier) (decProof : ByteArray → V.Proof) :
    VerifierRoutineSpec V decProof (verifyDecoded V decProof) := by
  intro pool nfPtr keyPtr proofPtr s s' b st hd h
  simp only [verifyDecoded, SvmStep.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, fun _ _ => rfl, by cases s; rfl⟩
  rw [hd.2.2.1]; rfl

/-- The one-deposit pool (commitment `c = 0x0101…01`, odd, so `c = toyCom x` for `x = (c - 1) / 2`), with the
nullifier `toyNf x = c - 1` (`0x0101…0100`) at `nfAt` and a proof whose first 32 bytes are `x` (`0x0080…80`) at
`proofAt`. -/
def sWd : SvmState :=
  { sOne with mem := fun x =>
      if x = nfAt + 31 then 0
      else if x = proofAt then 0
      else if proofAt < x && x < proofAt + 32 then 0x80
      else sOne.mem x }

theorem nv_ra_withdraw : NV_Ra_withdraw withdraw := by
  obtain ⟨u, s', h, -⟩ := okWith_ok (p := fun _ => true)
    (r := withdraw (verifyDecoded Vex decFirst32) poolAcc recipAcc progKey nfAt proofAt sWd) (by decide +kernel)
  refine ⟨Vex, decFirst32, verifyDecoded Vex decFirst32, Nat, toyCom, toyNf, Pool.nv4a.1,
    verifyDecoded_spec _ _, poolAcc, recipAcc, progKey, nfAt, proofAt, sWd, s', u, decoded sWd poolAcc, ?_, ?_, h⟩
  · unfold WithdrawLayout InInput Disjoint; decide
  · exact ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel⟩

end PoolProgram.Examples
