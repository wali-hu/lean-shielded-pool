import Pool.Refinement

/-!
# A deliberately buggy withdraw handler (for R's non-vacuity)

Never compiled or deployed. It makes every check a withdraw should make (the pool is this program's and has 528
bytes, fewer withdrawals than deposits, the nullifier is not stored yet, the verifier routine accepts) and pays
`denom` from the pool to the recipient, but **never records the nullifier** (neither stores it nor counts it).
So the same proof could be replayed forever. `Pool.RefinementTheorems.nv_rb` proves R is false for it.
-/

namespace PoolProgram.Buggy

open LeanSVM Kit PoolProgram

/-- Custom errors. -/
abbrev errNoNote : UInt64 := 1
abbrev errNullifierSpent : UInt64 := 2
abbrev errBadProof : UInt64 := 3

/-- Refuses if nullifier slot `k` holds the 32 bytes at `nfPtr`, for each `k` in `ks` below the count `wc`. -/
def requireUnusedIn (pool : AccountView) (nfPtr : Ptr) (wc : UInt64) : List Nat → SolanaM Unit
  | [] => pure ()
  | k :: ks => do
    if k.toUInt64 < wc then
      let slot := nullifierSlot pool k
      let a0 ← loadU64 slot 0
      let a1 ← loadU64 slot 8
      let a2 ← loadU64 slot 16
      let a3 ← loadU64 slot 24
      let b0 ← loadU64 nfPtr 0
      let b1 ← loadU64 nfPtr 8
      let b2 ← loadU64 nfPtr 16
      let b3 ← loadU64 nfPtr 24
      SolanaM.require (!(a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3)) errNullifierSpent
    requireUnusedIn pool nfPtr wc ks

/-- BUG (for R): pays without recording the nullifier. -/
def withdrawNoRecord : WithdrawFn := fun vr pool recipient progId nfPtr proofPtr => do
  requireWritable pool Err.invalidArgument
  requireWritable recipient Err.invalidArgument
  requireOwner pool progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolDataLen.toUInt64) Err.invalidAccountData
  let dc ← loadU64 (AccountView.dataPtr pool) 0
  let wc ← loadU64 (AccountView.dataPtr pool) 8
  SolanaM.require (wc < dc) errNoNote
  requireUnusedIn pool nfPtr wc (List.range N)
  let ok ← vr pool nfPtr (AccountView.keyPtr recipient) proofPtr
  SolanaM.require ok errBadProof
  -- the nullifier should be stored in slot `wc` and the count raised here
  let pb ← AccountView.lamports pool
  let np ← checkedSub64 pb denom.toUInt64 Err.insufficientFunds
  let rb ← AccountView.lamports recipient
  let nr ← checkedAdd64 rb denom.toUInt64
  AccountView.setLamports pool np
  AccountView.setLamports recipient nr

end PoolProgram.Buggy
