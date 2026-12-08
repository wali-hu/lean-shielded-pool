import Kit

/-!
# Deliberately buggy vault handlers

Each is the real handler (`Vault/Program.lean`) with one bug, and each makes one of V1–V3 false
(`Vault/Theorems.lean` proves it). They are never compiled or deployed.
-/

namespace Vault.Buggy

open LeanSVM Kit

/-- V1's bug: credits the owner but forgets to debit the vault (the balance check still runs). -/
def withdrawCreditOnly (vault owner : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner owner
  requireWritable owner Err.invalidArgument
  requireWritable vault Err.invalidArgument
  requireOwner vault progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 32) Err.invalidAccountData
  requireKey owner vault.dataPtr 1
  let vb ← AccountView.lamports vault
  let _ ← checkedSub64 vb amt Err.insufficientFunds
  let ob ← AccountView.lamports owner
  let no ← checkedAdd64 ob amt
  AccountView.setLamports owner no

/-- V2's bug: copies 40 bytes (five words) instead of the key's 32. -/
def initOverrun (vault owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner owner
  requireWritable vault Err.invalidArgument
  requireOwner vault progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 32) Err.invalidAccountData
  let d0 ← AccountView.readDataU64 vault 0
  let d1 ← AccountView.readDataU64 vault 8
  let d2 ← AccountView.readDataU64 vault 16
  let d3 ← AccountView.readDataU64 vault 24
  SolanaM.require (d0 ||| d1 ||| d2 ||| d3 == 0) Err.accountAlreadyInitialized
  let k := owner.keyPtr
  let d := vault.dataPtr
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  let w4 ← loadU64 k 32
  storeU64 d 0 w0
  storeU64 d 8 w1
  storeU64 d 16 w2
  storeU64 d 24 w3
  storeU64 d 32 w4

/-- V3's bug: never compares the vault's stored key with the signer. -/
def withdrawNoOwnerCheck (vault owner : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner owner
  requireWritable owner Err.invalidArgument
  requireWritable vault Err.invalidArgument
  requireOwner vault progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 32) Err.invalidAccountData
  let vb ← AccountView.lamports vault
  let nv ← checkedSub64 vb amt Err.insufficientFunds
  let ob ← AccountView.lamports owner
  let no ← checkedAdd64 ob amt
  AccountView.setLamports vault nv
  AccountView.setLamports owner no

end Vault.Buggy
