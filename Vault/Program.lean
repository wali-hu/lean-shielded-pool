import Kit

/-!
# The vault program (SPEC §3.1)

Accounts: 0 the vault, 1 the owner. Instruction data: `0` (init) or `1 ‖ amt` (withdraw, `amt` a little-endian u64).

* `init`: the owner signs; the vault is writable, owned by this program, and has 32 data bytes, all zero. Writes the
  owner's key there.
* `withdraw amt`: the owner signs and is writable; the vault is writable, owned by this program, has 32 data bytes,
  and they equal the owner's key. Moves `amt` lamports from the vault to the owner.

Built only from Kit's checks, lamport reads and writes, `checkedSub64`/`checkedAdd64`, and 8-byte loads and stores,
which `lsk prove`'s bytecode prover follows. This module holds the program alone: the prover unfolds every
definition in it.
-/

namespace Vault

open LeanSVM Kit

/-- Custom error 1: the signer is not the key stored in the vault. -/
abbrev errNotStoredOwner : UInt64 := 1

@[inline] def init (vault owner : AccountView) (progId : Ptr) : SolanaM Unit := do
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
  storeU64 d 0 w0
  storeU64 d 8 w1
  storeU64 d 16 w2
  storeU64 d 24 w3

@[inline] def withdraw (vault owner : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner owner
  requireWritable owner Err.invalidArgument
  requireWritable vault Err.invalidArgument
  requireOwner vault progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 32) Err.invalidAccountData
  requireKey owner vault.dataPtr errNotStoredOwner
  let vb ← AccountView.lamports vault
  let nv ← checkedSub64 vb amt Err.insufficientFunds
  let ob ← AccountView.lamports owner
  let no ← checkedAdd64 ob amt
  AccountView.setLamports vault nv
  AccountView.setLamports owner no

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (vault, owner, ix, progId) ← Input.parseStrict2 input
  if ix.len == 1 then
    SolanaM.require ((← loadU8 ix.ptr 0) == 0) Err.invalidInstructionData
    init vault owner progId
  else
    SolanaM.require (ix.len == 9) Err.invalidInstructionData
    SolanaM.require ((← loadU8 ix.ptr 0) == 1) Err.invalidInstructionData
    withdraw vault owner progId (← loadU64 ix.ptr 1)

end Vault
