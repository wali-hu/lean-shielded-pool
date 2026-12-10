import Pool.Refinement
import Pool.Verifier

/-!
# The shielded pool program (SPEC §4.3)

Accounts and instruction data:
* **deposit**: `[pool (w), depositor (s, w), System program]`, data `0 ‖ c[32]` (33 bytes).
* **withdraw**: `[pool (w), recipient (w)]`, data `1 ‖ nf[32] ‖ proof[384]` (417 bytes). Anyone may submit it.
  The entrypoint takes exactly 3 accounts as a deposit and exactly 2 as a withdrawal; any other count is refused
  (SPEC §4.6, PR8; the routing is proven in `Pool/Dispatch.lean`).

The pool account is program-owned with 528 data bytes (layout in `Pool.Refinement`); a fresh one (all zero) is the
model's `init`. There is no init instruction and no admin.

`deposit` checks, in this order, the pool, the depositor's signature, the System program's id, that `c` is
canonical (`< r`) and not zero, that fewer than 8 deposits were made, and that `c` is not already stored (so a
duplicate into a full pool fails with 7, not 6); then it pays `denom` lamports
in through the System program's `Transfer` and appends `c`. `withdraw` checks the pool, that fewer withdrawals than
deposits were made and that `nf` was never used, asks its verifier routine `vr` (in the deployed program
`PoolProgram.Groth16.verify`), then appends `nf`, moves `denom` lamports from the pool to the recipient, and checks
that the pool still holds `rentPool + denom × (deposits − withdrawals)` (PR9).

The System program call is laid out in the first 200 bytes of the heap (`cpiBuf`), not on the stack: R makes no
assumption about the stack pointer, and the heap lies below the input region, which R's frame is about. The
verifier keeps its scratch on the heap too (`Groth16.scratch`, from `0x300001000`), for the same reason.

Errors (custom): 2 an input not below r, 3 a curve syscall failed, 4 proof rejected, 5 zero commitment,
6 commitment already stored, 7 pool full, 8 nullifier already spent, 9 no deposit left to withdraw, 10 a verifier
input outside the input region (never for loader-placed accounts and instruction data: `guard_of_layout`), 11 after a
withdrawal the pool holds less than `rentPool + denom × (deposits − withdrawals)` lamports (PR9; unreachable from a
pool created with at least `rentPool` while the cluster's rent minimum is `≥ rentPool`, tested, not proven; a guard
against some bugs below the Lean source).
Built-in: `IllegalOwner` (pool not owned by the program), `InvalidAccountData` (pool size, an account not writable, a
duplicate account), `MissingRequiredSignature` (depositor), `IncorrectProgramId` (System program),
`InvalidInstructionData`.
-/

namespace PoolProgram

open LeanSVM LeanSVM.CPI Kit

abbrev errNotCanonical : UInt64 := 2
abbrev errProof : UInt64 := 4
abbrev errZero : UInt64 := 5
abbrev errDuplicate : UInt64 := 6
abbrev errFull : UInt64 := 7
abbrev errSpent : UInt64 := 8
abbrev errNoDeposit : UInt64 := 9
abbrev errInsolvent : UInt64 := 11

/-- The rent-exempt minimum for the pool account (528 data bytes): `(128 + 528) × 6,960` lamports (SPEC §4.6, PR9).
Hard-coded: lean-svm cannot read the Rent sysvar. The validator test checks it against the cluster. -/
abbrev rentPool : UInt64 := 4_565_760

/-- Where deposit lays out its System program call: the heap's first 200 bytes. -/
def cpiBuf : Ptr := 0x300000000

/-- The 8 bytes at `p + off` as a big-endian number. -/
@[inline] def beLimb (p : Ptr) (off : UInt64) : SolanaM UInt64 := do
  let b0 ← loadU8 p off
  let b1 ← loadU8 p (off + 1)
  let b2 ← loadU8 p (off + 2)
  let b3 ← loadU8 p (off + 3)
  let b4 ← loadU8 p (off + 4)
  let b5 ← loadU8 p (off + 5)
  let b6 ← loadU8 p (off + 6)
  let b7 ← loadU8 p (off + 7)
  return ((((((b0.toUInt64 * 256 + b1.toUInt64) * 256 + b2.toUInt64) * 256 + b3.toUInt64) * 256 +
    b4.toUInt64) * 256 + b5.toUInt64) * 256 + b6.toUInt64) * 256 + b7.toUInt64

/-- The 32-byte big-endian number with limbs `w0 ‖ w1 ‖ w2 ‖ w3` is below r
`= 0x73eda753299d7d48 ‖ 3339d80809a1d805 ‖ 53bda402fffe5bfe ‖ ffffffff00000001`. -/
@[inline] def limbsBelowR (w0 w1 w2 w3 : UInt64) : Bool :=
  w0 < 0x73eda753299d7d48 || (w0 == 0x73eda753299d7d48 && (w1 < 0x3339d80809a1d805 ||
    (w1 == 0x3339d80809a1d805 && (w2 < 0x53bda402fffe5bfe || (w2 == 0x53bda402fffe5bfe && w3 < 0xffffffff00000001)))))

/-- If `k < n`: the 32-byte slot `k` of the pool's area at data offset `off` differs from the 32 bytes at `p`. -/
@[inline] def absentAt (pool p : Ptr) (off n k err : UInt64) : SolanaM Unit := do
  if k < n then
    let e ← pubkeyEq (pool + ABI.accDataOffset + (off + 32 * k)) p
    SolanaM.require (!e) err

/-- The 32 bytes at `p` differ from each of the first `n` slots (of 8) of the area at data offset `off`. -/
@[inline] def absent (pool p : Ptr) (off n err : UInt64) : SolanaM Unit := do
  absentAt pool p off n 0 err
  absentAt pool p off n 1 err
  absentAt pool p off n 2 err
  absentAt pool p off n 3 err
  absentAt pool p off n 4 err
  absentAt pool p off n 5 err
  absentAt pool p off n 6 err
  absentAt pool p off n 7 err

/-- The System program's `Transfer` of `denom` lamports from `depositor` to `pool` (`sys`'s key is the program
id), laid out at `cpiBuf` as lean-svm's `systemTransfer` lays it out on the stack. -/
@[inline] def transferIn (sys depositor pool : AccountView) : SolanaM Unit := do
  let buf := cpiBuf
  storeU32 (buf + 184) 0 2
  storeU64 (buf + 184) 4 100_000_000
  writeMeta (buf + 40) depositor 1 1
  writeMeta (buf + 56) pool 1 0
  writeAccountInfo (buf + 72) depositor
  writeAccountInfo (buf + 128) pool
  writeInstruction buf (AccountView.keyPtr sys) (buf + 40) 2 (buf + 184) 12
  let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
  SolanaM.require (rc == 0) rc

/-- deposit (see the module doc). -/
@[inline] def deposit (pool depositor sys : AccountView) (progId cPtr : Ptr) : SolanaM Unit := do
  requireWritable pool
  requireOwner pool progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == 528) Err.invalidAccountData
  requireSigner depositor
  requireWritable depositor
  let k0 ← loadU64 sys 8
  let k1 ← loadU64 sys 16
  let k2 ← loadU64 sys 24
  let k3 ← loadU64 sys 32
  SolanaM.require (k0 == 0 && k1 == 0 && k2 == 0 && k3 == 0) Err.incorrectProgramId
  let c0 ← beLimb cPtr 0
  let c1 ← beLimb cPtr 8
  let c2 ← beLimb cPtr 16
  let c3 ← beLimb cPtr 24
  SolanaM.require (limbsBelowR c0 c1 c2 c3) errNotCanonical
  SolanaM.require (c0 != 0 || c1 != 0 || c2 != 0 || c3 != 0) errZero
  let dc ← AccountView.readDataU64 pool 0
  SolanaM.require (dc < 8) errFull
  absent pool cPtr 16 dc errDuplicate
  transferIn sys depositor pool
  memcpy (pool + ABI.accDataOffset + (16 + 32 * dc)) cPtr 32
  AccountView.writeDataU64 pool 0 (dc + 1)

/-- withdraw (see the module doc), with verifier routine `vr`. -/
@[inline] def withdraw (vr : VerifyFn) (pool recipient : AccountView) (progId nfPtr proofPtr : Ptr) :
    SolanaM Unit := do
  requireWritable pool
  requireOwner pool progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == 528) Err.invalidAccountData
  requireWritable recipient
  let dc ← AccountView.readDataU64 pool 0
  let wc ← AccountView.readDataU64 pool 8
  SolanaM.require (wc < dc) errNoDeposit
  absent pool nfPtr 272 wc errSpent
  let ok ← vr pool nfPtr (AccountView.keyPtr recipient) proofPtr
  SolanaM.require ok errProof
  memcpy (pool + ABI.accDataOffset + (272 + 32 * wc)) nfPtr 32
  AccountView.writeDataU64 pool 8 (wc + 1)
  moveLamports pool recipient 100_000_000
  -- PR9 (defence in depth): what the account now holds covers rent plus `denom` per note not yet withdrawn.
  let lam ← AccountView.lamports pool
  let dc' ← AccountView.readDataU64 pool 0
  let wc' ← AccountView.readDataU64 pool 8
  SolanaM.require (wc' ≤ dc' && dc' ≤ 8 && rentPool + 100_000_000 * (dc' - wc') ≤ lam) errInsolvent

/-- Exactly 3 accounts: deposit (33 data bytes, tag 0). Exactly 2: withdraw (417 bytes, tag 1), with the Groth16
verifier routine. Fewer than 2 accounts: `NotEnoughAccountKeys`; more than 3: `InvalidArgument`; data that does
not match the account count: `InvalidInstructionData` (SPEC §4.6, PR8). -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 3 then
    let (pool, depositor, sys, ix, progId) ← Input.parseStrict3 input
    SolanaM.require (ix.len == 33) Err.invalidInstructionData
    SolanaM.require ((← loadU8 ix.ptr 0) == 0) Err.invalidInstructionData
    deposit pool depositor sys progId (ix.ptr + 1)
  else if n == 2 then
    let (pool, recipient, ix, progId) ← Input.parseStrict2 input
    SolanaM.require (ix.len == 417) Err.invalidInstructionData
    SolanaM.require ((← loadU8 ix.ptr 0) == 1) Err.invalidInstructionData
    withdraw Groth16.verify pool recipient progId (ix.ptr + 1) (ix.ptr + 33)
  else if n < 2 then
    SolanaM.fail Err.notEnoughAccountKeys
  else
    SolanaM.fail Err.invalidArgument

end PoolProgram
