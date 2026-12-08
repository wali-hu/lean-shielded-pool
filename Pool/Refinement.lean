import Kit
import Pool.Model

/-!
# R: the pool program does what the model says (SPEC §4.3), statement only

The handlers are arguments, so the same `Prop` applies to the real program (later) and to the deliberately buggy
handlers in `Pool.RefinementBuggy`. Everything is over lean-svm's machine state: memory is `UInt64 → UInt8`.

**The pool account** (owned by the program, 528 data bytes starting at `pool + 88`):

| data bytes | contents |
|---|---|
| `[0, 8)` | deposit count, u64 little-endian |
| `[8, 16)` | withdrawal count, u64 little-endian |
| `[16, 272)` | 8 commitment slots of 32 bytes, each a big-endian number |
| `[272, 528)` | 8 nullifier slots of 32 bytes |

Slots past the count are all zero. A fresh pool (all 528 bytes zero) is the model's `init`.

**R** says, for each handler: if it succeeds from state `s` (giving `s'`), with the pool account decoding to the
model state `st`, then the program's checks held, the model's `step` succeeds on the decoded instruction and the
pool in `s'` decodes to its result, exactly `denom` lamports moved between exactly the two named accounts, and no
other byte of the accounts or the instruction changed.

Hypotheses R takes (SPEC §2 trust list):
* **A3** `VerifierRoutineSpec`: the verifier routine answers `V.verify` of the decoded public inputs and changes no
  byte of the accounts or the instruction.
* **T4** `DepositLayout` / `WithdrawLayout`: the accounts and instruction fields lie where the loader puts them:
  in the input region, not wrapping, not overlapping one another.
* **T6** `SystemTransferSpec`: the System program's `Transfer`, called by deposit, moves exactly the amount asked
  and nothing else (an assumption about the CPI handler, as Kit's `TransferCheckedSpec` is for SPL Token).
-/

namespace PoolProgram

open LeanSVM Kit Pool

/-! ## Constants (compile-time in the program) -/

/-- Capacity: at most 8 deposits ever. -/
abbrev N : Nat := 8
/-- Lamports per note: 0.1 SOL. -/
abbrev denom : Nat := 100_000_000
/-- The model's configuration the program implements. -/
def poolCfg : Config := { capacity := N, denom := denom }
/-- The pool account's data length: two counts and 2 × 8 slots of 32 bytes. -/
abbrev poolDataLen : Nat := 16 + 64 * N
/-- A withdrawal proof's length (Groth16 over BLS12-381, uncompressed: `-A ‖ B ‖ C`). -/
abbrev proofLen : Nat := 384
/-- Where the input region (accounts, then instruction data) starts; lsk's `Spec.inputStart`. -/
abbrev inputStart : UInt64 := 0x400000000
/-- The BLS12-381 scalar field order `r`, the `inputBound` of the deployed verifier. -/
def blsR : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-! ## Reading the pool account -/

/-- The 32 bytes at `p`, read as a big-endian number (a model `Word`). -/
def word (mem : Mem) (p : Ptr) : Word :=
  (List.range 32).foldl (fun acc k => acc * 256 + (mem (p + k.toUInt64)).toNat) 0

/-- Where commitment slot `k` starts. -/
def commitSlot (pool : AccountView) (k : Nat) : Ptr := pool + ABI.accDataOffset + (16 + 32 * k).toUInt64
/-- Where nullifier slot `k` starts. -/
def nullifierSlot (pool : AccountView) (k : Nat) : Ptr :=
  pool + ABI.accDataOffset + (16 + 32 * N + 32 * k).toUInt64

def depositCount (s : SvmState) (pool : AccountView) : Nat := (s.readU64 (pool + ABI.accDataOffset)).toNat
def withdrawCount (s : SvmState) (pool : AccountView) : Nat := (s.readU64 (pool + ABI.accDataOffset + 8)).toNat

/-- **The pool account decodes to the model state `st`**: both counts are at most 8, the first `depositCount`
commitment slots hold `st.commitments` in order and the first `withdrawCount` nullifier slots hold
`st.nullifiers`, and every slot past its count is all zero. (So the 528 bytes are determined by `st`.) -/
def Decodes (s : SvmState) (pool : AccountView) (st : State) : Prop :=
  depositCount s pool ≤ N ∧ withdrawCount s pool ≤ N ∧
  st.commitments = (List.range (depositCount s pool)).map (fun k => word s.mem (commitSlot pool k)) ∧
  st.nullifiers = (List.range (withdrawCount s pool)).map (fun k => word s.mem (nullifierSlot pool k)) ∧
  (∀ k < N, depositCount s pool ≤ k → ∀ j < 32, s.mem (commitSlot pool k + j.toUInt64) = 0) ∧
  (∀ k < N, withdrawCount s pool ≤ k → ∀ j < 32, s.mem (nullifierSlot pool k + j.toUInt64) = 0)

/-! ## Memory regions (T4) -/

/-- `n` bytes at `a` lie in the input region and do not wrap around. -/
def InInput (a : Ptr) (n : Nat) : Prop := inputStart.toNat ≤ a.toNat ∧ a.toNat + n < 2 ^ 64

/-- `m` bytes at `a` and `n` bytes at `b` do not overlap. -/
def Disjoint (a : Ptr) (m : Nat) (b : Ptr) (n : Nat) : Prop := a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

/-- Address `x` is not one of the `n` bytes at `a`. -/
def Off (x a : Ptr) (n : Nat) : Prop := x.toNat < a.toNat ∨ a.toNat + n ≤ x.toNat

/-- An account's serialized header (flags, key, owner, lamports, data length) is 88 bytes; the pool's data follows. -/
abbrev header : Nat := 88

/-- **T4 for deposit.** The pool (header and data), the depositor's and the System program's headers and the 32
commitment bytes of the instruction lie in the input region, apart from one another. -/
def DepositLayout (pool depositor sys : AccountView) (cPtr : Ptr) : Prop :=
  InInput pool (header + poolDataLen) ∧ InInput depositor header ∧ InInput sys header ∧ InInput cPtr 32 ∧
  Disjoint pool (header + poolDataLen) depositor header ∧ Disjoint pool (header + poolDataLen) sys header ∧
  Disjoint depositor header sys header ∧
  Disjoint cPtr 32 pool (header + poolDataLen) ∧ Disjoint cPtr 32 depositor header ∧ Disjoint cPtr 32 sys header

/-- **T4 for withdraw.** The pool, the recipient's header, the 32 nullifier bytes and the 384 proof bytes lie in the
input region, apart from one another. -/
def WithdrawLayout (pool recipient : AccountView) (nfPtr proofPtr : Ptr) : Prop :=
  InInput pool (header + poolDataLen) ∧ InInput recipient header ∧ InInput nfPtr 32 ∧ InInput proofPtr proofLen ∧
  Disjoint pool (header + poolDataLen) recipient header ∧
  Disjoint nfPtr 32 pool (header + poolDataLen) ∧ Disjoint nfPtr 32 recipient header ∧
  Disjoint proofPtr proofLen pool (header + poolDataLen) ∧ Disjoint proofPtr proofLen recipient header ∧
  Disjoint nfPtr 32 proofPtr proofLen

/-! ## The verifier routine and A3 -/

/-- The verifier routine the withdraw handler calls: given the pool account, the nullifier's 32 bytes, the
recipient's key and the proof's 384 bytes, it answers yes or no. A parameter of the program, so the theorems hold
for any routine meeting A3. -/
abbrev VerifyFn := (pool : AccountView) → (nfPtr keyPtr proofPtr : Ptr) → SolanaM Bool

/-- **A3.** When the routine finishes on a pool that decodes to `st`, its answer is `V.verify` of
(the pool's commitments, the nullifier, the recipient's key) and the decoded proof, and it changed no byte from the
input region up and nothing in the state but memory and the stack pointer. (It may use the stack and the heap.)
For the deployed routine, `V.verify` includes the check that every public input is below `r` (SPEC §2). -/
def VerifierRoutineSpec (V : Verifier) (decProof : ByteArray → V.Proof) (vr : VerifyFn) : Prop :=
  ∀ (pool : AccountView) (nfPtr keyPtr proofPtr : Ptr) (s s' : SvmState) (b : Bool) (st : State),
    Decodes s pool st →
    vr pool nfPtr keyPtr proofPtr s = .ok b s' →
    b = V.verify ⟨st.commitments, word s.mem nfPtr, word s.mem keyPtr⟩ (decProof (bytesAt s.mem proofPtr proofLen)) ∧
    (∀ x : UInt64, inputStart.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem, stackSp := s.stackSp } = s

/-! ## The System program's Transfer (T6) -/

/-- **T6.** The System program's `Transfer` (program id all zero, data `2u32 ‖ amount u64`, accounts
`[from, to]`), as a property of the call handler: when it succeeds, both accounts were writable, `from` held the
amount, `to` does not overflow, and its only effect is to move the amount between the two balances. This is exactly
what lean-svm's own model of the call does (`defaultCpiHandler`), and what Agave's System program does in this case;
it says nothing about calls it does not describe. -/
def SystemTransferSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ (mem : Mem) (inv : CpiInvocation) (src dst : CpiAccountInfo) (rest : List CpiAccountInfo),
    key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0) → 12 ≤ inv.dataLen → memReadU32 mem inv.dataPtr = 2 →
    inv.infos = src :: dst :: rest → (h mem inv).1 = 0 →
    let amt := memReadU64 mem (inv.dataPtr + 4)
    let srcLam := memReadU64 mem src.lamportsPtr
    let m1 := memWriteU64 mem src.lamportsPtr (srcLam - amt)
    let dstLam := memReadU64 m1 dst.lamportsPtr
    src.isWritable = true ∧ dst.isWritable = true ∧ amt.toNat ≤ srcLam.toNat ∧ dstLam.toNat + amt.toNat < 2 ^ 64 ∧
    (h mem inv).2 = memWriteU64 m1 dst.lamportsPtr (dstLam + amt)

/-! ## The handlers' shapes -/

/-- deposit: the pool, the depositor (signs, pays), the System program's account, this program's id, and where
the instruction's 32 commitment bytes are. -/
abbrev DepositFn := (pool depositor sys : AccountView) → (progId cPtr : Ptr) → SolanaM Unit

/-- withdraw: the verifier routine, the pool, the recipient, this program's id, and where the instruction's 32
nullifier bytes and 384 proof bytes are. -/
abbrev WithdrawFn := VerifyFn → (pool recipient : AccountView) → (progId nfPtr proofPtr : Ptr) → SolanaM Unit

/-! ## R -/

/-- **R for deposit.** If deposit succeeds on a pool that decodes to `st` (accounts laid out as the loader lays them
out, System program's Transfer as described), then, with `c` the instruction's commitment:
1. the program's checks held: the pool is owned by this program and has 528 data bytes, the System program account
   is the System program, and `c` is canonical (`c < inputBound`), not zero and not already stored;
2. the model's deposit of `c` succeeds, and the pool in `s'` decodes to its result;
3. the depositor paid exactly `denom` and the pool received exactly `denom`;
4. no other byte from the input region up changed (only the two balances and the pool's data), and nothing in the
   state but memory and the stack pointer. -/
def DepositRefines (inputBound : Nat) (V : Verifier) (dep : DepositFn) : Prop :=
  ∀ (pool depositor sys : AccountView) (progId cPtr : Ptr) (s s' : SvmState) (u : Unit) (st : State),
    DepositLayout pool depositor sys cPtr →
    SystemTransferSpec s.cpiHandler →
    Decodes s pool st →
    dep pool depositor sys progId cPtr s = .ok u s' →
    let c := word s.mem cPtr
    (key s (pool + ABI.accOwnerOffset) = key s progId ∧
      (s.readU64 (pool + ABI.accDataLenOffset)).toNat = poolDataLen ∧
      key s (sys + ABI.accKeyOffset) = (0, 0, 0, 0) ∧
      c < inputBound ∧ c ≠ 0 ∧ c ∉ st.commitments) ∧
    (∃ st', step poolCfg V st (.deposit c) = some st' ∧ Decodes s' pool st') ∧
    (denom ≤ (bal s depositor).toNat ∧
      (bal s' depositor).toNat = (bal s depositor).toNat - denom ∧
      (bal s' pool).toNat = (bal s pool).toNat + denom) ∧
    (∀ x : UInt64, inputStart.toNat ≤ x.toNat →
      Off x (pool + ABI.accLamportsOffset) 8 → Off x (depositor + ABI.accLamportsOffset) 8 →
      Off x (pool + ABI.accDataOffset) poolDataLen → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem, stackSp := s.stackSp } = s

/-- **R for withdraw.** For every verifier routine meeting A3: if withdraw succeeds on a pool that decodes to `st`
(accounts laid out as the loader lays them out), then, with `i` the decoded instruction (the nullifier's bytes, the
recipient's key and the decoded proof):
1. the program's checks held: the pool is owned by this program and has 528 data bytes;
2. the model's `step` on `i` succeeds (so: nullifier unused, fewer withdrawals than deposits, proof accepted for
   exactly these commitments, nullifier and recipient), and the pool in `s'` decodes to its result;
3. the pool paid exactly `denom` and the recipient received exactly `denom`;
4. no other byte from the input region up changed, and nothing in the state but memory and the stack pointer. -/
def WithdrawRefines (V : Verifier) (decProof : ByteArray → V.Proof) (wd : WithdrawFn) : Prop :=
  ∀ (vr : VerifyFn), VerifierRoutineSpec V decProof vr →
  ∀ (pool recipient : AccountView) (progId nfPtr proofPtr : Ptr) (s s' : SvmState) (u : Unit) (st : State),
    WithdrawLayout pool recipient nfPtr proofPtr →
    Decodes s pool st →
    wd vr pool recipient progId nfPtr proofPtr s = .ok u s' →
    let i : Instr V := .withdraw (word s.mem nfPtr) (word s.mem (recipient + ABI.accKeyOffset))
      (decProof (bytesAt s.mem proofPtr proofLen))
    (key s (pool + ABI.accOwnerOffset) = key s progId ∧
      (s.readU64 (pool + ABI.accDataLenOffset)).toNat = poolDataLen) ∧
    (∃ st', step poolCfg V st i = some st' ∧ Decodes s' pool st') ∧
    (denom ≤ (bal s pool).toNat ∧
      (bal s' pool).toNat = (bal s pool).toNat - denom ∧
      (bal s' recipient).toNat = (bal s recipient).toNat + denom) ∧
    (∀ x : UInt64, inputStart.toNat ≤ x.toNat →
      Off x (pool + ABI.accLamportsOffset) 8 → Off x (recipient + ABI.accLamportsOffset) 8 →
      Off x (pool + ABI.accDataOffset) poolDataLen → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem, stackSp := s.stackSp } = s

/-- **R**: both handlers refine the model, for the verifier `V` (with proofs decoded by `decProof`) and the
canonical bound `inputBound` (for the deployed program: `blsR`). -/
def Refines (inputBound : Nat) (V : Verifier) (decProof : ByteArray → V.Proof) (dep : DepositFn) (wd : WithdrawFn) :
    Prop :=
  DepositRefines inputBound V dep ∧ WithdrawRefines V decProof wd

end PoolProgram
