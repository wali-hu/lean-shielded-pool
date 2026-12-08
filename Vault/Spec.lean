import Kit

/-!
# Phase 3 vault: frozen statements

The vault program (written in Phase 3) has two instructions:

* `init`: accounts 0 vault (writable, owned by this program, 32 zero bytes of data) and 1 owner (signer).
  Writes the owner's key into the vault's 32 data bytes. Refused if the data is not all zero (no re-init).
* `withdraw amt`: accounts 0 vault (owned by this program) and 1 owner (signer, key equal to the key stored in
  the vault). Moves `amt` lamports from vault to owner.

Deposits are plain System transfers to the vault account; no vault code runs for them.

The statements take the handler as an argument, so they apply both to the real handler and to the buggy ones.
-/

namespace VaultSpec

open LeanSVM Kit

/-- The withdraw handler's shape: vault, owner, this program's id, amount. -/
abbrev WithdrawFn := AccountView → AccountView → Ptr → UInt64 → SolanaM Unit

/-- The init handler's shape: vault, owner, this program's id. -/
abbrev InitFn := AccountView → AccountView → Ptr → SolanaM Unit

/-- **V1. Funds conserved by withdraw.** When it succeeds (and the two balances are separate places in memory),
the owner gains exactly `amt`, the two balances still add up to what they did, and no other byte of memory
and nothing else in the state changed. -/
def FundsConserved (w : WithdrawFn) : Prop :=
  ∀ (vault owner : AccountView) (progId : Ptr) (amt : UInt64) (s s' : SvmState) (u : Unit),
    Apart (vault + ABI.accLamportsOffset) (owner + ABI.accLamportsOffset) →
    w vault owner progId amt s = .ok u s' →
    (bal s' owner).toNat = (bal s owner).toNat + amt.toNat ∧
    (bal s' vault).toNat + (bal s' owner).toNat = (bal s vault).toNat + (bal s owner).toNat ∧
    (∀ x, Outside x (vault + ABI.accLamportsOffset) → Outside x (owner + ABI.accLamportsOffset) →
      s'.mem x = s.mem x) ∧
    { s' with mem := s.mem } = s

/-- **V2. Init touches no lamports.** When it succeeds, it wrote only the vault's 32 data bytes, so no
balance (and nothing else) changed. -/
def InitWritesOnlyOwnerField (i : InitFn) : Prop :=
  ∀ (vault owner : AccountView) (progId : Ptr) (s s' : SvmState) (u : Unit),
    vault + ABI.accDataOffset ≤ 0xFFFFFFFFFFFFFFDF →
    i vault owner progId s = .ok u s' →
    (∀ x, Outside32 x (vault + ABI.accDataOffset) → s'.mem x = s.mem x) ∧
    { s' with mem := s.mem } = s

/-- **V3. Only the owner can withdraw.** When withdraw succeeds, then, in the state it started from, the owner
account signed, the vault's 32 data bytes equal the owner account's key, and the vault is owned by this program. -/
def OwnerAuthorized (w : WithdrawFn) : Prop :=
  ∀ (vault owner : AccountView) (progId : Ptr) (amt : UInt64) (s s' : SvmState) (u : Unit),
    w vault owner progId amt s = .ok u s' →
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    key s (vault + ABI.accDataOffset) = key s (owner + ABI.accKeyOffset) ∧
    key s (vault + ABI.accOwnerOffset) = key s progId

/-! ## Non-vacuity obligations (instantiated in Phase 3 with the real and the buggy handlers) -/

/-- V1 (a): a run where withdraw succeeds and moves a positive amount, with separate balances. -/
def NV_V1a (w : WithdrawFn) : Prop :=
  ∃ (vault owner : AccountView) (progId : Ptr) (amt : UInt64) (s s' : SvmState) (u : Unit),
    Apart (vault + ABI.accLamportsOffset) (owner + ABI.accLamportsOffset) ∧
    w vault owner progId amt s = .ok u s' ∧ 0 < amt.toNat

/-- V2 (a): a run where init succeeds. -/
def NV_V2a (i : InitFn) : Prop :=
  ∃ (vault owner : AccountView) (progId : Ptr) (s s' : SvmState) (u : Unit),
    vault + ABI.accDataOffset ≤ 0xFFFFFFFFFFFFFFDF ∧ i vault owner progId s = .ok u s'

/-- V3 (a): a run where withdraw succeeds (so V3's conclusion is about a real withdrawal). -/
def NV_V3a (w : WithdrawFn) : Prop :=
  ∃ (vault owner : AccountView) (progId : Ptr) (amt : UInt64) (s s' : SvmState) (u : Unit),
    w vault owner progId amt s = .ok u s' ∧ 0 < amt.toNat

-- (b) obligations, proven in Phase 3 once the buggy handlers exist:
-- V1 (b): `¬ FundsConserved Buggy.withdrawCreditOnly` (credits the owner, forgets to debit the vault).
-- V2 (b): `¬ InitWritesOnlyOwnerField Buggy.initOverrun` (writes 40 bytes instead of 32).
-- V3 (b): `¬ OwnerAuthorized Buggy.withdrawNoOwnerCheck` (never compares the vault's stored key with the signer).

end VaultSpec
