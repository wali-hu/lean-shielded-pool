import Vault.Spec
import Vault.Program
import Vault.Buggy

/-!
# V1–V3 for the real vault handlers, and their non-vacuity

* V1–V3: `withdraw_funds_conserved`, `init_writes_only_owner_field`, `withdraw_owner_authorized`.
* (a) witnesses: `nv_v1a`, `nv_v2a`, `nv_v3a`, on concrete memory images.
* (b) the buggy handlers make each property false: `not_v1_creditOnly`, `not_v2_initOverrun`,
  `not_v3_noOwnerCheck`; and the real handlers refuse the states the buggy ones accept.
-/

namespace Vault

open LeanSVM Kit VaultSpec

/-! ## The real handlers -/

/-- Withdraw's checks are read-only and record who signed, the stored key and the vault's owner; what is left is
exactly Kit's `moveLamports`. -/
theorem withdraw_checks {vault owner : AccountView} {progId : Ptr} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (h : withdraw vault owner progId amt s = .ok u s') :
    s.readU8 (owner + 1) ≠ 0 ∧ key s (owner + 8) = key s vault.dataPtr ∧ key s (vault + 40) = key s progId ∧
    moveLamports vault owner amt s = .ok u s' := by
  unfold withdraw at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
  exact ⟨hsig, hkey, hown, h⟩

/-- **V1** for the real withdraw. -/
theorem withdraw_funds_conserved : FundsConserved withdraw := by
  intro vault owner progId amt s s' u hap h
  obtain ⟨-, -, -, hm⟩ := withdraw_checks h
  obtain ⟨-, -, h3, h4, h5, h6⟩ := moveLamports_ok hap hm
  exact ⟨h3, h4, h5, h6⟩

/-- **V3** for the real withdraw. -/
theorem withdraw_owner_authorized : OwnerAuthorized withdraw := by
  intro vault owner progId amt s s' u h
  obtain ⟨h1, h2, h3, -⟩ := withdraw_checks h
  exact ⟨h1, h2.symm, h3⟩

/-- **V2** for the real init: its checks are read-only, and what is left is Kit's `copyKey` of the owner's key
into the vault's data. -/
theorem init_writes_only_owner_field : InitWritesOnlyOwnerField init := by
  intro vault owner progId s s' u hb h
  unfold init at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  simp only [loadU64, storeU64, UInt64.add_zero] at h
  exact (copyKey_ok hb h).2

/-! ## Non-vacuity

Concrete memory images, laid out as the runtime lays out the input: the vault is the first account
(`0x400000008`) with 32 data bytes, so the owner's account starts 10368 bytes later. Every byte not listed is
`0x01`: both accounts signed and are writable, every key is `0x0101…01` (so the vault's owner field equals the
program id, and, in `sPaid`, its stored key equals the owner's key). -/

/-- Every byte is `fill`, except the little-endian u64 fields listed. -/
def image (fill : UInt8) (fields : List (Ptr × UInt64)) : SvmState :=
  { mem := fun x => match fields.find? (fun f => f.1 ≤ x && x < f.1 + 8) with
      | some (a, v) => (v >>> (8 * (x - a))).toUInt8
      | none => fill }

def vaultAcc : AccountView := 0x400000008
def ownerAcc : AccountView := 0x400000008 + 10368
def progKey : Ptr := 0x400000008 + 2 * 10368

/-- A vault holding 1 SOL whose stored key is the owner's, and an owner holding 5 SOL. -/
def sPaid : SvmState := image 1
  [(vaultAcc + 72, 1_000_000_000), (vaultAcc + 80, 32), (ownerAcc + 72, 5_000_000_000)]

/-- A fresh vault: 32 zero data bytes (and the zero realloc padding after them). -/
def sFresh : SvmState := image 1
  [(vaultAcc + 72, 1_000_000_000), (vaultAcc + 80, 32), (vaultAcc + 88, 0), (vaultAcc + 96, 0),
   (vaultAcc + 104, 0), (vaultAcc + 112, 0), (vaultAcc + 120, 0), (ownerAcc + 72, 5_000_000_000)]

/-- 0.1 SOL. -/
def amt0 : UInt64 := 100_000_000

theorem apart0 : Apart (vaultAcc + ABI.accLamportsOffset) (ownerAcc + ABI.accLamportsOffset) := by
  unfold Apart; decide

/-- `p` of the final state of a successful run, `false` for a failed one: a `Bool` the kernel evaluates on the
concrete images. -/
def okWith (p : SvmState → Bool) : SvmStep Unit → Bool
  | .ok _ s' => p s'
  | .err _ _ => false

theorem okWith_ok {p : SvmState → Bool} {r : SvmStep Unit} (h : okWith p r = true) :
    ∃ u s', r = .ok u s' ∧ p s' = true := by
  cases r with
  | ok u s' => exact ⟨u, s', rfl, h⟩
  | err _ _ => cases h

/-- (a) witnesses: withdrawing 0.1 SOL from `sPaid` succeeds, and so does init on `sFresh`. -/
theorem nv_v1a : NV_V1a withdraw := by
  obtain ⟨u, s', h, -⟩ := okWith_ok (p := fun _ => true)
    (r := withdraw vaultAcc ownerAcc progKey amt0 sPaid) (by decide +kernel)
  exact ⟨_, _, _, _, _, s', u, apart0, h, by decide⟩

theorem nv_v3a : NV_V3a withdraw := by
  obtain ⟨u, s', h, -⟩ := okWith_ok (p := fun _ => true)
    (r := withdraw vaultAcc ownerAcc progKey amt0 sPaid) (by decide +kernel)
  exact ⟨_, _, _, _, _, s', u, h, by decide⟩

theorem nv_v2a : NV_V2a init := by
  obtain ⟨u, s', h, -⟩ := okWith_ok (p := fun _ => true)
    (r := init vaultAcc ownerAcc progKey sFresh) (by decide +kernel)
  exact ⟨_, _, _, _, s', u, by decide, h⟩

/-- (b) V1 is false for `withdrawCreditOnly`: on `sPaid` it succeeds and the two balances grow by 0.1 SOL. -/
theorem not_v1_creditOnly : ¬ FundsConserved Buggy.withdrawCreditOnly := by
  intro hV
  obtain ⟨u, s', h, hp⟩ := okWith_ok
    (p := fun s' => (bal s' vaultAcc).toNat + (bal s' ownerAcc).toNat !=
      (bal sPaid vaultAcc).toNat + (bal sPaid ownerAcc).toNat)
    (r := Buggy.withdrawCreditOnly vaultAcc ownerAcc progKey amt0 sPaid) (by decide +kernel)
  have := (hV _ _ _ _ _ _ _ apart0 h).2.1
  simp [this] at hp

/-- (b) V2 is false for `initOverrun`: on `sFresh` it succeeds and changes the byte just past the 32 data bytes. -/
theorem not_v2_initOverrun : ¬ InitWritesOnlyOwnerField Buggy.initOverrun := by
  intro hV
  obtain ⟨u, s', h, hp⟩ := okWith_ok
    (p := fun s' => s'.mem (vaultAcc + 120) != sFresh.mem (vaultAcc + 120))
    (r := Buggy.initOverrun vaultAcc ownerAcc progKey sFresh) (by decide +kernel)
  have := (hV _ _ _ _ _ _ (by decide) h).1 (vaultAcc + 120) (by unfold Outside32; decide)
  simp [this] at hp

/-- (b) V3 is false for `withdrawNoOwnerCheck`: on `sFresh` the vault stores no key (zeros), yet withdrawing to a
signer whose key is `0x0101…01` succeeds. -/
theorem not_v3_noOwnerCheck : ¬ OwnerAuthorized Buggy.withdrawNoOwnerCheck := by
  intro hV
  obtain ⟨u, s', h, -⟩ := okWith_ok (p := fun _ => true)
    (r := Buggy.withdrawNoOwnerCheck vaultAcc ownerAcc progKey amt0 sFresh) (by decide +kernel)
  exact absurd (hV _ _ _ _ _ _ _ h).2.1 (by decide +kernel)

/-- The real handlers refuse those states: withdraw on `sFresh` (the stored key is not the signer's), and init on
`sPaid` (re-init). -/
theorem withdraw_refuses_sFresh : okWith (fun _ => true) (withdraw vaultAcc ownerAcc progKey amt0 sFresh) = false := by
  decide +kernel

theorem init_refuses_sPaid : okWith (fun _ => true) (init vaultAcc ownerAcc progKey sPaid) = false := by
  decide +kernel

end Vault
