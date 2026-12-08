import Spec.Auto
import Proof.Built.vault
import Vault.Program

/-! vault: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem vault_loop_24 : SkipLoopAt Built.vaultIs 24 37 2 5 3 := by simp [SkipLoopAt]
theorem vault_key_74 : KeyEqAt Built.vaultIs 74 6 7 8 7 6 1 5 0x30 0x0 := by simp [KeyEqAt]
theorem vault_keyr_74 : KeyRegs 6 7 8 7 6 1 5 := by decide
theorem vault_key_103 : KeyEqAt Built.vaultIs 103 6 7 8 7 6 4 1 0x8 0x60 := by simp [KeyEqAt]
theorem vault_keyr_103 : KeyRegs 6 7 8 7 6 4 1 := by decide
theorem vault_key_151 : KeyEqAt Built.vaultIs 151 2 3 6 3 2 1 5 0x30 0x0 := by simp [KeyEqAt]
theorem vault_keyr_151 : KeyRegs 2 3 6 3 2 1 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem vault_refines : Refines Built.vault Vault.entrypoint := by
  refine_auto vault Vault [vault_loop_24, vault_key_74, vault_key_103, vault_key_151]
    [5 => 14, 15 => 23, 26 => 34]

end Spec.Auto
