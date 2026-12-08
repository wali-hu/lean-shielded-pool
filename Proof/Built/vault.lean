import Spec.Sbpf

/-! vault.so: the build the theorems about `vault` are about (scripts/spec-gen.mjs). -/

namespace Spec.Built

def vault : Prog where
  code := #[
    0x0000000000001279, 0x0000000200d502a5, 0x00000000000013bf, 0x0000000800000307, 
    0x0000000000081471, 0x000000ff00030415, 0x00000000000014bf, 0x0000001000000407, 
    0x0000000000050005, 0x0000000000581479, 0x0000286700000407, 0xfffffff800000457, 
    0x000000000000430f, 0x00000000000034bf, 0x0000000000004371, 0x000000ff00030315, 
    0x00000000000043bf, 0x0000000800000307, 0x0000000000040005, 0x0000000000504379, 
    0x0000286700000307, 0xfffffff800000357, 0x000000000000430f, 0xfffffffe00000207, 
    0x00000000000c0215, 0x0000000000003571, 0x000000ff00030515, 0x00000000000035bf, 
    0x0000000800000507, 0x0000000000040005, 0x0000000000503579, 0x0000286700000507, 
    0xfffffff800000557, 0x000000000000350f, 0xffffffff00000207, 0x00000000000053bf, 
    0x00000000fff30005, 0x0000000000003279, 0x0000000000081571, 0x000000ff00030515, 
    0x0000000000000118, 0x0000000400000000, 0x0000000000aa0005, 0x0000000000004571, 
    0x000000ff00030515, 0x0000000000000118, 0x0000000400000000, 0x0000000000a50005, 
    0x00000000000035bf, 0x0000000800000507, 0x000000000000250f, 0x00000001005d0215, 
    0x0000000900030215, 0x0000000000000118, 0x0000000300000000, 0x00000000009d0005, 
    0x0000000000083271, 0x0000000100030215, 0x0000000000000118, 0x0000000300000000, 
    0x0000000000980005, 0x0000000000093279, 0x0000000000014671, 0x00000000008f0615, 
    0x0000000000024671, 0x0000000000030655, 0x0000000000000118, 0x0000000200000000, 
    0x0000000000900005, 0x00000000000a1671, 0x0000000000030655, 0x0000000000000118, 
    0x0000000200000000, 0x00000000008b0005, 0x0000000000301679, 0x0000000000005779, 
    0x00000001000008b7, 0x000000000001761d, 0x00000000000008b7, 0x000000000011765d, 
    0x0000000000381679, 0x0000000000085779, 0x000000000002761d, 0x00000000000008b7, 
    0x00000000000c0005, 0x0000000000401679, 0x0000000000105779, 0x000000000002761d, 
    0x00000000000008b7, 0x0000000000070005, 0x0000000000481679, 0x0000000000185779, 
    0x00000001000000b7, 0x000000000001761d, 0x00000000000000b7, 0x00000000000006bf, 
    0x00000000000068bf, 0x0000000000670815, 0x0000000000581679, 0x0000002000030615, 
    0x0000000000000118, 0x0000000400000000, 0x00000000006e0005, 0x0000000000084679, 
    0x0000000000601779, 0x00000001000008b7, 0x000000000001761d, 0x00000000000008b7, 
    0x000000000011765d, 0x0000000000104679, 0x0000000000681779, 0x000000000002761d, 
    0x00000000000008b7, 0x00000000000c0005, 0x0000000000184679, 0x0000000000701779, 
    0x000000000002761d, 0x00000000000008b7, 0x0000000000070005, 0x0000000000204679, 
    0x0000000000781779, 0x00000001000000b7, 0x000000000001761d, 0x00000000000000b7, 
    0x00000000000006bf, 0x00000000000068bf, 0x0000000000020855, 0x00000001000001b7, 
    0x0000000000540005, 0x0000000000501679, 0x00000000000b622d, 0x0000000000484779, 
    0x000000000000261f, 0x000000000000720f, 0x00000000000327bd, 0x0000000000000018, 
    0x0000001800000000, 0x0000000000000095, 0x000000000050617b, 0x000000000048247b, 
    0x00000000000000b7, 0x0000000000000095, 0x0000000000000018, 0x0000000600000000, 
    0x0000000000000095, 0x0000000000083271, 0x00000000003f0255, 0x0000000000014271, 
    0x00000000003a0215, 0x00000000000a1271, 0x0000000000350215, 0x0000000000301279, 
    0x0000000000005379, 0x00000001000006b7, 0x000000000001321d, 0x00000000000006b7, 
    0x000000000011325d, 0x0000000000381279, 0x0000000000085379, 0x000000000002321d, 
    0x00000000000006b7, 0x00000000000c0005, 0x0000000000401279, 0x0000000000105379, 
    0x000000000002321d, 0x00000000000006b7, 0x0000000000070005, 0x0000000000481279, 
    0x0000000000185379, 0x00000001000000b7, 0x000000000001321d, 0x00000000000000b7, 
    0x00000000000002bf, 0x00000000000026bf, 0x00000000001a0615, 0x0000000000581279, 
    0x0000002000030215, 0x0000000000000118, 0x0000000400000000, 0x0000000000210005, 
    0x0000000000601279, 0x0000000000681379, 0x0000000000701579, 0x0000000000781679, 
    0x000000000000324f, 0x000000000000524f, 0x000000000000624f, 0x0000000000030215, 
    0x0000000000000018, 0x0000000900000000, 0x0000000000000095, 0x0000000000084279, 
    0x0000000000104379, 0x0000000000184579, 0x0000000000204479, 0x000000000060217b, 
    0x000000000068317b, 0x000000000070517b, 0x000000000078417b, 0x00000000000000b7, 
    0x0000000000000095, 0x0000000000000018, 0x0000001200000000, 0x0000000000000095, 
    0x0000000000000018, 0x0000000200000000, 0x0000000000000095, 0x0000000000000018, 
    0x0000000800000000, 0x0000000000000095, 0x0000000000000018, 0x0000000300000000, 
    0x0000000000000095, 0x00000000000010bf, 0x0000000000000095, 0x0000000000000018, 
    0x0000000b00000000, 0x0000000000000095]
  ro := ⟨#[]⟩
  entry := 0

@[simp] theorem vault_entry : vault.entry = 0 := rfl

/-- The decoded instructions. -/
def vaultIs : Array Insn := #[
    .load 8 2 1 0x0,
    .jmp true 0xa0 2 (.imm 0x2) 215,
    .alu true 0xb0 3 (.reg 1),
    .alu true 0x0 3 (.imm 0x8),
    .load 1 4 1 0x8,
    .jmp true 0x10 4 (.imm 0xff) 9,
    .alu true 0xb0 4 (.reg 1),
    .alu true 0x0 4 (.imm 0x10),
    .ja 14,
    .load 8 4 1 0x58,
    .alu true 0x0 4 (.imm 0x2867),
    .alu true 0x50 4 (.imm 0xfffffffffffffff8),
    .alu true 0x0 3 (.reg 4),
    .alu true 0xb0 4 (.reg 3),
    .load 1 3 4 0x0,
    .jmp true 0x10 3 (.imm 0xff) 19,
    .alu true 0xb0 3 (.reg 4),
    .alu true 0x0 3 (.imm 0x8),
    .ja 23,
    .load 8 3 4 0x50,
    .alu true 0x0 3 (.imm 0x2867),
    .alu true 0x50 3 (.imm 0xfffffffffffffff8),
    .alu true 0x0 3 (.reg 4),
    .alu true 0x0 2 (.imm 0xfffffffffffffffe),
    .jmp true 0x10 2 (.imm 0x0) 37,
    .load 1 5 3 0x0,
    .jmp true 0x10 5 (.imm 0xff) 30,
    .alu true 0xb0 5 (.reg 3),
    .alu true 0x0 5 (.imm 0x8),
    .ja 34,
    .load 8 5 3 0x50,
    .alu true 0x0 5 (.imm 0x2867),
    .alu true 0x50 5 (.imm 0xfffffffffffffff8),
    .alu true 0x0 5 (.reg 3),
    .alu true 0x0 2 (.imm 0xffffffffffffffff),
    .alu true 0xb0 3 (.reg 5),
    .ja 24,
    .load 8 2 3 0x0,
    .load 1 5 1 0x8,
    .jmp true 0x10 5 (.imm 0xff) 43,
    .lddw 1 0x400000000,
    .bad,
    .ja 213,
    .load 1 5 4 0x0,
    .jmp true 0x10 5 (.imm 0xff) 48,
    .lddw 1 0x400000000,
    .bad,
    .ja 213,
    .alu true 0xb0 5 (.reg 3),
    .alu true 0x0 5 (.imm 0x8),
    .alu true 0x0 5 (.reg 2),
    .jmp true 0x10 2 (.imm 0x1) 145,
    .jmp true 0x10 2 (.imm 0x9) 56,
    .lddw 1 0x300000000,
    .bad,
    .ja 213,
    .load 1 2 3 0x8,
    .jmp true 0x10 2 (.imm 0x1) 61,
    .lddw 1 0x300000000,
    .bad,
    .ja 213,
    .load 8 2 3 0x9,
    .load 1 6 4 0x1,
    .jmp true 0x10 6 (.imm 0x0) 207,
    .load 1 6 4 0x2,
    .jmp true 0x50 6 (.imm 0x0) 69,
    .lddw 1 0x200000000,
    .bad,
    .ja 213,
    .load 1 6 1 0xa,
    .jmp true 0x50 6 (.imm 0x0) 74,
    .lddw 1 0x200000000,
    .bad,
    .ja 213,
    .load 8 6 1 0x30,
    .load 8 7 5 0x0,
    .alu true 0xb0 8 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 79,
    .alu true 0xb0 8 (.imm 0x0),
    .jmp true 0x50 6 (.reg 7) 97,
    .load 8 6 1 0x38,
    .load 8 7 5 0x8,
    .jmp true 0x10 6 (.reg 7) 85,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 97,
    .load 8 6 1 0x40,
    .load 8 7 5 0x10,
    .jmp true 0x10 6 (.reg 7) 90,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 97,
    .load 8 6 1 0x48,
    .load 8 7 5 0x18,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 95,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 6 (.reg 0),
    .alu true 0xb0 8 (.reg 6),
    .jmp true 0x10 8 (.imm 0x0) 201,
    .load 8 6 1 0x58,
    .jmp true 0x10 6 (.imm 0x20) 103,
    .lddw 1 0x400000000,
    .bad,
    .ja 213,
    .load 8 6 4 0x8,
    .load 8 7 1 0x60,
    .alu true 0xb0 8 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 108,
    .alu true 0xb0 8 (.imm 0x0),
    .jmp true 0x50 6 (.reg 7) 126,
    .load 8 6 4 0x10,
    .load 8 7 1 0x68,
    .jmp true 0x10 6 (.reg 7) 114,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 126,
    .load 8 6 4 0x18,
    .load 8 7 1 0x70,
    .jmp true 0x10 6 (.reg 7) 119,
    .alu true 0xb0 8 (.imm 0x0),
    .ja 126,
    .load 8 6 4 0x20,
    .load 8 7 1 0x78,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 6 (.reg 7) 124,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 6 (.reg 0),
    .alu true 0xb0 8 (.reg 6),
    .jmp true 0x50 8 (.imm 0x0) 129,
    .alu true 0xb0 1 (.imm 0x1),
    .ja 213,
    .load 8 6 1 0x50,
    .jmp true 0x20 2 (.reg 6) 142,
    .load 8 7 4 0x48,
    .alu true 0x10 6 (.reg 2),
    .alu true 0x0 2 (.reg 7),
    .jmp true 0xb0 7 (.reg 2) 138,
    .lddw 0 0x1800000000,
    .bad,
    .exit,
    .store 8 1 (.reg 6) 0x50,
    .store 8 4 (.reg 2) 0x48,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x600000000,
    .bad,
    .exit,
    .load 1 2 3 0x8,
    .jmp true 0x50 2 (.imm 0x0) 210,
    .load 1 2 4 0x1,
    .jmp true 0x10 2 (.imm 0x0) 207,
    .load 1 2 1 0xa,
    .jmp true 0x10 2 (.imm 0x0) 204,
    .load 8 2 1 0x30,
    .load 8 3 5 0x0,
    .alu true 0xb0 6 (.imm 0x1),
    .jmp true 0x10 2 (.reg 3) 156,
    .alu true 0xb0 6 (.imm 0x0),
    .jmp true 0x50 2 (.reg 3) 174,
    .load 8 2 1 0x38,
    .load 8 3 5 0x8,
    .jmp true 0x10 2 (.reg 3) 162,
    .alu true 0xb0 6 (.imm 0x0),
    .ja 174,
    .load 8 2 1 0x40,
    .load 8 3 5 0x10,
    .jmp true 0x10 2 (.reg 3) 167,
    .alu true 0xb0 6 (.imm 0x0),
    .ja 174,
    .load 8 2 1 0x48,
    .load 8 3 5 0x18,
    .alu true 0xb0 0 (.imm 0x1),
    .jmp true 0x10 2 (.reg 3) 172,
    .alu true 0xb0 0 (.imm 0x0),
    .alu true 0xb0 2 (.reg 0),
    .alu true 0xb0 6 (.reg 2),
    .jmp true 0x10 6 (.imm 0x0) 201,
    .load 8 2 1 0x58,
    .jmp true 0x10 2 (.imm 0x20) 180,
    .lddw 1 0x400000000,
    .bad,
    .ja 213,
    .load 8 2 1 0x60,
    .load 8 3 1 0x68,
    .load 8 5 1 0x70,
    .load 8 6 1 0x78,
    .alu true 0x40 2 (.reg 3),
    .alu true 0x40 2 (.reg 5),
    .alu true 0x40 2 (.reg 6),
    .jmp true 0x10 2 (.imm 0x0) 191,
    .lddw 0 0x900000000,
    .bad,
    .exit,
    .load 8 2 4 0x8,
    .load 8 3 4 0x10,
    .load 8 5 4 0x18,
    .load 8 4 4 0x20,
    .store 8 1 (.reg 2) 0x60,
    .store 8 1 (.reg 3) 0x68,
    .store 8 1 (.reg 5) 0x70,
    .store 8 1 (.reg 4) 0x78,
    .alu true 0xb0 0 (.imm 0x0),
    .exit,
    .lddw 0 0x1200000000,
    .bad,
    .exit,
    .lddw 0 0x200000000,
    .bad,
    .exit,
    .lddw 0 0x800000000,
    .bad,
    .exit,
    .lddw 0 0x300000000,
    .bad,
    .exit,
    .alu true 0xb0 0 (.reg 1),
    .exit,
    .lddw 0 0xb00000000,
    .bad,
    .exit]

/-- The words decode to them (checked by evaluation). -/
theorem vault_insns : vault.insns = vaultIs := by decide +kernel

/-! Each instruction, for `simp` to find by its index. -/
@[simp high] theorem vaultIs_0 : vaultIs.getD 0 .bad = .load 8 2 1 0x0 := by decide +kernel
@[simp high] theorem vaultIs_1 : vaultIs.getD 1 .bad = .jmp true 0xa0 2 (.imm 0x2) 215 := by decide +kernel
@[simp high] theorem vaultIs_2 : vaultIs.getD 2 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_3 : vaultIs.getD 3 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_4 : vaultIs.getD 4 .bad = .load 1 4 1 0x8 := by decide +kernel
@[simp high] theorem vaultIs_5 : vaultIs.getD 5 .bad = .jmp true 0x10 4 (.imm 0xff) 9 := by decide +kernel
@[simp high] theorem vaultIs_6 : vaultIs.getD 6 .bad = .alu true 0xb0 4 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_7 : vaultIs.getD 7 .bad = .alu true 0x0 4 (.imm 0x10) := by decide +kernel
@[simp high] theorem vaultIs_8 : vaultIs.getD 8 .bad = .ja 14 := by decide +kernel
@[simp high] theorem vaultIs_9 : vaultIs.getD 9 .bad = .load 8 4 1 0x58 := by decide +kernel
@[simp high] theorem vaultIs_10 : vaultIs.getD 10 .bad = .alu true 0x0 4 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_11 : vaultIs.getD 11 .bad = .alu true 0x50 4 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_12 : vaultIs.getD 12 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem vaultIs_13 : vaultIs.getD 13 .bad = .alu true 0xb0 4 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_14 : vaultIs.getD 14 .bad = .load 1 3 4 0x0 := by decide +kernel
@[simp high] theorem vaultIs_15 : vaultIs.getD 15 .bad = .jmp true 0x10 3 (.imm 0xff) 19 := by decide +kernel
@[simp high] theorem vaultIs_16 : vaultIs.getD 16 .bad = .alu true 0xb0 3 (.reg 4) := by decide +kernel
@[simp high] theorem vaultIs_17 : vaultIs.getD 17 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_18 : vaultIs.getD 18 .bad = .ja 23 := by decide +kernel
@[simp high] theorem vaultIs_19 : vaultIs.getD 19 .bad = .load 8 3 4 0x50 := by decide +kernel
@[simp high] theorem vaultIs_20 : vaultIs.getD 20 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_21 : vaultIs.getD 21 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_22 : vaultIs.getD 22 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem vaultIs_23 : vaultIs.getD 23 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffffe) := by decide +kernel
@[simp high] theorem vaultIs_24 : vaultIs.getD 24 .bad = .jmp true 0x10 2 (.imm 0x0) 37 := by decide +kernel
@[simp high] theorem vaultIs_25 : vaultIs.getD 25 .bad = .load 1 5 3 0x0 := by decide +kernel
@[simp high] theorem vaultIs_26 : vaultIs.getD 26 .bad = .jmp true 0x10 5 (.imm 0xff) 30 := by decide +kernel
@[simp high] theorem vaultIs_27 : vaultIs.getD 27 .bad = .alu true 0xb0 5 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_28 : vaultIs.getD 28 .bad = .alu true 0x0 5 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_29 : vaultIs.getD 29 .bad = .ja 34 := by decide +kernel
@[simp high] theorem vaultIs_30 : vaultIs.getD 30 .bad = .load 8 5 3 0x50 := by decide +kernel
@[simp high] theorem vaultIs_31 : vaultIs.getD 31 .bad = .alu true 0x0 5 (.imm 0x2867) := by decide +kernel
@[simp high] theorem vaultIs_32 : vaultIs.getD 32 .bad = .alu true 0x50 5 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem vaultIs_33 : vaultIs.getD 33 .bad = .alu true 0x0 5 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_34 : vaultIs.getD 34 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem vaultIs_35 : vaultIs.getD 35 .bad = .alu true 0xb0 3 (.reg 5) := by decide +kernel
@[simp high] theorem vaultIs_36 : vaultIs.getD 36 .bad = .ja 24 := by decide +kernel
@[simp high] theorem vaultIs_37 : vaultIs.getD 37 .bad = .load 8 2 3 0x0 := by decide +kernel
@[simp high] theorem vaultIs_38 : vaultIs.getD 38 .bad = .load 1 5 1 0x8 := by decide +kernel
@[simp high] theorem vaultIs_39 : vaultIs.getD 39 .bad = .jmp true 0x10 5 (.imm 0xff) 43 := by decide +kernel
@[simp high] theorem vaultIs_40 : vaultIs.getD 40 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_41 : vaultIs.getD 41 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_42 : vaultIs.getD 42 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_43 : vaultIs.getD 43 .bad = .load 1 5 4 0x0 := by decide +kernel
@[simp high] theorem vaultIs_44 : vaultIs.getD 44 .bad = .jmp true 0x10 5 (.imm 0xff) 48 := by decide +kernel
@[simp high] theorem vaultIs_45 : vaultIs.getD 45 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_46 : vaultIs.getD 46 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_47 : vaultIs.getD 47 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_48 : vaultIs.getD 48 .bad = .alu true 0xb0 5 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_49 : vaultIs.getD 49 .bad = .alu true 0x0 5 (.imm 0x8) := by decide +kernel
@[simp high] theorem vaultIs_50 : vaultIs.getD 50 .bad = .alu true 0x0 5 (.reg 2) := by decide +kernel
@[simp high] theorem vaultIs_51 : vaultIs.getD 51 .bad = .jmp true 0x10 2 (.imm 0x1) 145 := by decide +kernel
@[simp high] theorem vaultIs_52 : vaultIs.getD 52 .bad = .jmp true 0x10 2 (.imm 0x9) 56 := by decide +kernel
@[simp high] theorem vaultIs_53 : vaultIs.getD 53 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem vaultIs_54 : vaultIs.getD 54 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_55 : vaultIs.getD 55 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_56 : vaultIs.getD 56 .bad = .load 1 2 3 0x8 := by decide +kernel
@[simp high] theorem vaultIs_57 : vaultIs.getD 57 .bad = .jmp true 0x10 2 (.imm 0x1) 61 := by decide +kernel
@[simp high] theorem vaultIs_58 : vaultIs.getD 58 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem vaultIs_59 : vaultIs.getD 59 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_60 : vaultIs.getD 60 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_61 : vaultIs.getD 61 .bad = .load 8 2 3 0x9 := by decide +kernel
@[simp high] theorem vaultIs_62 : vaultIs.getD 62 .bad = .load 1 6 4 0x1 := by decide +kernel
@[simp high] theorem vaultIs_63 : vaultIs.getD 63 .bad = .jmp true 0x10 6 (.imm 0x0) 207 := by decide +kernel
@[simp high] theorem vaultIs_64 : vaultIs.getD 64 .bad = .load 1 6 4 0x2 := by decide +kernel
@[simp high] theorem vaultIs_65 : vaultIs.getD 65 .bad = .jmp true 0x50 6 (.imm 0x0) 69 := by decide +kernel
@[simp high] theorem vaultIs_66 : vaultIs.getD 66 .bad = .lddw 1 0x200000000 := by decide +kernel
@[simp high] theorem vaultIs_67 : vaultIs.getD 67 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_68 : vaultIs.getD 68 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_69 : vaultIs.getD 69 .bad = .load 1 6 1 0xa := by decide +kernel
@[simp high] theorem vaultIs_70 : vaultIs.getD 70 .bad = .jmp true 0x50 6 (.imm 0x0) 74 := by decide +kernel
@[simp high] theorem vaultIs_71 : vaultIs.getD 71 .bad = .lddw 1 0x200000000 := by decide +kernel
@[simp high] theorem vaultIs_72 : vaultIs.getD 72 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_73 : vaultIs.getD 73 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_74 : vaultIs.getD 74 .bad = .load 8 6 1 0x30 := by decide +kernel
@[simp high] theorem vaultIs_75 : vaultIs.getD 75 .bad = .load 8 7 5 0x0 := by decide +kernel
@[simp high] theorem vaultIs_76 : vaultIs.getD 76 .bad = .alu true 0xb0 8 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_77 : vaultIs.getD 77 .bad = .jmp true 0x10 6 (.reg 7) 79 := by decide +kernel
@[simp high] theorem vaultIs_78 : vaultIs.getD 78 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_79 : vaultIs.getD 79 .bad = .jmp true 0x50 6 (.reg 7) 97 := by decide +kernel
@[simp high] theorem vaultIs_80 : vaultIs.getD 80 .bad = .load 8 6 1 0x38 := by decide +kernel
@[simp high] theorem vaultIs_81 : vaultIs.getD 81 .bad = .load 8 7 5 0x8 := by decide +kernel
@[simp high] theorem vaultIs_82 : vaultIs.getD 82 .bad = .jmp true 0x10 6 (.reg 7) 85 := by decide +kernel
@[simp high] theorem vaultIs_83 : vaultIs.getD 83 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_84 : vaultIs.getD 84 .bad = .ja 97 := by decide +kernel
@[simp high] theorem vaultIs_85 : vaultIs.getD 85 .bad = .load 8 6 1 0x40 := by decide +kernel
@[simp high] theorem vaultIs_86 : vaultIs.getD 86 .bad = .load 8 7 5 0x10 := by decide +kernel
@[simp high] theorem vaultIs_87 : vaultIs.getD 87 .bad = .jmp true 0x10 6 (.reg 7) 90 := by decide +kernel
@[simp high] theorem vaultIs_88 : vaultIs.getD 88 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_89 : vaultIs.getD 89 .bad = .ja 97 := by decide +kernel
@[simp high] theorem vaultIs_90 : vaultIs.getD 90 .bad = .load 8 6 1 0x48 := by decide +kernel
@[simp high] theorem vaultIs_91 : vaultIs.getD 91 .bad = .load 8 7 5 0x18 := by decide +kernel
@[simp high] theorem vaultIs_92 : vaultIs.getD 92 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_93 : vaultIs.getD 93 .bad = .jmp true 0x10 6 (.reg 7) 95 := by decide +kernel
@[simp high] theorem vaultIs_94 : vaultIs.getD 94 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_95 : vaultIs.getD 95 .bad = .alu true 0xb0 6 (.reg 0) := by decide +kernel
@[simp high] theorem vaultIs_96 : vaultIs.getD 96 .bad = .alu true 0xb0 8 (.reg 6) := by decide +kernel
@[simp high] theorem vaultIs_97 : vaultIs.getD 97 .bad = .jmp true 0x10 8 (.imm 0x0) 201 := by decide +kernel
@[simp high] theorem vaultIs_98 : vaultIs.getD 98 .bad = .load 8 6 1 0x58 := by decide +kernel
@[simp high] theorem vaultIs_99 : vaultIs.getD 99 .bad = .jmp true 0x10 6 (.imm 0x20) 103 := by decide +kernel
@[simp high] theorem vaultIs_100 : vaultIs.getD 100 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_101 : vaultIs.getD 101 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_102 : vaultIs.getD 102 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_103 : vaultIs.getD 103 .bad = .load 8 6 4 0x8 := by decide +kernel
@[simp high] theorem vaultIs_104 : vaultIs.getD 104 .bad = .load 8 7 1 0x60 := by decide +kernel
@[simp high] theorem vaultIs_105 : vaultIs.getD 105 .bad = .alu true 0xb0 8 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_106 : vaultIs.getD 106 .bad = .jmp true 0x10 6 (.reg 7) 108 := by decide +kernel
@[simp high] theorem vaultIs_107 : vaultIs.getD 107 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_108 : vaultIs.getD 108 .bad = .jmp true 0x50 6 (.reg 7) 126 := by decide +kernel
@[simp high] theorem vaultIs_109 : vaultIs.getD 109 .bad = .load 8 6 4 0x10 := by decide +kernel
@[simp high] theorem vaultIs_110 : vaultIs.getD 110 .bad = .load 8 7 1 0x68 := by decide +kernel
@[simp high] theorem vaultIs_111 : vaultIs.getD 111 .bad = .jmp true 0x10 6 (.reg 7) 114 := by decide +kernel
@[simp high] theorem vaultIs_112 : vaultIs.getD 112 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_113 : vaultIs.getD 113 .bad = .ja 126 := by decide +kernel
@[simp high] theorem vaultIs_114 : vaultIs.getD 114 .bad = .load 8 6 4 0x18 := by decide +kernel
@[simp high] theorem vaultIs_115 : vaultIs.getD 115 .bad = .load 8 7 1 0x70 := by decide +kernel
@[simp high] theorem vaultIs_116 : vaultIs.getD 116 .bad = .jmp true 0x10 6 (.reg 7) 119 := by decide +kernel
@[simp high] theorem vaultIs_117 : vaultIs.getD 117 .bad = .alu true 0xb0 8 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_118 : vaultIs.getD 118 .bad = .ja 126 := by decide +kernel
@[simp high] theorem vaultIs_119 : vaultIs.getD 119 .bad = .load 8 6 4 0x20 := by decide +kernel
@[simp high] theorem vaultIs_120 : vaultIs.getD 120 .bad = .load 8 7 1 0x78 := by decide +kernel
@[simp high] theorem vaultIs_121 : vaultIs.getD 121 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_122 : vaultIs.getD 122 .bad = .jmp true 0x10 6 (.reg 7) 124 := by decide +kernel
@[simp high] theorem vaultIs_123 : vaultIs.getD 123 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_124 : vaultIs.getD 124 .bad = .alu true 0xb0 6 (.reg 0) := by decide +kernel
@[simp high] theorem vaultIs_125 : vaultIs.getD 125 .bad = .alu true 0xb0 8 (.reg 6) := by decide +kernel
@[simp high] theorem vaultIs_126 : vaultIs.getD 126 .bad = .jmp true 0x50 8 (.imm 0x0) 129 := by decide +kernel
@[simp high] theorem vaultIs_127 : vaultIs.getD 127 .bad = .alu true 0xb0 1 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_128 : vaultIs.getD 128 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_129 : vaultIs.getD 129 .bad = .load 8 6 1 0x50 := by decide +kernel
@[simp high] theorem vaultIs_130 : vaultIs.getD 130 .bad = .jmp true 0x20 2 (.reg 6) 142 := by decide +kernel
@[simp high] theorem vaultIs_131 : vaultIs.getD 131 .bad = .load 8 7 4 0x48 := by decide +kernel
@[simp high] theorem vaultIs_132 : vaultIs.getD 132 .bad = .alu true 0x10 6 (.reg 2) := by decide +kernel
@[simp high] theorem vaultIs_133 : vaultIs.getD 133 .bad = .alu true 0x0 2 (.reg 7) := by decide +kernel
@[simp high] theorem vaultIs_134 : vaultIs.getD 134 .bad = .jmp true 0xb0 7 (.reg 2) 138 := by decide +kernel
@[simp high] theorem vaultIs_135 : vaultIs.getD 135 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem vaultIs_136 : vaultIs.getD 136 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_137 : vaultIs.getD 137 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_138 : vaultIs.getD 138 .bad = .store 8 1 (.reg 6) 0x50 := by decide +kernel
@[simp high] theorem vaultIs_139 : vaultIs.getD 139 .bad = .store 8 4 (.reg 2) 0x48 := by decide +kernel
@[simp high] theorem vaultIs_140 : vaultIs.getD 140 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_141 : vaultIs.getD 141 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_142 : vaultIs.getD 142 .bad = .lddw 0 0x600000000 := by decide +kernel
@[simp high] theorem vaultIs_143 : vaultIs.getD 143 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_144 : vaultIs.getD 144 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_145 : vaultIs.getD 145 .bad = .load 1 2 3 0x8 := by decide +kernel
@[simp high] theorem vaultIs_146 : vaultIs.getD 146 .bad = .jmp true 0x50 2 (.imm 0x0) 210 := by decide +kernel
@[simp high] theorem vaultIs_147 : vaultIs.getD 147 .bad = .load 1 2 4 0x1 := by decide +kernel
@[simp high] theorem vaultIs_148 : vaultIs.getD 148 .bad = .jmp true 0x10 2 (.imm 0x0) 207 := by decide +kernel
@[simp high] theorem vaultIs_149 : vaultIs.getD 149 .bad = .load 1 2 1 0xa := by decide +kernel
@[simp high] theorem vaultIs_150 : vaultIs.getD 150 .bad = .jmp true 0x10 2 (.imm 0x0) 204 := by decide +kernel
@[simp high] theorem vaultIs_151 : vaultIs.getD 151 .bad = .load 8 2 1 0x30 := by decide +kernel
@[simp high] theorem vaultIs_152 : vaultIs.getD 152 .bad = .load 8 3 5 0x0 := by decide +kernel
@[simp high] theorem vaultIs_153 : vaultIs.getD 153 .bad = .alu true 0xb0 6 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_154 : vaultIs.getD 154 .bad = .jmp true 0x10 2 (.reg 3) 156 := by decide +kernel
@[simp high] theorem vaultIs_155 : vaultIs.getD 155 .bad = .alu true 0xb0 6 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_156 : vaultIs.getD 156 .bad = .jmp true 0x50 2 (.reg 3) 174 := by decide +kernel
@[simp high] theorem vaultIs_157 : vaultIs.getD 157 .bad = .load 8 2 1 0x38 := by decide +kernel
@[simp high] theorem vaultIs_158 : vaultIs.getD 158 .bad = .load 8 3 5 0x8 := by decide +kernel
@[simp high] theorem vaultIs_159 : vaultIs.getD 159 .bad = .jmp true 0x10 2 (.reg 3) 162 := by decide +kernel
@[simp high] theorem vaultIs_160 : vaultIs.getD 160 .bad = .alu true 0xb0 6 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_161 : vaultIs.getD 161 .bad = .ja 174 := by decide +kernel
@[simp high] theorem vaultIs_162 : vaultIs.getD 162 .bad = .load 8 2 1 0x40 := by decide +kernel
@[simp high] theorem vaultIs_163 : vaultIs.getD 163 .bad = .load 8 3 5 0x10 := by decide +kernel
@[simp high] theorem vaultIs_164 : vaultIs.getD 164 .bad = .jmp true 0x10 2 (.reg 3) 167 := by decide +kernel
@[simp high] theorem vaultIs_165 : vaultIs.getD 165 .bad = .alu true 0xb0 6 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_166 : vaultIs.getD 166 .bad = .ja 174 := by decide +kernel
@[simp high] theorem vaultIs_167 : vaultIs.getD 167 .bad = .load 8 2 1 0x48 := by decide +kernel
@[simp high] theorem vaultIs_168 : vaultIs.getD 168 .bad = .load 8 3 5 0x18 := by decide +kernel
@[simp high] theorem vaultIs_169 : vaultIs.getD 169 .bad = .alu true 0xb0 0 (.imm 0x1) := by decide +kernel
@[simp high] theorem vaultIs_170 : vaultIs.getD 170 .bad = .jmp true 0x10 2 (.reg 3) 172 := by decide +kernel
@[simp high] theorem vaultIs_171 : vaultIs.getD 171 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_172 : vaultIs.getD 172 .bad = .alu true 0xb0 2 (.reg 0) := by decide +kernel
@[simp high] theorem vaultIs_173 : vaultIs.getD 173 .bad = .alu true 0xb0 6 (.reg 2) := by decide +kernel
@[simp high] theorem vaultIs_174 : vaultIs.getD 174 .bad = .jmp true 0x10 6 (.imm 0x0) 201 := by decide +kernel
@[simp high] theorem vaultIs_175 : vaultIs.getD 175 .bad = .load 8 2 1 0x58 := by decide +kernel
@[simp high] theorem vaultIs_176 : vaultIs.getD 176 .bad = .jmp true 0x10 2 (.imm 0x20) 180 := by decide +kernel
@[simp high] theorem vaultIs_177 : vaultIs.getD 177 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem vaultIs_178 : vaultIs.getD 178 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_179 : vaultIs.getD 179 .bad = .ja 213 := by decide +kernel
@[simp high] theorem vaultIs_180 : vaultIs.getD 180 .bad = .load 8 2 1 0x60 := by decide +kernel
@[simp high] theorem vaultIs_181 : vaultIs.getD 181 .bad = .load 8 3 1 0x68 := by decide +kernel
@[simp high] theorem vaultIs_182 : vaultIs.getD 182 .bad = .load 8 5 1 0x70 := by decide +kernel
@[simp high] theorem vaultIs_183 : vaultIs.getD 183 .bad = .load 8 6 1 0x78 := by decide +kernel
@[simp high] theorem vaultIs_184 : vaultIs.getD 184 .bad = .alu true 0x40 2 (.reg 3) := by decide +kernel
@[simp high] theorem vaultIs_185 : vaultIs.getD 185 .bad = .alu true 0x40 2 (.reg 5) := by decide +kernel
@[simp high] theorem vaultIs_186 : vaultIs.getD 186 .bad = .alu true 0x40 2 (.reg 6) := by decide +kernel
@[simp high] theorem vaultIs_187 : vaultIs.getD 187 .bad = .jmp true 0x10 2 (.imm 0x0) 191 := by decide +kernel
@[simp high] theorem vaultIs_188 : vaultIs.getD 188 .bad = .lddw 0 0x900000000 := by decide +kernel
@[simp high] theorem vaultIs_189 : vaultIs.getD 189 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_190 : vaultIs.getD 190 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_191 : vaultIs.getD 191 .bad = .load 8 2 4 0x8 := by decide +kernel
@[simp high] theorem vaultIs_192 : vaultIs.getD 192 .bad = .load 8 3 4 0x10 := by decide +kernel
@[simp high] theorem vaultIs_193 : vaultIs.getD 193 .bad = .load 8 5 4 0x18 := by decide +kernel
@[simp high] theorem vaultIs_194 : vaultIs.getD 194 .bad = .load 8 4 4 0x20 := by decide +kernel
@[simp high] theorem vaultIs_195 : vaultIs.getD 195 .bad = .store 8 1 (.reg 2) 0x60 := by decide +kernel
@[simp high] theorem vaultIs_196 : vaultIs.getD 196 .bad = .store 8 1 (.reg 3) 0x68 := by decide +kernel
@[simp high] theorem vaultIs_197 : vaultIs.getD 197 .bad = .store 8 1 (.reg 5) 0x70 := by decide +kernel
@[simp high] theorem vaultIs_198 : vaultIs.getD 198 .bad = .store 8 1 (.reg 4) 0x78 := by decide +kernel
@[simp high] theorem vaultIs_199 : vaultIs.getD 199 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem vaultIs_200 : vaultIs.getD 200 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_201 : vaultIs.getD 201 .bad = .lddw 0 0x1200000000 := by decide +kernel
@[simp high] theorem vaultIs_202 : vaultIs.getD 202 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_203 : vaultIs.getD 203 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_204 : vaultIs.getD 204 .bad = .lddw 0 0x200000000 := by decide +kernel
@[simp high] theorem vaultIs_205 : vaultIs.getD 205 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_206 : vaultIs.getD 206 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_207 : vaultIs.getD 207 .bad = .lddw 0 0x800000000 := by decide +kernel
@[simp high] theorem vaultIs_208 : vaultIs.getD 208 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_209 : vaultIs.getD 209 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_210 : vaultIs.getD 210 .bad = .lddw 0 0x300000000 := by decide +kernel
@[simp high] theorem vaultIs_211 : vaultIs.getD 211 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_212 : vaultIs.getD 212 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_213 : vaultIs.getD 213 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem vaultIs_214 : vaultIs.getD 214 .bad = .exit := by decide +kernel
@[simp high] theorem vaultIs_215 : vaultIs.getD 215 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem vaultIs_216 : vaultIs.getD 216 .bad = .bad := by decide +kernel
@[simp high] theorem vaultIs_217 : vaultIs.getD 217 .bad = .exit := by decide +kernel

end Spec.Built
