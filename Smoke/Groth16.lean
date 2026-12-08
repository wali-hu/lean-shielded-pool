/-
  Smoke.Groth16: a tiny program that checks one Groth16 proof over BLS12-381 with the two new syscalls,
  `sol_curve_group_op` and `sol_curve_pairing_map` (SIMD-0388), against a verifying key compiled in.

  It is the Phase 4c step 1 check of the lean-svm fork (docs/RESEARCH.md §9.6 item 3), not part of the pool.
  The key and the test vector are the Solana Foundation's (`program-examples` at afbb92d,
  `cryptography/bn254-to-bls12-381/groth16/after`: `program/src/verifying_key.rs`, `tests/vectors/bls12_381.json`),
  for the circuit `x·y = 15, x + y = 8` with 2 public inputs. The steps follow that program's `lib.rs`.

  Accounts: none. Instruction data (448 bytes): `−A (G1, 96) ‖ B (G2, 192) ‖ C (G1, 96) ‖ input₁ ‖ input₂`, each
  input a 32-byte big-endian scalar. Success iff the proof verifies. Errors (custom): 1 wrong length,
  2 input not below r, 3 a syscall returned non-zero, 4 the pairing check failed.
-/
import LeanSVM

open LeanSVM

namespace Smoke.Groth16

/-- Big-endian u64 from the 8 bytes at `p` (loads are little-endian). -/
@[inline] def loadBE64 (p : Ptr) (off : UInt64) : SolanaM UInt64 := do
  let b0 ← loadU8 p off
  let b1 ← loadU8 p (off + 1)
  let b2 ← loadU8 p (off + 2)
  let b3 ← loadU8 p (off + 3)
  let b4 ← loadU8 p (off + 4)
  let b5 ← loadU8 p (off + 5)
  let b6 ← loadU8 p (off + 6)
  let b7 ← loadU8 p (off + 7)
  return (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) ||| (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
    (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) ||| (b6.toUInt64 <<< 8) ||| b7.toUInt64

/-- The 32-byte big-endian scalar at `p` is below r, the BLS12-381 scalar field order
    `0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`. -/
@[inline] def belowR (p : Ptr) : SolanaM Bool := do
  let w0 ← loadBE64 p 0
  let w1 ← loadBE64 p 8
  let w2 ← loadBE64 p 16
  let w3 ← loadBE64 p 24
  let r0 : UInt64 := 0x73eda753299d7d48
  let r1 : UInt64 := 0x3339d80809a1d805
  let r2 : UInt64 := 0x53bda402fffe5bfe
  let r3 : UInt64 := 0xffffffff00000001
  return w0 < r0 || (w0 == r0 && (w1 < r1 || (w1 == r1 && (w2 < r2 || (w2 == r2 && w3 < r3)))))

/-- 96 bytes of the verifying key at `g1s + 96`. -/
@[inline] def storeAlpha (g1s : Ptr) : SolanaM Unit := do
  storeU64 g1s 96 0xd88875b112305e01
  storeU64 g1s 104 0x4d2acfaf61acd7f3
  storeU64 g1s 112 0x4fff3d1a7baeed44
  storeU64 g1s 120 0xc0c05e5875d2ac57
  storeU64 g1s 128 0x688f9d33fa1256c0
  storeU64 g1s 136 0xa4702c9c68733bb8
  storeU64 g1s 144 0x81a8c7c0439c5813
  storeU64 g1s 152 0x0cd0c3d2303adc9c
  storeU64 g1s 160 0x4b3e9b5a8825cc0e
  storeU64 g1s 168 0x3604eb3f0d8b6150
  storeU64 g1s 176 0x004fd1f6915be2a7
  storeU64 g1s 184 0x39dadfb381b6a4db

/-- 576 bytes of the verifying key at `g2s + 192`. -/
@[inline] def storeBetaGammaDelta (g2s : Ptr) : SolanaM Unit := do
  storeU64 g2s 192 0xfe1f4f6121a3f100
  storeU64 g2s 200 0x833a196f83a6c4f5
  storeU64 g2s 208 0xa5ac9abb3ee1aee7
  storeU64 g2s 216 0x4c62b7e1f893ba96
  storeU64 g2s 224 0x1b67ad23347d7595
  storeU64 g2s 232 0x4e0c5eab20ee4e71
  storeU64 g2s 240 0x1bedaff5e4d46313
  storeU64 g2s 248 0x587cfa65d94bcf21
  storeU64 g2s 256 0xdaa68b1dffd15a3b
  storeU64 g2s 264 0x38b4eff96388bbf1
  storeU64 g2s 272 0xb1fc5e10cbc1049e
  storeU64 g2s 280 0x7adfea3c07fc9790
  storeU64 g2s 288 0x2cbf30c105367d0a
  storeU64 g2s 296 0xce56865d8b6c7737
  storeU64 g2s 304 0x47530fd8f25b93d9
  storeU64 g2s 312 0xa105148a4acbddf7
  storeU64 g2s 320 0x8f5bae0cb3919256
  storeU64 g2s 328 0x77509b0aded48300
  storeU64 g2s 336 0xe911583035eaa213
  storeU64 g2s 344 0xc3aa12c52b24a0ef
  storeU64 g2s 352 0x0c3ae2e6895121df
  storeU64 g2s 360 0xc2bfe690325b22c7
  storeU64 g2s 368 0xbcbff435e8043579
  storeU64 g2s 376 0x1c155b44f30a78bb
  storeU64 g2s 384 0x46402c8a718ead19
  storeU64 g2s 392 0x999f067eb4c5113a
  storeU64 g2s 400 0x137ead3d54625e5f
  storeU64 g2s 408 0x7868835932bf7fd9
  storeU64 g2s 416 0x60a5ee00f0b00750
  storeU64 g2s 424 0x45eee213abb9647b
  storeU64 g2s 432 0xea074a667503710b
  storeU64 g2s 440 0x1d534b85fd430510
  storeU64 g2s 448 0x4790e5b3a40150c1
  storeU64 g2s 456 0x50478498a228d800
  storeU64 g2s 464 0x5b25870f4f2f38e6
  storeU64 g2s 472 0xb05d511f536462d3
  storeU64 g2s 480 0xa356208548e98d04
  storeU64 g2s 488 0x6fb05a4e6bdbe581
  storeU64 g2s 496 0xc20905510cbc3a45
  storeU64 g2s 504 0xb7faebf303b413f0
  storeU64 g2s 512 0xada3bfbee3a25643
  storeU64 g2s 520 0x5fcb5df40b8190b0
  storeU64 g2s 528 0xdaa7ddb67d445e01
  storeU64 g2s 536 0xf3e2d45d24c8abb3
  storeU64 g2s 544 0x3f9c0baa90588fd3
  storeU64 g2s 552 0x9b1d44d992275074
  storeU64 g2s 560 0xc93dca5ecce8e6f4
  storeU64 g2s 568 0xa49adc6572c66691
  storeU64 g2s 576 0xcb38a1d16c4eee08
  storeU64 g2s 584 0x74645878b82aa181
  storeU64 g2s 592 0x6ef24ca796c69a87
  storeU64 g2s 600 0xf99d281ccec1d100
  storeU64 g2s 608 0x588b7f52332c12b7
  storeU64 g2s 616 0x6d2f00db89aeab63
  storeU64 g2s 624 0x58cb3ef2231d240f
  storeU64 g2s 632 0x68af1c985c2e3e09
  storeU64 g2s 640 0x64939a670a296f26
  storeU64 g2s 648 0xaa68a5fee73cea1f
  storeU64 g2s 656 0xa81ceb2871e3e248
  storeU64 g2s 664 0x3a6d3a35fc066494
  storeU64 g2s 672 0x4aa0a77c24834014
  storeU64 g2s 680 0x33f6342742232ad9
  storeU64 g2s 688 0x912fb2a6f3a60c03
  storeU64 g2s 696 0xea9921a56c45848f
  storeU64 g2s 704 0x3d7c155a41419e06
  storeU64 g2s 712 0xe2e1bc45c468c023
  storeU64 g2s 720 0x05a9891761deb00b
  storeU64 g2s 728 0xa54ee36d9abfc7cb
  storeU64 g2s 736 0xf746b554b58bdb8c
  storeU64 g2s 744 0xfc4ba9aa6ae85f33
  storeU64 g2s 752 0xa65d29cd156c0031
  storeU64 g2s 760 0xe0843fde2e954687

/-- 288 bytes of the verifying key at `ic + 0`. -/
@[inline] def storeIc (ic : Ptr) : SolanaM Unit := do
  storeU64 ic 0 0xbd9d0a1d261f4a09
  storeU64 ic 8 0xdb70e3af181e86e7
  storeU64 ic 16 0x53acb033bda6d8e8
  storeU64 ic 24 0x9af1617ccb9d9b88
  storeU64 ic 32 0xb37078f32f2f9a29
  storeU64 ic 40 0xac4b3bae1e0aebaa
  storeU64 ic 48 0x246e78e3823cda0b
  storeU64 ic 56 0x3e0c1d8e603dd87f
  storeU64 ic 64 0x15a2cf2dac6b05d9
  storeU64 ic 72 0x6293e4b2e91cfb49
  storeU64 ic 80 0x9d35041f0e00d596
  storeU64 ic 88 0x140b8070ddc808df
  storeU64 ic 96 0x054534319d356b19
  storeU64 ic 104 0xbeff58c64d5205f2
  storeU64 ic 112 0xd46c0409e9030061
  storeU64 ic 120 0x152fe030d330c53a
  storeU64 ic 128 0x23d83cc255772982
  storeU64 ic 136 0x9e510d600f2e6563
  storeU64 ic 144 0x8b03b43409af3717
  storeU64 ic 152 0x1a5efa51b987227b
  storeU64 ic 160 0xa9f274e7bab5beb3
  storeU64 ic 168 0xc548ec54b5e7e27b
  storeU64 ic 176 0x5498a49a7019746b
  storeU64 ic 184 0xf1e062103fc32c96
  storeU64 ic 192 0xc80d711c0871f309
  storeU64 ic 200 0xadbf36caee306f63
  storeU64 ic 208 0x14631c730a34f18f
  storeU64 ic 216 0xdedab9f33a50534e
  storeU64 ic 224 0x036facdcc1f9da64
  storeU64 ic 232 0xb17f1d6bb77e8676
  storeU64 ic 240 0xcddcedb33d7ed50f
  storeU64 ic 248 0xd0e70b2e55d12ef3
  storeU64 ic 256 0x2e0737cf7e65893a
  storeU64 ic 264 0x54d5e1cd30c22bb1
  storeU64 ic 272 0x995c86c25739261a
  storeU64 ic 280 0x03aa35e014988742

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 448) (Err.custom 1)
  let g1s ← stackAlloc 384   -- −A ‖ alpha ‖ L ‖ C
  let g2s ← stackAlloc 768   -- B ‖ beta ‖ gamma ‖ delta
  let ic ← stackAlloc 288    -- ic[0] ‖ ic[1] ‖ ic[2]
  let term ← stackAlloc 96
  let sum ← stackAlloc 96
  let out ← stackAlloc 576
  let one ← stackAlloc 576
  let cmp ← stackAlloc 8
  memcpy g1s ix.ptr 96
  memcpy g2s (ix.ptr + 96) 192
  memcpy (g1s + 288) (ix.ptr + 288) 96
  storeAlpha g1s
  storeBetaGammaDelta g2s
  storeIc ic
  let x1 := ix.ptr + 384
  let x2 := ix.ptr + 416
  let ok1 ← belowR x1
  SolanaM.require ok1 (Err.custom 2)
  let ok2 ← belowR x2
  SolanaM.require ok2 (Err.custom 2)
  -- L = ic[0] + x1·ic[1] + x2·ic[2], written at g1s + 192 (MUL takes the scalar first).
  memcpy (g1s + 192) ic 96
  let m1 ← curveGroupOp Curve.bls12381G1BE Curve.opMul x1 (ic + 96) term
  SolanaM.require (m1 == 0) (Err.custom 3)
  let a1 ← curveGroupOp Curve.bls12381G1BE Curve.opAdd (g1s + 192) term sum
  SolanaM.require (a1 == 0) (Err.custom 3)
  memcpy (g1s + 192) sum 96
  let m2 ← curveGroupOp Curve.bls12381G1BE Curve.opMul x2 (ic + 192) term
  SolanaM.require (m2 == 0) (Err.custom 3)
  let a2 ← curveGroupOp Curve.bls12381G1BE Curve.opAdd (g1s + 192) term sum
  SolanaM.require (a2 == 0) (Err.custom 3)
  memcpy (g1s + 192) sum 96
  -- e(−A, B) · e(alpha, beta) · e(L, gamma) · e(C, delta) = 1 in Gt (big-endian: 575 zero bytes, then 1).
  let p ← curvePairingMap Curve.bls12381BE 4 g1s g2s out
  SolanaM.require (p == 0) (Err.custom 3)
  memset one 0 576
  storeU8 one 575 1
  sysMemcmp out one 576 cmp
  let d ← loadU32 cmp 0
  SolanaM.require (d == 0) (Err.custom 4)
  log "groth16 bls12-381: ok"

end Smoke.Groth16
