//! Circuit rules CR0–CR7 (docs/SPEC.md §4.7). These tests are the spec: each must-fail case checks both that the
//! constraints are unsatisfied and that no proof made from that witness verifies.

use std::sync::OnceLock;

use ark_bls12_381::{Bls12_381, Fr};
use ark_ff::{BigInteger, Field, PrimeField};
use ark_groth16::{Groth16, PreparedVerifyingKey, Proof, ProvingKey};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystem};
use ark_snark::SNARK;
use ark_std::rand::{rngs::StdRng, SeedableRng};

use shielded_pool_circuit::{
    encode, foundation, hex, poseidon, recipient_halves, Withdraw, N, NUM_PUBLIC_INPUTS,
};

// ---------- helpers ----------

fn keys() -> &'static (ProvingKey<Bls12_381>, PreparedVerifyingKey<Bls12_381>) {
    static KEYS: OnceLock<(ProvingKey<Bls12_381>, PreparedVerifyingKey<Bls12_381>)> = OnceLock::new();
    KEYS.get_or_init(|| {
        let mut rng = StdRng::seed_from_u64(7);
        let (pk, vk) = Groth16::<Bls12_381>::circuit_specific_setup(honest(3, 1).0, &mut rng).unwrap();
        let pvk = Groth16::<Bls12_381>::process_vk(&vk).unwrap();
        (pk, pvk)
    })
}

const RECIPIENT: [u8; 32] = [
    0xaa, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0xff, 0x11, 0x12,
    0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
];
const OTHER_RECIPIENT: [u8; 32] = [0x42; 32];

fn secret(k: usize) -> Fr {
    Fr::from(1000 + 17 * k as u64)
}

/// A pool with `count` deposits (secrets `secret(0..count)`), withdrawing the note at `index`.
fn honest(count: usize, index: usize) -> (Withdraw, Vec<Fr>) {
    let mut slots = [Fr::from(0u64); N];
    for (k, slot) in slots.iter_mut().enumerate().take(count) {
        *slot = poseidon::com(secret(k));
    }
    let w = Withdraw {
        slots,
        count: Fr::from(count as u64),
        nullifier: poseidon::nf(secret(index)),
        recipient: recipient_halves(&RECIPIENT),
        secret: secret(index),
        index,
    };
    let public = w.public_inputs();
    (w, public)
}

fn satisfied(w: &Withdraw) -> bool {
    let cs = ConstraintSystem::<Fr>::new_ref();
    w.clone().generate_constraints(cs.clone()).unwrap();
    cs.is_satisfied().unwrap()
}

fn prove(w: Withdraw) -> Option<Proof<Bls12_381>> {
    let pk = &keys().0;
    // The crate's prover (fresh OS randomness). With debug assertions on, ark-groth16 panics on an unsatisfied
    // witness; without (the test profile), it returns a bad proof.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| shielded_pool_circuit::prove(pk, w).ok()))
    .ok()
    .flatten()
}

fn verifies(public: &[Fr], proof: &Proof<Bls12_381>) -> bool {
    Groth16::<Bls12_381>::verify_with_processed_vk(&keys().1, public, proof).unwrap_or(false)
}

/// Must succeed: the constraints hold and the proof verifies.
fn must_succeed(w: Withdraw, public: &[Fr]) {
    assert!(satisfied(&w), "constraints unsatisfied for an honest witness");
    let proof = prove(w).expect("honest proof");
    assert!(verifies(public, &proof), "honest proof does not verify");
}

/// Must fail: the constraints are unsatisfied, and no proof from this witness verifies.
fn must_fail(w: Withdraw, public: &[Fr]) {
    assert!(!satisfied(&w), "constraints satisfied for a witness that must fail");
    if let Some(proof) = prove(w) {
        assert!(!verifies(public, &proof), "a proof from a bad witness verifies");
    }
}

// ---------- CR0: toolchain ----------

#[test]
fn cr0_foundation_vector_reproduced_byte_for_byte() {
    let text = include_str!("vectors/foundation-groth16.json");
    let field = |name: &str| -> String {
        let start = text.find(&format!("\"{name}\": \"")).unwrap() + name.len() + 5;
        text[start..start + text[start..].find('"').unwrap()].to_string()
    };
    let (proof, inputs, vk) = foundation::vectors();
    assert_eq!(hex(&inputs), field("publicInputs"));
    assert_eq!(hex(&vk), field("verifyingKey"));
    assert_eq!(hex(&proof), field("proof"));
}

// ---------- CR1: Poseidon ----------

#[test]
fn cr1_poseidon_reference_vector() {
    // poseidonperm_x5_255_3, input [0, 1, 2], output element 1 (HADES reference test_vectors.txt).
    let h = poseidon::hash(Fr::from(1u64), Fr::from(2u64));
    assert_eq!(
        hex(&h.into_bigint().to_bytes_be()),
        "51f3e312c95343a896cfd8945ea82ba956c1118ce9b9859b6ea56637b4b1ddc4"
    );
    assert_eq!(poseidon::com(Fr::from(2u64)), h);
    assert_ne!(poseidon::com(Fr::from(5u64)), poseidon::nf(Fr::from(5u64)));
}

// ---------- CR2: membership ----------

#[test]
fn cr2_honest_proof_for_every_filled_slot() {
    for count in [1, 3, N] {
        for index in 0..count {
            let (w, public) = honest(count, index);
            must_succeed(w, &public);
        }
    }
}

#[test]
fn cr2_commitment_not_in_list_fails() {
    // A secret whose commitment is nowhere in the list, claimed at each filled index.
    for index in 0..3 {
        let (mut w, _) = honest(3, index);
        w.secret = Fr::from(424242u64);
        w.nullifier = poseidon::nf(w.secret);
        let public = w.public_inputs();
        must_fail(w, &public);
    }
}

#[test]
fn cr2_wrong_secret_fails() {
    // The nullifier of note 1, but the secret of note 0 (whose commitment is listed) claimed at index 1.
    let (mut w, public) = honest(3, 1);
    w.secret = secret(0);
    must_fail(w, &public);
}

// ---------- CR3: index < depositCount ----------

#[test]
fn cr3_index_at_or_past_count_fails() {
    // slot[i] really holds com(x), but depositCount says it is not a deposit yet.
    for (count, index) in [(3usize, 3usize), (3, 7), (0, 0)] {
        let (mut w, _) = honest(8, index);
        w.count = Fr::from(count as u64);
        let public = w.public_inputs();
        must_fail(w, &public);
    }
}

// ---------- CR4: an empty slot is never a member ----------

#[test]
fn cr4_empty_slot_fails() {
    // depositCount = 8 but slot 5 holds 0: no secret is a member of it.
    let (mut w, _) = honest(8, 5);
    w.slots[5] = Fr::from(0u64);
    let public = w.public_inputs();
    must_fail(w, &public);
    // Same with the count covering only the filled slots and the index on an empty one.
    let (mut w, _) = honest(3, 0);
    w.index = 6;
    let public = w.public_inputs();
    must_fail(w, &public);
}

// ---------- CR5: nullifier = nf(x) ----------

#[test]
fn cr5_wrong_nullifier_fails() {
    let (mut w, _) = honest(3, 1);
    w.nullifier += Fr::from(1u64);
    let public = w.public_inputs();
    must_fail(w, &public);

    let (mut w, _) = honest(3, 1);
    w.nullifier = poseidon::nf(secret(0)); // another note's nullifier
    let public = w.public_inputs();
    must_fail(w, &public);
}

#[test]
fn cr5_honest_proof_rejected_with_another_nullifier() {
    let (w, mut public) = honest(3, 1);
    let proof = prove(w).unwrap();
    public[N + 1] = poseidon::nf(secret(2));
    assert!(!verifies(&public, &proof));
}

// ---------- CR6: recipient ----------

#[test]
fn cr6_proof_for_one_recipient_rejected_for_another() {
    let (w, mut public) = honest(3, 2);
    let proof = prove(w).unwrap();
    assert!(verifies(&public, &proof));
    let other = recipient_halves(&OTHER_RECIPIENT);
    public[N + 2] = other[0];
    public[N + 3] = other[1];
    assert!(!verifies(&public, &proof));
    // Changing only one half is enough.
    let (_, mut public) = honest(3, 2);
    public[N + 3] += Fr::from(1u64);
    assert!(!verifies(&public, &proof));
}

#[test]
fn cr6_recipient_half_of_128_bits_or_more_fails() {
    let (mut w, _) = honest(3, 0);
    w.recipient[0] = Fr::from(2u64).pow([128u64]);
    let public = w.public_inputs();
    must_fail(w, &public);
}

// ---------- CR7: byte format ----------

#[test]
fn cr7_byte_format_sizes_and_round_trip() {
    let mut rng = StdRng::seed_from_u64(7);
    let (_, vk) = Groth16::<Bls12_381>::circuit_specific_setup(honest(3, 1).0, &mut rng).unwrap();
    assert_eq!(NUM_PUBLIC_INPUTS, 12);
    assert_eq!(vk.gamma_abc_g1.len(), NUM_PUBLIC_INPUTS + 1);
    let vk_bytes = encode::verifying_key(&vk);
    assert_eq!(vk_bytes.len(), 96 + 3 * 192 + 96 * 13);
    assert_eq!(vk_bytes.len(), 1920);

    let (w, public) = honest(3, 1);
    let proof = prove(w).unwrap();
    let proof_bytes = encode::proof(&proof);
    assert_eq!(proof_bytes.len(), 384);
    let inputs = encode::inputs(&public);
    assert_eq!(inputs.len(), 12 * 32);
    // Recipient halves: the 16 bytes in the low half of each big-endian scalar.
    assert_eq!(&inputs[(N + 2) * 32..(N + 2) * 32 + 16], &[0u8; 16]);
    assert_eq!(&inputs[(N + 2) * 32 + 16..(N + 3) * 32], &RECIPIENT[..16]);
    assert_eq!(&inputs[(N + 3) * 32 + 16..(N + 4) * 32], &RECIPIENT[16..]);
    // The proof bytes decode back to a proof that verifies (A is stored negated).
    let decoded = encode::decode_proof(&proof_bytes).unwrap();
    assert!(verifies(&public, &decoded));
}

#[test]
fn cr7_committed_withdraw_vector_is_current() {
    // circuit/vectors/withdraw.json and Smoke/Withdraw.lean are generated by `cargo run --bin export`. Every field
    // but the proof is deterministic and must match exactly; the proof is re-randomized on each export (ZK1), so
    // the committed one must verify against the regenerated key and inputs.
    let (json, lean) = shielded_pool_circuit::export::generate();
    let dir = env!("CARGO_MANIFEST_DIR");
    let committed = std::fs::read_to_string(format!("{dir}/vectors/withdraw.json")).unwrap();
    let without_proof = |s: &str| -> Vec<String> {
        s.lines().filter(|l| !l.trim_start().starts_with("\"proof\"")).map(String::from).collect()
    };
    assert_eq!(without_proof(&committed), without_proof(&json), "rerun export");
    let field = |s: &str, name: &str| -> Vec<u8> {
        let start = s.find(&format!("\"{name}\": \"")).unwrap() + name.len() + 5;
        let h = &s[start..start + s[start..].find('"').unwrap()];
        (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap()).collect()
    };
    let (_, vk) = shielded_pool_circuit::export::setup();
    let proof = encode::decode_proof(&field(&committed, "proof")).expect("committed proof decodes");
    let public = shielded_pool_circuit::export::example().public_inputs();
    assert_eq!(field(&committed, "publicInputs"), encode::inputs(&public));
    assert!(Groth16::<Bls12_381>::verify(&vk, &public, &proof).unwrap(), "committed proof does not verify");
    assert_eq!(std::fs::read_to_string(format!("{dir}/../Smoke/Withdraw.lean")).unwrap(), lean, "rerun export");
}

#[test]
fn cr7_committed_pool_verifier_is_current() {
    // Pool/Verifier.lean (the pool program's on-chain verifier) is generated by `cargo run --bin export` from the
    // deterministic demo key; it holds no proof, so it must match exactly.
    let dir = env!("CARGO_MANIFEST_DIR");
    let committed = std::fs::read_to_string(format!("{dir}/../Pool/Verifier.lean")).unwrap();
    assert_eq!(committed, shielded_pool_circuit::export::pool_verifier(), "rerun export");
}
