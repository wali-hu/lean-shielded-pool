//! The byte format the on-chain verifier reads (docs/RESEARCH.md §9.5), the Solana Foundation's: uncompressed
//! points with big-endian base-field limbs, highest extension coefficient first (G2 `x.c1 ‖ x.c0 ‖ y.c1 ‖ y.c0`);
//! proof `−A ‖ B ‖ C`; key `α ‖ β ‖ γ ‖ δ ‖ ic[0..=n]`; public inputs 32-byte big-endian scalars.

use ark_bls12_381::{Bls12_381, Fq, Fq2, Fr, G1Affine, G2Affine};
use ark_ec::{short_weierstrass::{Affine, SWCurveConfig}, AffineRepr};
use ark_ff::{BigInteger, Field, PrimeField};
use ark_groth16::{Proof, VerifyingKey};

/// A point as the syscalls read it (the Foundation's `point` in `tests/vectors.rs`).
pub fn point<P: SWCurveConfig>(p: &Affine<P>) -> Vec<u8> {
    [p.x, p.y]
        .iter()
        .flat_map(|coordinate| {
            let mut limbs: Vec<_> = coordinate.to_base_prime_field_elements().collect();
            limbs.reverse();
            limbs.into_iter().flat_map(|limb| limb.into_bigint().to_bytes_be())
        })
        .collect()
}

/// `−A ‖ B ‖ C`, 384 bytes (the client negates A).
pub fn proof(p: &Proof<Bls12_381>) -> Vec<u8> {
    [point(&-p.a), point(&p.b), point(&p.c)].concat()
}

/// `α ‖ β ‖ γ ‖ δ ‖ ic[0..=n]`.
pub fn verifying_key(vk: &VerifyingKey<Bls12_381>) -> Vec<u8> {
    let mut out = point(&vk.alpha_g1);
    for g2 in [vk.beta_g2, vk.gamma_g2, vk.delta_g2] {
        out.extend(point(&g2));
    }
    for ic in &vk.gamma_abc_g1 {
        out.extend(point(ic));
    }
    out
}

/// A scalar as a 32-byte big-endian public input.
pub fn scalar(x: &Fr) -> Vec<u8> {
    x.into_bigint().to_bytes_be()
}

/// The public inputs, 32 bytes each.
pub fn inputs(xs: &[Fr]) -> Vec<u8> {
    xs.iter().flat_map(scalar).collect()
}

fn fq(bytes: &[u8]) -> Option<Fq> {
    let x = Fq::from_be_bytes_mod_order(bytes);
    // Canonical encodings only.
    (x.into_bigint().to_bytes_be() == bytes).then_some(x)
}

fn g1(bytes: &[u8]) -> Option<G1Affine> {
    let p = G1Affine::new_unchecked(fq(&bytes[..48])?, fq(&bytes[48..96])?);
    (p.is_on_curve() && p.is_in_correct_subgroup_assuming_on_curve()).then_some(p)
}

fn g2(bytes: &[u8]) -> Option<G2Affine> {
    let fq2 = |b: &[u8]| Some(Fq2::new(fq(&b[48..96])?, fq(&b[..48])?)); // c1 ‖ c0
    let p = G2Affine::new_unchecked(fq2(&bytes[..96])?, fq2(&bytes[96..192])?);
    (p.is_on_curve() && p.is_in_correct_subgroup_assuming_on_curve()).then_some(p)
}

/// Inverse of [`proof`] (A negated back), for round-trip checks.
pub fn decode_proof(bytes: &[u8]) -> Option<Proof<Bls12_381>> {
    if bytes.len() != 384 {
        return None;
    }
    let neg_a = g1(&bytes[..96])?;
    let b = g2(&bytes[96..288])?;
    let c = g1(&bytes[288..])?;
    let a = (-neg_a.into_group()).into();
    Some(Proof { a, b, c })
}
