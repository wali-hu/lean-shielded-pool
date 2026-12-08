//! `H(a, b) = poseidonperm_x5_255_3([0, a, b])[1]`: Poseidon over the BLS12-381 scalar field with the reference
//! parameters (width 3, S-box x⁵, 8 full and 57 partial rounds, round constants and MDS from the Grain LFSR), as
//! in the HADES reference implementation (`poseidonperm_x5_255_3`). arkworks' sponge with rate 2 and capacity 1
//! puts the capacity element first, adds `a`, `b` to elements 1 and 2, permutes, and returns element 1: exactly
//! `perm([0, a, b])[1]` (checked against the reference test vector, rule CR1).

use std::sync::OnceLock;

use ark_bls12_381::Fr;
use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{constraints::PoseidonSpongeVar, find_poseidon_ark_and_mds, PoseidonConfig, PoseidonSponge},
    CryptographicSponge,
};
use ark_r1cs_std::{fields::fp::FpVar, R1CSVar};
use ark_relations::r1cs::SynthesisError;

const FULL_ROUNDS: usize = 8;
const PARTIAL_ROUNDS: usize = 57;
const ALPHA: u64 = 5;
const RATE: usize = 2;
const CAPACITY: usize = 1;

/// The reference parameters, generated once.
pub fn config() -> &'static PoseidonConfig<Fr> {
    static CONFIG: OnceLock<PoseidonConfig<Fr>> = OnceLock::new();
    CONFIG.get_or_init(|| {
        let (ark, mds) =
            find_poseidon_ark_and_mds::<Fr>(255, RATE, FULL_ROUNDS as u64, PARTIAL_ROUNDS as u64, 0);
        PoseidonConfig::new(FULL_ROUNDS, PARTIAL_ROUNDS, ALPHA, mds, ark, RATE, CAPACITY)
    })
}

/// `H(a, b)`, natively.
pub fn hash(a: Fr, b: Fr) -> Fr {
    let mut sponge = PoseidonSponge::new(config());
    sponge.absorb(&vec![a, b]);
    sponge.squeeze_field_elements::<Fr>(1)[0]
}

/// The note commitment `com(x) = H(1, x)`.
pub fn com(x: Fr) -> Fr {
    hash(Fr::from(1u64), x)
}

/// The nullifier `nf(x) = H(2, x)`.
pub fn nf(x: Fr) -> Fr {
    hash(Fr::from(2u64), x)
}

/// `H(a, b)` in the circuit.
pub fn hash_var(a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
    let cs = a.cs().or(b.cs());
    let mut sponge = PoseidonSpongeVar::new(cs, config());
    sponge.absorb(&vec![a.clone(), b.clone()])?;
    Ok(sponge.squeeze_field_elements(1)?.remove(0))
}
