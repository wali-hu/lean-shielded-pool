//! Groth16 (BLS12-381) circuit and prover for the lean-shielded-pool withdraw: docs/SPEC.md §4.4 and §4.7.
//!
//! Relation: there are a secret `x` and an index `i < depositCount` with `slot[i] = com(x)`, `com(x) ≠ 0` and
//! `nullifier = nf(x)`, where `com(x) = H(1, x)`, `nf(x) = H(2, x)` and `H` is Poseidon `poseidonperm_x5_255_3`.
//! The recipient is a public input (two 16-byte halves) bound into the proof.
//!
//! The trusted setup in this crate is a local single-party setup from a fixed seed: anyone can forge proofs for
//! it. **Demo only** (SPEC trust item T5). The prover is different: [`prove`] draws Groth16's blinding scalars
//! `(r, s)` from the operating system's CSPRNG on every call, never from a seed (zero knowledge, SPEC §4.7 ZK1–ZK3).

pub mod encode;
pub mod export;
pub mod foundation;
pub mod poseidon;

use ark_bls12_381::{Bls12_381, Fr};
use ark_groth16::{Groth16, Proof, ProvingKey};
use ark_snark::SNARK;
use ark_std::rand::rngs::OsRng;
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    R1CSVar,
};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};

/// Commitment slots in the pool account (SPEC §4.1, N = 8).
pub const N: usize = 8;
/// `slot[0..8]`, `depositCount`, `nullifier`, two recipient halves.
pub const NUM_PUBLIC_INPUTS: usize = N + 4;

/// One withdrawal: the public inputs and the witness. `index` is a witness too; it is kept as a `usize` here and
/// enters the circuit as eight selector bits.
#[derive(Clone, Debug)]
pub struct Withdraw {
    pub slots: [Fr; N],
    pub count: Fr,
    pub nullifier: Fr,
    pub recipient: [Fr; 2],
    pub secret: Fr,
    pub index: usize,
}

impl Withdraw {
    /// The 12 public inputs, in the order the program passes them (SPEC §4.7).
    pub fn public_inputs(&self) -> Vec<Fr> {
        let mut v = self.slots.to_vec();
        v.push(self.count);
        v.push(self.nullifier);
        v.extend(self.recipient);
        v
    }
}

/// The prover: a Groth16 proof of `w` whose blinding scalars `(r, s)` come fresh from the OS CSPRNG (`OsRng`) on
/// every call. This is the only proving path for withdrawals; it takes no seed (rule ZK3).
pub fn prove(pk: &ProvingKey<Bls12_381>, w: Withdraw) -> Result<Proof<Bls12_381>, SynthesisError> {
    Groth16::<Bls12_381>::prove(pk, w, &mut OsRng)
}

/// The two public inputs of a 32-byte address: each holds 16 of its bytes, in order, in the low half of a
/// big-endian scalar (the Foundation's `address_halves`).
pub fn recipient_halves(address: &[u8; 32]) -> [Fr; 2] {
    [Fr::from_be_bytes_mod_order(&address[..16]), Fr::from_be_bytes_mod_order(&address[16..])]
}

/// Lowercase hex.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `bits` booleans whose weighted sum equals `v`: constrains `0 ≤ v < 2^bits`. The witness is the low `bits` bits
/// of `v`'s canonical integer (if `v` is out of range, no assignment satisfies the sum).
fn enforce_bits(v: &FpVar<Fr>, value: Option<Fr>, bits: usize) -> Result<(), SynthesisError> {
    let cs = v.cs();
    let le = value.map(|x| x.into_bigint().to_bits_le());
    let mut sum = FpVar::<Fr>::zero();
    let mut weight = Fr::ONE;
    for j in 0..bits {
        let b = Boolean::new_witness(cs.clone(), || {
            le.as_ref().map(|l| l[j]).ok_or(SynthesisError::AssignmentMissing)
        })?;
        sum += FpVar::from(b) * weight;
        weight.double_in_place();
    }
    sum.enforce_equal(v)
}

impl ConstraintSynthesizer<Fr> for Withdraw {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        // Public inputs, in order.
        let slots = self
            .slots
            .iter()
            .map(|s| FpVar::new_input(cs.clone(), || Ok(*s)))
            .collect::<Result<Vec<_>, _>>()?;
        let count = FpVar::new_input(cs.clone(), || Ok(self.count))?;
        let nullifier = FpVar::new_input(cs.clone(), || Ok(self.nullifier))?;
        let recipient = self
            .recipient
            .iter()
            .map(|r| FpVar::new_input(cs.clone(), || Ok(*r)))
            .collect::<Result<Vec<_>, _>>()?;

        // Witness: the secret, and the index as one-hot selector bits.
        let x = FpVar::new_witness(cs.clone(), || Ok(self.secret))?;
        let select = (0..N)
            .map(|k| Boolean::new_witness(cs.clone(), || Ok(self.index == k)))
            .collect::<Result<Vec<_>, _>>()?;
        let mut ones = FpVar::<Fr>::zero();
        let mut index = FpVar::<Fr>::zero();
        let mut member = FpVar::<Fr>::zero();
        for (k, (b, slot)) in select.iter().zip(&slots).enumerate() {
            let b = FpVar::from(b.clone());
            ones += &b;
            index += &b * Fr::from(k as u64);
            member += &b * slot;
        }
        ones.enforce_equal(&FpVar::one())?; // exactly one index

        // CR2 + CR4: slot[i] = com(x), and com(x) ≠ 0 (an empty slot is never a member).
        let com = poseidon::hash_var(&FpVar::constant(Fr::from(1u64)), &x)?;
        com.enforce_not_equal(&FpVar::zero())?;
        member.enforce_equal(&com)?;

        // CR3: i < depositCount, as depositCount − i − 1 ∈ [0, 8).
        let gap = &count - &index - FpVar::one();
        let gap_value = if cs.is_in_setup_mode() {
            None
        } else {
            Some(self.count - Fr::from(self.index as u64) - Fr::ONE)
        };
        enforce_bits(&gap, gap_value, 3)?;

        // CR5: nullifier = nf(x).
        let nf = poseidon::hash_var(&FpVar::constant(Fr::from(2u64)), &x)?;
        nf.enforce_equal(&nullifier)?;

        // CR6: each recipient half is below 2^128; the decomposition also puts both in the constraints.
        for (r, value) in recipient.iter().zip(self.recipient) {
            let value = if cs.is_in_setup_mode() { None } else { Some(value) };
            enforce_bits(r, value, 128)?;
        }
        Ok(())
    }
}
