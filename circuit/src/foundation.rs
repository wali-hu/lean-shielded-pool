//! Rule CR0: the Solana Foundation's BLS12-381 Groth16 test vector, regenerated with this crate's toolchain.
//! Their circuit (`MulAdd`), witness, seed and encoding, from program-examples afbb92d,
//! `cryptography/bn254-to-bls12-381/groth16/after/pinocchio/program/tests/vectors.rs`. If our arkworks versions,
//! randomness or byte encoding differed from theirs, the bytes would differ.

use ark_bls12_381::{Bls12_381, Fr};
use ark_ff::PrimeField;
use ark_groth16::Groth16;
use ark_relations::{
    lc,
    r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError, Variable},
};
use ark_snark::SNARK;
use ark_std::rand::{rngs::StdRng, SeedableRng};

use crate::encode;

struct MulAdd<F> {
    x: F,
    y: F,
}

impl<F: PrimeField> ConstraintSynthesizer<F> for MulAdd<F> {
    fn generate_constraints(self, cs: ConstraintSystemRef<F>) -> Result<(), SynthesisError> {
        let product = cs.new_input_variable(|| Ok(self.x * self.y))?;
        let sum = cs.new_input_variable(|| Ok(self.x + self.y))?;
        let x = cs.new_witness_variable(|| Ok(self.x))?;
        let y = cs.new_witness_variable(|| Ok(self.y))?;
        cs.enforce_constraint(lc!() + x, lc!() + y, lc!() + product)?;
        cs.enforce_constraint(lc!() + x + y, lc!() + Variable::One, lc!() + sum)?;
        Ok(())
    }
}

/// `(proof, public inputs, verifying key)` bytes, as the Foundation's `vectors()` writes them.
pub fn vectors() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(42);
    let (x, y) = (Fr::from(3u64), Fr::from(5u64));
    let (pk, vk) = Groth16::<Bls12_381>::circuit_specific_setup(MulAdd { x, y }, &mut rng).unwrap();
    let proof = Groth16::<Bls12_381>::prove(&pk, MulAdd { x, y }, &mut rng).unwrap();
    let inputs = [x * y, x + y];
    assert!(Groth16::<Bls12_381>::verify(&vk, &inputs, &proof).unwrap());
    (encode::proof(&proof), encode::inputs(&inputs), encode::verifying_key(&vk))
}
