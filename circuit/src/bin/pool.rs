//! Test helper for the pool's validator tests (`tests/pool.test.ts`, SPEC §4.6 PR1–PR7): notes and real withdraw
//! proofs for the demo key compiled into the pool program (`Pool/Verifier.lean`). Every argument and result is
//! hex (32-byte values big-endian, as the pool stores them).
//!
//! * `pool note SECRET` (31 bytes): prints `com(x) nf(x)`.
//! * `pool prove SECRET INDEX COUNT RECIPIENT SLOTS` (`SLOTS` = the pool's 8 commitment slots, 256 bytes): prints a
//!   384-byte proof `−A ‖ B ‖ C`, drawn by [`shielded_pool_circuit::prove`] (fresh `OsRng` blinding, rule ZK1).
//!
//! The demo key comes from the public setup seed (`export::setup`): anyone can forge proofs for it (T5).

use ark_bls12_381::{Bls12_381, Fr};
use ark_ff::PrimeField;
use ark_groth16::Groth16;
use ark_snark::SNARK;
use shielded_pool_circuit::{encode, export, hex, poseidon, recipient_halves, Withdraw, N};

fn unhex(s: &str, len: usize) -> Vec<u8> {
    assert_eq!(s.len(), 2 * len, "expected {len} hex bytes");
    (0..len).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

fn secret(s: &str) -> Fr {
    export::secret(&unhex(s, 31).try_into().unwrap())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
        ["note", x] => {
            let x = secret(x);
            println!("{} {}", hex(&encode::scalar(&poseidon::com(x))), hex(&encode::scalar(&poseidon::nf(x))));
        }
        ["prove", x, index, count, recipient, slots] => {
            let x = secret(x);
            let slots_bytes = unhex(slots, 32 * N);
            let mut slot = [Fr::from(0u64); N];
            for (k, s) in slot.iter_mut().enumerate() {
                *s = Fr::from_be_bytes_mod_order(&slots_bytes[32 * k..32 * (k + 1)]);
            }
            let w = Withdraw {
                slots: slot,
                count: Fr::from(count.parse::<u64>().expect("count")),
                nullifier: poseidon::nf(x),
                recipient: recipient_halves(&unhex(recipient, 32).try_into().unwrap()),
                secret: x,
                index: index.parse().expect("index"),
            };
            let public = w.public_inputs();
            let (pk, vk) = export::setup();
            let proof = shielded_pool_circuit::prove(&pk, w).expect("prove");
            assert!(Groth16::<Bls12_381>::verify(&vk, &public, &proof).unwrap(), "the witness does not satisfy the circuit");
            println!("{}", hex(&encode::proof(&proof)));
        }
        _ => {
            eprintln!("usage: pool note SECRET | pool prove SECRET INDEX COUNT RECIPIENT SLOTS");
            std::process::exit(2);
        }
    }
}
