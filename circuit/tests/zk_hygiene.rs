//! Zero-knowledge hygiene, rules ZK1–ZK3 (docs/SPEC.md §4.7). Groth16 hides the witness only if its blinding
//! scalars (r, s) are fresh and secret for every proof; with a fixed or public seed, proofs of the same witness
//! repeat and the blinding is known. Tested, not proven (SPEC §5).

use ark_bls12_381::{Bls12_381, Fr};
use ark_ff::{BigInteger, PrimeField};
use ark_groth16::Groth16;
use ark_snark::SNARK;
use ark_std::rand::{rngs::StdRng, SeedableRng};

use shielded_pool_circuit::{encode, export, prove};

fn bytes_of_proof(p: &ark_groth16::Proof<Bls12_381>) -> Vec<u8> {
    encode::proof(p)
}

// ---------- ZK1: fresh blinding on every proof ----------

#[test]
fn zk1_proofs_of_the_same_witness_differ_and_all_verify() {
    let (pk, vk) = export::setup();
    let w = export::example();
    let public = w.public_inputs();
    let proofs: Vec<Vec<u8>> = (0..4)
        .map(|_| {
            let p = prove(&pk, w.clone()).unwrap();
            assert!(Groth16::<Bls12_381>::verify(&vk, &public, &p).unwrap());
            bytes_of_proof(&p)
        })
        .collect();
    for i in 0..proofs.len() {
        for j in i + 1..proofs.len() {
            // Every element differs, not only the proof as a whole: A, B and C each carry r or s.
            assert_ne!(proofs[i][..96], proofs[j][..96], "A repeated");
            assert_ne!(proofs[i][96..288], proofs[j][96..288], "B repeated");
            assert_ne!(proofs[i][288..], proofs[j][288..], "C repeated");
        }
    }
}

// ---------- ZK2: the witness never appears in a proof or an exported file ----------

/// Byte strings that would reveal `x`: as a 32-byte scalar (big- and little-endian), in arkworks' internal
/// Montgomery form (both byte orders), as the 31 bytes the example derives it from, and the Poseidon preimages of
/// `com(x) = H(1, x)` and `nf(x) = H(2, x)` as 64-byte concatenations.
fn witness_patterns(x: Fr) -> Vec<(String, Vec<u8>)> {
    let be = x.into_bigint().to_bytes_be();
    let le = x.into_bigint().to_bytes_le();
    let mont_le = x.0.to_bytes_le();
    let mont_be = x.0.to_bytes_be();
    let one = Fr::from(1u64).into_bigint().to_bytes_be();
    let two = Fr::from(2u64).into_bigint().to_bytes_be();
    vec![
        ("x big-endian".into(), be.clone()),
        ("x little-endian".into(), le),
        ("x Montgomery LE".into(), mont_le),
        ("x Montgomery BE".into(), mont_be),
        ("x low 31 bytes".into(), be[1..].to_vec()),
        ("com preimage 1 || x".into(), [one, be.clone()].concat()),
        ("nf preimage 2 || x".into(), [two, be].concat()),
    ]
}

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn zk2_witness_absent_from_proofs_and_exported_files() {
    let (pk, _) = export::setup();
    let dir = env!("CARGO_MANIFEST_DIR");
    let files = [
        format!("{dir}/vectors/withdraw.json"),
        format!("{dir}/../Smoke/Withdraw.lean"),
    ];
    let texts: Vec<(String, String)> =
        files.iter().map(|f| (f.clone(), std::fs::read_to_string(f).unwrap().to_lowercase())).collect();
    let fresh_proofs: Vec<Vec<u8>> =
        (0..3).map(|_| bytes_of_proof(&prove(&pk, export::example()).unwrap())).collect();

    // Every deposit's secret, not only the one withdrawn, and the index of the withdrawn note.
    for raw in &export::SECRETS {
        let x = export::secret(raw);
        for (what, pat) in witness_patterns(x) {
            for (i, p) in fresh_proofs.iter().enumerate() {
                assert!(!contains(p, &pat), "{what} found in proof {i}");
            }
            for (file, text) in &texts {
                assert!(!text.contains(&hex(&pat)), "{what} found (hex) in {file}");
                assert!(!contains(text.as_bytes(), &pat), "{what} found (raw) in {file}");
            }
        }
        let ascii = String::from_utf8(raw.to_vec()).unwrap().to_lowercase();
        let decimal = x.into_bigint().to_string();
        for (file, text) in &texts {
            assert!(!text.contains(&ascii), "secret text found in {file}");
            assert!(!text.contains(&decimal), "secret (decimal) found in {file}");
        }
    }
    for (file, text) in &texts {
        assert!(!text.contains("\"index\""), "the withdrawn note's index is exported in {file}");
        assert!(!text.contains("secret"), "a secret field is exported in {file}");
    }
}

// ---------- ZK3: the prover never uses the setup seed (or any seed) ----------

#[test]
fn zk3_prover_takes_no_seed_in_source() {
    let dir = env!("CARGO_MANIFEST_DIR");
    let lib = std::fs::read_to_string(format!("{dir}/src/lib.rs")).unwrap();
    let start = lib.find("pub fn prove(").expect("crate::prove exists");
    let body = &lib[start..start + lib[start..].find("\n}\n").unwrap()];
    assert!(body.contains("&mut OsRng"), "prove must draw from OsRng:\n{body}");
    assert!(!body.contains("seed"), "prove must not take or use a seed:\n{body}");

    // Every Groth16 `prove` call in the crate: only crate::prove, plus the Foundation's own vector (CR0), which
    // must reproduce their bytes from their seed 42 and is never used for withdrawals.
    for entry in std::fs::read_dir(format!("{dir}/src")).unwrap().chain(std::fs::read_dir(format!("{dir}/src/bin")).unwrap()) {
        let path = entry.unwrap().path();
        if path.extension().map(|e| e == "rs") != Some(true) {
            continue;
        }
        let src = std::fs::read_to_string(&path).unwrap();
        // Relative to src/ ("export.rs" and "bin/export.rs" are different files).
        let name = path.strip_prefix(format!("{dir}/src")).unwrap().to_string_lossy().to_string();
        let calls = src.matches(">::prove(").count();
        match name.as_str() {
            "lib.rs" | "foundation.rs" => assert_eq!(calls, 1, "{name}: unexpected Groth16 prove calls"),
            _ => assert_eq!(calls, 0, "{name} calls Groth16 prove directly instead of crate::prove"),
        }
        // The setup seed feeds only `export::setup`.
        let uses = src.matches("seed_from_u64(SETUP_SEED)").count();
        if name == "export.rs" {
            assert_eq!(uses, 1, "SETUP_SEED used outside setup()");
            let s = src.find("pub fn setup(").unwrap();
            let setup_body = &src[s..s + src[s..].find("\n}\n").unwrap()];
            assert!(setup_body.contains("seed_from_u64(SETUP_SEED)"));
        } else {
            assert_eq!(uses, 0, "{name} uses SETUP_SEED");
        }
    }
}

#[test]
fn zk3_proofs_are_not_those_of_any_seeded_prover() {
    // Behavioural check: a proof from crate::prove equals none made with a StdRng seeded by the setup seed or by
    // small seeds (what a "deterministic for tests" prover would use).
    let (pk, _) = export::setup();
    let w = export::example();
    let ours = bytes_of_proof(&prove(&pk, w.clone()).unwrap());
    let seeds = [export::SETUP_SEED].into_iter().chain(0..16);
    for seed in seeds {
        let seeded = Groth16::<Bls12_381>::prove(&pk, w.clone(), &mut StdRng::seed_from_u64(seed)).unwrap();
        assert_ne!(ours, bytes_of_proof(&seeded), "proof equals the one from seed {seed}");
    }
}
