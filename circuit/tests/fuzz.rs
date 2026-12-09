//! Rule CR8 (docs/SPEC.md §4.7): the must-fail rules CR2–CR6 hold for **arbitrary** witness assignments, not only
//! for assignments the honest generator computes. These tests evaluate assignments directly against the circuit's
//! own R1CS matrices (`A·z ∘ B·z = C·z`), so every witness variable (the secret, the selector bits, every Poseidon
//! round value, the range bits, the inverse behind `com ≠ 0`) can be set to anything.
//!
//! What a fuzzer can and cannot show: it searches a vanishingly small part of a space of ~2^255 per variable. It
//! finds under-constraint that is *local* (a missing booleanity, a missing range check, a selector that is not
//! forced one-hot), because the targeted cases set exactly those variables. It cannot reach an assignment that
//! needs a consistent Poseidon trace with a chosen output (a preimage of 0 for `com(x) = 0`, a second preimage for
//! `nf(x) + 1`); those rest on Poseidon itself, not on these tests.

use std::sync::OnceLock;

use ark_bls12_381::Fr;
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField, UniformRand};
use ark_relations::r1cs::{ConstraintMatrices, ConstraintSynthesizer, ConstraintSystem};
use ark_std::rand::{rngs::StdRng, Rng, SeedableRng};

use shielded_pool_circuit::{poseidon, recipient_halves, Withdraw, N};

const RECIPIENT: [u8; 32] = [
    0xaa, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0xff, 0x11, 0x12,
    0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
];
const OTHER_RECIPIENT: [u8; 32] = [0x42; 32];

const RANDOM_TRIALS: usize = 1_000;
const MUTATION_TRIALS: usize = 2_000;

fn secret(k: usize) -> Fr {
    Fr::from(1000 + 17 * k as u64)
}

/// A pool with `count` deposits (secrets `secret(0..count)`), withdrawing the note at `index` to `recipient`.
fn honest_to(count: usize, index: usize, recipient: &[u8; 32]) -> Withdraw {
    let mut slots = [Fr::from(0u64); N];
    for (k, slot) in slots.iter_mut().enumerate().take(count) {
        *slot = poseidon::com(secret(k));
    }
    Withdraw {
        slots,
        count: Fr::from(count as u64),
        nullifier: poseidon::nf(secret(index)),
        recipient: recipient_halves(recipient),
        secret: secret(index),
        index,
    }
}

fn honest(count: usize, index: usize) -> Withdraw {
    honest_to(count, index, &RECIPIENT)
}

/// The circuit's R1CS matrices (they do not depend on the statement).
fn matrices() -> &'static ConstraintMatrices<Fr> {
    static M: OnceLock<ConstraintMatrices<Fr>> = OnceLock::new();
    M.get_or_init(|| {
        let cs = ConstraintSystem::<Fr>::new_ref();
        honest(3, 1).generate_constraints(cs.clone()).unwrap();
        cs.finalize();
        cs.to_matrices().unwrap()
    })
}

/// `(1 ‖ public inputs, witness, arkworks' is_satisfied)` of the generator's trace for `w`.
fn trace(w: &Withdraw) -> (Vec<Fr>, Vec<Fr>, bool) {
    let cs = ConstraintSystem::<Fr>::new_ref();
    w.clone().generate_constraints(cs.clone()).unwrap();
    let sat = cs.is_satisfied().unwrap();
    let b = cs.borrow().unwrap();
    (b.instance_assignment.clone(), b.witness_assignment.clone(), sat)
}

fn instance(w: &Withdraw) -> Vec<Fr> {
    let mut v = vec![Fr::ONE];
    v.extend(w.public_inputs());
    v
}

fn eval(row: &[(Fr, usize)], z: &[Fr]) -> Fr {
    row.iter().map(|(c, i)| *c * z[*i]).sum()
}

/// The rows `A·z ∘ B·z = C·z` violates, for `z = instance ‖ witness`.
fn violated(instance: &[Fr], witness: &[Fr]) -> Vec<usize> {
    let m = matrices();
    assert_eq!(instance.len(), m.num_instance_variables);
    assert_eq!(witness.len(), m.num_witness_variables);
    let z: Vec<Fr> = instance.iter().chain(witness).copied().collect();
    (0..m.num_constraints).filter(|&k| eval(&m.a[k], &z) * eval(&m.b[k], &z) != eval(&m.c[k], &z)).collect()
}

fn satisfies(instance: &[Fr], witness: &[Fr]) -> bool {
    violated(instance, witness).is_empty()
}

/// A bad statement (no witness may satisfy it) and the generator's trace of the claim behind it.
struct Case {
    rule: &'static str,
    bad: Withdraw,
    /// The honest witness of the nearest valid statement.
    near: Withdraw,
}

fn cases() -> Vec<Case> {
    let mut cr2 = honest(3, 1);
    cr2.secret = secret(50); // a note not in the list
    cr2.nullifier = poseidon::nf(secret(50));

    let mut cr3 = honest(3, 2); // slot 2 holds com(secret(2)) ...
    cr3.count = Fr::from(2u64); // ... but only 2 deposits are counted

    let mut cr4 = honest(3, 1); // slot 3 holds 0, and depositCount = 4 covers it
    cr4.count = Fr::from(4u64);
    cr4.index = 3;
    cr4.secret = secret(3);
    cr4.nullifier = poseidon::nf(secret(3));

    let mut cr5 = honest(3, 1);
    cr5.nullifier = poseidon::nf(secret(1)) + Fr::ONE;

    let mut cr6a = honest(3, 1);
    cr6a.recipient[0] = Fr::from(2u64).pow([128u64]);
    let mut cr6b = honest(3, 1);
    cr6b.recipient[1] = -Fr::ONE;

    vec![
        Case { rule: "CR2 note not in the list", bad: cr2, near: honest(3, 1) },
        Case { rule: "CR3 index at depositCount", bad: cr3, near: honest(3, 2) },
        Case { rule: "CR4 claim on a 0 slot", bad: cr4, near: honest(3, 2) },
        Case { rule: "CR5 nullifier nf(x) + 1", bad: cr5, near: honest(3, 1) },
        Case { rule: "CR6 recipient half 2^128", bad: cr6a, near: honest(3, 1) },
        Case { rule: "CR6 recipient half r - 1", bad: cr6b, near: honest(3, 1) },
    ]
}

/// Where the circuit keeps the variables the targeted cases set, found in honest traces (and checked there).
struct Layout {
    x: usize,
    select: [usize; N],
    gap: [usize; 3],
    recipient: std::ops::Range<usize>,
}

fn layout() -> Layout {
    let (_, w, _) = trace(&honest(3, 1));
    // `x`, then the 8 selector bits, are the first witnesses allocated.
    assert_eq!(w[0], secret(1));
    let select: [usize; N] = std::array::from_fn(|k| 1 + k);
    for k in 0..N {
        assert_eq!(w[select[k]], if k == 1 { Fr::ONE } else { Fr::ZERO });
    }
    // The range bits of `depositCount − i − 1`: the only witnesses that differ between gap 7 and gap 0.
    let (_, w7, _) = trace(&honest(8, 0));
    let (_, w0, _) = trace(&honest(1, 0));
    let diff: Vec<usize> = (0..w7.len()).filter(|&j| w7[j] != w0[j]).collect();
    assert_eq!(diff.len(), 3, "gap bits not located");
    assert!(diff.iter().all(|&j| w7[j] == Fr::ONE && w0[j] == Fr::ZERO));
    let gap = [diff[0], diff[1], diff[2]];
    // The recipient bits are the last 256 witnesses (CR6's decomposition is allocated last), little-endian per half.
    let recipient = w.len() - 256..w.len();
    let halves = recipient_halves(&RECIPIENT);
    for (h, half) in halves.iter().enumerate() {
        let bits = half.into_bigint().to_bits_le();
        for j in 0..128 {
            assert_eq!(w[recipient.start + 128 * h + j], if bits[j] { Fr::ONE } else { Fr::ZERO });
        }
    }
    // And they move with the recipient, as the other witnesses do not.
    let (_, wo, _) = trace(&honest_to(3, 1, &OTHER_RECIPIENT));
    assert!((0..recipient.start).all(|j| wo[j] == w[j]));
    Layout { x: 0, select, gap, recipient }
}

fn special(rng: &mut StdRng) -> Fr {
    match rng.gen_range(0..6) {
        0 => Fr::rand(rng),
        1 => Fr::ZERO,
        2 => Fr::ONE,
        3 => -Fr::ONE,
        4 => Fr::from(2u64),
        _ => Fr::from(2u64).inverse().unwrap(),
    }
}

// ---------- must succeed: the checker itself ----------

#[test]
fn cr8_honest_assignments_satisfy_the_matrices() {
    for (count, index) in [(1, 0), (3, 1), (8, 7), (8, 0)] {
        let (inst, wit, sat) = trace(&honest(count, index));
        assert!(sat, "arkworks: honest ({count}, {index}) unsatisfied");
        assert!(satisfies(&inst, &wit), "matrices: honest ({count}, {index}) unsatisfied");
    }
}

#[test]
fn cr8_matrix_check_agrees_with_arkworks() {
    for case in cases() {
        let (inst, wit, sat) = trace(&case.bad);
        assert!(!sat, "{}: arkworks accepts the generator's trace", case.rule);
        assert_eq!(satisfies(&inst, &wit), sat, "{}: the two checks disagree", case.rule);
    }
}

// ---------- must fail: arbitrary assignments ----------

#[test]
fn cr8_random_witnesses_never_satisfy_a_bad_statement() {
    let mut rng = StdRng::seed_from_u64(8);
    let n = matrices().num_witness_variables;
    for case in cases() {
        let inst = instance(&case.bad);
        for _ in 0..RANDOM_TRIALS {
            let wit: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
            assert!(!satisfies(&inst, &wit), "{}: a random witness satisfies", case.rule);
        }
    }
}

#[test]
fn cr8_mutated_traces_never_satisfy_a_bad_statement() {
    let mut rng = StdRng::seed_from_u64(9);
    for case in cases() {
        let inst = instance(&case.bad);
        let bases = [trace(&case.bad).1, trace(&case.near).1];
        for base in &bases {
            assert!(!satisfies(&inst, base), "{}: an unmutated base satisfies", case.rule);
            for _ in 0..MUTATION_TRIALS {
                let mut wit = base.clone();
                for _ in 0..rng.gen_range(1..=3) {
                    let j = rng.gen_range(0..wit.len());
                    wit[j] = special(&mut rng);
                }
                assert!(!satisfies(&inst, &wit), "{}: a mutated trace satisfies", case.rule);
            }
        }
    }
}

#[test]
fn cr8_selectors_not_one_hot_never_satisfy() {
    let l = layout();
    let half = Fr::from(2u64).inverse().unwrap();
    let patterns: Vec<Vec<(usize, Fr)>> = vec![
        vec![],                                    // none set
        vec![(0, Fr::ONE), (1, Fr::ONE)],          // two set
        vec![(0, half), (1, half)],                // ½ + ½ = 1
        vec![(1, Fr::from(2u64)), (0, -Fr::ONE)],  // 2 − 1 = 1
        vec![(2, half), (3, half)],
    ];
    for case in cases() {
        let inst = instance(&case.bad);
        let (_, base, _) = trace(&case.bad);
        for p in &patterns {
            let mut wit = base.clone();
            for k in 0..N {
                wit[l.select[k]] = Fr::ZERO;
            }
            for &(k, v) in p {
                wit[l.select[k]] = v;
            }
            assert!(!satisfies(&inst, &wit), "{}: selectors {p:?} satisfy", case.rule);
        }
        // An honest member's secret under the bad claim (mix and match).
        let mut wit = base.clone();
        wit[l.x] = secret(0);
        assert!(!satisfies(&inst, &wit), "{}: another note's secret satisfies", case.rule);
    }
}

#[test]
fn cr8_range_bits_of_the_index_check_cannot_be_forged() {
    let l = layout();
    let case = cases().into_iter().find(|c| c.rule.starts_with("CR3")).unwrap();
    let inst = instance(&case.bad);
    let (_, base, _) = trace(&case.bad);
    for pattern in 0..8u32 {
        let mut wit = base.clone();
        for (j, &v) in l.gap.iter().enumerate() {
            wit[v] = if pattern >> j & 1 == 1 { Fr::ONE } else { Fr::ZERO };
        }
        assert!(!satisfies(&inst, &wit), "CR3: gap bits {pattern:03b} satisfy");
    }
    // Non-boolean: b₀ = depositCount − i − 1 = −1, b₁ = b₂ = 0 makes the weighted sum right.
    let mut wit = base.clone();
    wit[l.gap[0]] = case.bad.count - Fr::from(case.bad.index as u64) - Fr::ONE;
    wit[l.gap[1]] = Fr::ZERO;
    wit[l.gap[2]] = Fr::ZERO;
    assert!(!satisfies(&inst, &wit), "CR3: a non-boolean range bit satisfies");
}

/// Negative control: the non-boolean range-bit attack violates exactly one row, the booleanity of `b₀`; without it
/// the attack would satisfy every other constraint. So the fuzzer's targeted cases do reach a real bug of this kind.
#[test]
fn cr8_negative_control_only_booleanity_stops_the_range_attack() {
    let l = layout();
    let case = cases().into_iter().find(|c| c.rule.starts_with("CR3")).unwrap();
    let inst = instance(&case.bad);
    let (_, mut wit, _) = trace(&case.bad);
    wit[l.gap[0]] = case.bad.count - Fr::from(case.bad.index as u64) - Fr::ONE;
    wit[l.gap[1]] = Fr::ZERO;
    wit[l.gap[2]] = Fr::ZERO;
    let bad = violated(&inst, &wit);
    assert_eq!(bad.len(), 1, "expected only b₀'s booleanity to fail, got rows {bad:?}");
    let m = matrices();
    let b0 = m.num_instance_variables + l.gap[0];
    let row = bad[0];
    let vars = |r: &[(Fr, usize)]| r.iter().map(|(_, i)| *i).collect::<Vec<_>>();
    for r in [&m.a[row], &m.b[row], &m.c[row]] {
        assert!(vars(r).iter().all(|&i| i == b0 || i == 0), "row {row} is not b₀'s booleanity");
    }
}

/// `com(x)` and `nf(x)` are not variables: each is a linear combination of the last Poseidon round's variables, so
/// they cannot be set directly. What can be set: the inverse that witnesses `com(x) ≠ 0`, and any round variable.
#[test]
fn cr8_inverse_behind_com_nonzero_cannot_be_forged() {
    let mut rng = StdRng::seed_from_u64(10);
    let case = cases().into_iter().find(|c| c.rule.starts_with("CR4")).unwrap();
    let inst = instance(&case.bad);
    let (_, base, _) = trace(&case.bad);
    // ark-r1cs-std puts the constant first: the multiplier is (0 − com)⁻¹ = −com⁻¹.
    let inv = -poseidon::com(case.bad.secret).inverse().unwrap();
    let at_inv: Vec<usize> = (0..base.len()).filter(|&j| base[j] == inv).collect();
    assert_eq!(at_inv.len(), 1, "the inverse behind com ≠ 0 not located");
    for _ in 0..500 {
        let mut wit = base.clone();
        wit[at_inv[0]] = special(&mut rng);
        assert!(!satisfies(&inst, &wit), "CR4: a forged inverse satisfies");
    }
}

/// The last Poseidon round: every witness allocated between the inverse behind `com ≠ 0` and the range bits belongs
/// to `nf(x)`'s hash. Setting any 1–3 of them (the variables `nf(x)` is a combination of) never satisfies CR5's
/// bad statement.
#[test]
fn cr8_nf_hash_variables_cannot_be_steered_to_the_claim() {
    let mut rng = StdRng::seed_from_u64(11);
    let l = layout();
    let case = cases().into_iter().find(|c| c.rule.starts_with("CR5")).unwrap();
    let inst = instance(&case.bad);
    let (_, base, _) = trace(&case.bad);
    let nf_vars = l.gap[2] + 1..l.recipient.start;
    assert!(nf_vars.len() > 0, "nf(x)'s hash variables not located");
    for _ in 0..MUTATION_TRIALS {
        let mut wit = base.clone();
        for _ in 0..rng.gen_range(1..=3) {
            let j = rng.gen_range(nf_vars.clone());
            wit[j] = special(&mut rng);
        }
        assert!(!satisfies(&inst, &wit), "CR5: steered hash variables satisfy");
    }
}

#[test]
fn cr8_recipient_bits_cannot_encode_a_half_of_128_bits_or_more() {
    let l = layout();
    for case in cases().into_iter().filter(|c| c.rule.starts_with("CR6")) {
        let inst = instance(&case.bad);
        let (_, base, _) = trace(&case.bad);
        for h in 0..2 {
            let bits = l.recipient.start + 128 * h..l.recipient.start + 128 * (h + 1);
            // One non-boolean bit carrying the whole half.
            let mut wit = base.clone();
            for j in bits.clone() {
                wit[j] = Fr::ZERO;
            }
            wit[bits.start] = case.bad.recipient[h];
            if h == 0 && case.rule.ends_with("2^128") || h == 1 && case.rule.ends_with("r - 1") {
                assert!(!satisfies(&inst, &wit), "{}: a non-boolean bit satisfies", case.rule);
            }
            // All 128 bits set: 2^128 − 1, one short of 2^128.
            let mut wit = base.clone();
            for j in bits {
                wit[j] = Fr::ONE;
            }
            assert!(!satisfies(&inst, &wit), "{}: 128 one-bits satisfy", case.rule);
        }
    }
}
