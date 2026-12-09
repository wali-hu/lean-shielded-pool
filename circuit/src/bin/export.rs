//! Writes circuit/vectors/withdraw.json, Smoke/Withdraw.lean and Pool/Verifier.lean (rule CR7). Run from circuit/:
//! `cargo run --bin export`.
fn main() {
    let (json, lean) = shielded_pool_circuit::export::generate();
    let dir = env!("CARGO_MANIFEST_DIR");
    std::fs::write(format!("{dir}/vectors/withdraw.json"), json).unwrap();
    std::fs::write(format!("{dir}/../Smoke/Withdraw.lean"), lean).unwrap();
    std::fs::write(format!("{dir}/../Pool/Verifier.lean"), shielded_pool_circuit::export::pool_verifier()).unwrap();
    println!("wrote circuit/vectors/withdraw.json, Smoke/Withdraw.lean and Pool/Verifier.lean");
}
