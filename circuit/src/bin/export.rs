//! Writes circuit/vectors/withdraw.json and Smoke/Withdraw.lean (rule CR7). Run from circuit/: `cargo run --bin export`.
fn main() {
    let (json, lean) = shielded_pool_circuit::export::generate();
    let dir = env!("CARGO_MANIFEST_DIR");
    std::fs::write(format!("{dir}/vectors/withdraw.json"), json).unwrap();
    std::fs::write(format!("{dir}/../Smoke/Withdraw.lean"), lean).unwrap();
    println!("wrote circuit/vectors/withdraw.json and Smoke/Withdraw.lean");
}
