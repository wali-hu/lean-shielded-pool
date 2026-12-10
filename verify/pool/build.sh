# Builds the program from the repository root, into "$OUT" (Lean Verify, ghcr.io/midtermdev/lean-verify).
set -e
export LEAN_NUM_THREADS=1
lake build && lake exe lean-svm build Pool.Program PoolProgram.entrypoint -o "$OUT"
