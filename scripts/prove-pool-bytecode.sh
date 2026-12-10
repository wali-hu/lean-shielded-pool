#!/bin/sh
# Reproduces the pool's bytecode proof attempt from a clean clone, and records the time and peak memory of every
# stage. The steps are those of scripts/prove-bytecode.sh (the bytecode half of lean-solana-kit v0.2.0's `lsk prove`):
# build pool.so, write it as a Lean definition (spec-gen.mjs), write the refinement theorem (proof-gen.mjs), then have
# Lean check the definition (`Proof.Built.pool`) and the theorem (`Proof.pool`, by `refine_auto`).
#
# Not run in CI, and not on a 5 GB machine: there the definition alone did not elaborate in 50 minutes (Lean at
# 4.30 GB). Measured numbers and the machine-size estimate: docs/UPSTREAM-ISSUES.md. Expected result with lsk v0.2.0,
# however large the machine: NOT PROVEN at the latest where the program calls sol_curve_group_op /
# sol_curve_pairing_map, which lsk's sBPF model does not have (the draft issue in the same file).
#
# Usage: scripts/prove-pool-bytecode.sh [REV] [WORKDIR]
#   REV      commit or tag of github.com/wali-hu/lean-shielded-pool (default: main)
#   WORKDIR  an empty or missing directory (default: a new mktemp -d); the clone and the logs go there
# Needs: git, elan (the toolchain is read from lean-toolchain), node >= 24, GNU time (/usr/bin/time).
# Environment: LEAN_NUM_THREADS (default 1, as for every run recorded so far).
set -eu
rev=${1:-main}
work=${2:-$(mktemp -d)}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
[ -x /usr/bin/time ] || { echo "GNU time (/usr/bin/time) missing" >&2; exit 1; }
mkdir -p "$work"
[ -z "$(ls -A "$work")" ] || { echo "$work is not empty" >&2; exit 1; }
logs=$work/logs; mkdir -p "$logs"
summary=$logs/summary.txt

# One stage: its command's output goes to logs/NAME.log, its wall time and peak memory to the summary.
stage() {
  name=$1; shift
  echo "== $name: $*"
  if /usr/bin/time -f "%e s wall, %M KB peak RSS" -o "$logs/$name.time" "$@" > "$logs/$name.log" 2>&1; then st=ok
  else st="FAILED ($?)"; fi
  printf '%-14s %-12s %s\n' "$name" "$st" "$(cat "$logs/$name.time" | tail -1)" | tee -a "$summary"
  [ "$st" = ok ]
}

{
  echo "machine: $(nproc) CPUs, $(awk '/MemTotal/ {printf "%.1f GB", $2 / 1048576}' /proc/meminfo) RAM, $(uname -sr)"
  echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS; started $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} | tee "$summary"

git clone -q https://github.com/wali-hu/lean-shielded-pool.git "$work/repo"
cd "$work/repo"
git checkout -q "$rev"
echo "rev: $(git rev-parse HEAD) ($rev)" | tee -a "$summary"
pk=.lake/packages/lean-solana-kit

stage build-lib    lake build Pool.Program
mkdir -p build Proof/Built
stage compile      lake exe lean-svm build Pool.Program PoolProgram.entrypoint -o build/pool.so
echo "pool.so: $(sha256sum build/pool.so | cut -c1-64), $(wc -c < build/pool.so) bytes" | tee -a "$summary"
stage spec-gen     sh -c "node $pk/scripts/spec-gen.mjs build/pool.so pool > Proof/Built/pool.lean"
echo "Proof/Built/pool.lean: $(wc -l < Proof/Built/pool.lean) lines" | tee -a "$summary"
stage proof-gen    sh -c "BUILT_DIR=Proof/Built node $pk/scripts/proof-gen.mjs pool Pool.Program PoolProgram > Proof/pool.lean"
# The stage that ran out of memory on 5 GB: Lean checking the build as a definition.
stage built-def    lake build Proof.Built.pool || { echo "bytecode: NOT PROVEN (Proof.Built.pool did not check; $logs/built-def.log)"; exit 1; }
# refine_auto: the build refines PoolProgram.entrypoint. Never reached so far.
stage refine       lake build Proof.pool || { echo "bytecode: NOT PROVEN (refine_auto failed; $logs/refine.log)"; exit 1; }
printf 'import Proof.pool\n#print axioms Spec.Auto.pool_refines\n' > build/pool-axioms.lean
stage axioms       lake env lean build/pool-axioms.lean
cat "$logs/axioms.log"
bad=$(tr -d '\n' < "$logs/axioms.log" | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
[ -z "$bad" ] || { echo "bytecode: NOT PROVEN (rests on more than the three standard axioms: $bad)"; exit 1; }
echo "bytecode: PROVEN (Spec.Auto.pool_refines : the build refines PoolProgram.entrypoint; sBPF model tested against Agave, not proven equal; no compute meter)"
