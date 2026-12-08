#!/bin/sh
# Fails unless every result listed in scripts/axioms.lean (P1-P4, nv1a-nv4b, R's non-vacuity) is sorry-free and
# depends only on Lean's standard axioms (a subset of propext, Classical.choice, Quot.sound).
set -eu
cd "$(dirname "$0")/.."
out=$(LEAN_NUM_THREADS=1 lake env lean scripts/axioms.lean) || { echo "$out"; echo "axioms: FAIL (scripts/axioms.lean did not check)"; exit 1; }
echo "$out"
total=$(grep -c '^#print axioms' scripts/axioms.lean)
# Each line must list only standard axioms (any subset, in Lean's order).
ok=$(printf '%s\n' "$out" | grep -cE "(depends on axioms: \[(propext)?(, )?(Classical\.choice)?(, )?(Quot\.sound)?\]|does not depend on any axioms)$" || true)
lines=$(printf '%s\n' "$out" | grep -c . || true)
if [ "$ok" -ne "$total" ] || [ "$lines" -ne "$total" ]; then
  echo "axioms: FAIL ($ok/$total use only the standard axioms)"; exit 1
fi
echo "axioms: $ok/$total use only standard axioms (propext, Classical.choice, Quot.sound)"
