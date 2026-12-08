#!/bin/sh
# Fails unless every pool theorem (P1-P4, nv1a-nv4b) is sorry-free and depends only on Lean's three standard axioms.
set -eu
cd "$(dirname "$0")/.."
out=$(LEAN_NUM_THREADS=1 lake env lean scripts/axioms.lean)
echo "$out"
expected="depends on axioms: [propext, Classical.choice, Quot.sound]"
n=$(printf '%s\n' "$out" | grep -cF "$expected" || true)
if [ "$n" -ne 12 ] || printf '%s\n' "$out" | grep -vF "$expected" | grep -q .; then
  echo "axioms: FAIL ($n/12 with only the standard three)"; exit 1
fi
echo "axioms: 12/12 use only propext, Classical.choice, Quot.sound"
