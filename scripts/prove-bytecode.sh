#!/bin/sh
# Usage: scripts/prove-bytecode.sh NAME MODULE NAMESPACE   (e.g. vault Vault.Program Vault)
# The bytecode half of `lsk prove` (lean-solana-kit v0.2.0, bin/lsk), for a program that is not in Program.lean:
# build MODULE's NAMESPACE.entrypoint to build/NAME.so, write that build as a Lean definition, and have Lean check
# `Spec.Auto.NAME_refines` (the build refines the source) by the kit's refine_auto. The source theorems' axioms
# are checked separately (`#print axioms`).
set -eu
[ $# -eq 3 ] || { echo "usage: $0 NAME MODULE NAMESPACE" >&2; exit 2; }
n=$1 mod=$2 ns=$3
pk=.lake/packages/lean-solana-kit
lake build "$mod"
mkdir -p build Proof/Built
lake exe lean-svm build "$mod" "$ns.entrypoint" -o "build/$n.so"
sha256sum "build/$n.so"
node "$pk/scripts/spec-gen.mjs" "build/$n.so" "$n" > "Proof/Built/$n.lean"
BUILT_DIR=Proof/Built node "$pk/scripts/proof-gen.mjs" "$n" "$mod" "$ns" > "Proof/$n.lean"
if ! lake build "Proof.$n"; then
  echo "bytecode: NOT PROVEN (refine_auto failed on build/$n.so; errors above)"; exit 1
fi
printf 'import Proof.%s\n#print axioms Spec.Auto.%s_refines\n' "$n" "$n" > "build/$n-axioms.lean"
out=$(lake env lean "build/$n-axioms.lean"); echo "$out"
bad=$(echo "$out" | tr -d '\n' | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
[ -z "$bad" ] || { echo "bytecode: NOT PROVEN (rests on more than the three standard axioms: $bad)"; exit 1; }
echo "bytecode: PROVEN (Spec.Auto.${n}_refines : the build refines $ns.entrypoint; sBPF model tested against Agave, not proven equal; no compute meter)"
