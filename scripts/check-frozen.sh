#!/bin/sh
# Fails if a frozen theorem statement changed.
# scripts/frozen.sha256 may only be regenerated after a new owner approval.
#   2026-12-08 (owner approval): the model, the properties, the buggy rules, the examples and non-vacuity obligations,
#     the vault spec. Pool/Theorems.lean: only the statements (each `theorem` up to `:= by`); proofs replace `sorry`s.
#   2026-12-09 (owner approval): refinement R (Pool/Refinement.lean), its buggy handler and its non-vacuity
#     obligations. Pool/RefinementTheorems.lean: only the statements.
set -eu
cd "$(dirname "$0")/.."
statements() {
  awk '/^theorem /{on=1} on { if (index($0, ":= by")) { sub(/:= by.*/, ":= by"); print; on=0 } else print }' "$1"
}
current() {
  sha256sum Pool/Model.lean Pool/Spec.lean Pool/Buggy.lean Pool/Examples.lean Vault/Spec.lean
  statements Pool/Theorems.lean | sha256sum | sed 's|  -$|  Pool/Theorems.lean#statements|'
  sha256sum Pool/Refinement.lean Pool/RefinementBuggy.lean Pool/RefinementExamples.lean
  statements Pool/RefinementTheorems.lean | sha256sum | sed 's|  -$|  Pool/RefinementTheorems.lean#statements|'
}
if [ "${1:-}" = "--print" ]; then current; exit 0; fi
current | diff -u scripts/frozen.sha256 - && echo "frozen statements: unchanged"
