#!/bin/sh
# Fails if a frozen theorem statement changed.
# Frozen 2026-12-08 by owner approval. scripts/frozen.sha256 may only be regenerated after a new owner approval.
#   Fully frozen: the model, the properties, the buggy rules, the examples and non-vacuity obligations, the vault spec.
#   Pool/Theorems.lean: only the statements (each `theorem` up to `:= by`) are frozen; proofs replace the `sorry`s.
set -eu
cd "$(dirname "$0")/.."
statements() {
  awk '/^theorem /{on=1} on { if (index($0, ":= by")) { sub(/:= by.*/, ":= by"); print; on=0 } else print }' Pool/Theorems.lean
}
current() {
  sha256sum Pool/Model.lean Pool/Spec.lean Pool/Buggy.lean Pool/Examples.lean Vault/Spec.lean
  statements | sha256sum | sed 's|  -$|  Pool/Theorems.lean#statements|'
}
if [ "${1:-}" = "--print" ]; then current; exit 0; fi
current | diff -u scripts/frozen.sha256 - && echo "frozen statements: unchanged"
