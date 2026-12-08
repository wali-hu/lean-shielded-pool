#!/bin/sh
# Runs tests/groth16-smoke.test.ts (Phase 4c step 1) against a fresh solana-test-validator (no mocks): build/groth16_smoke.so
# is loaded at genesis and checks the Foundation's BLS12-381 Groth16 vector through the SIMD-0388 syscalls.
# Prints the SIMD-0388 feature status first. Ports avoid the default 8899.
# Needs: build/groth16_smoke.so (lake exe lean-svm build Smoke.Groth16 Smoke.Groth16.entrypoint -o build/groth16_smoke.so),
# solana-test-validator, node >= 24, and `npm ci` in tests/.
set -eu
cd "$(dirname "$0")/.."
so=${SO:-build/groth16_smoke.so}
[ -f "$so" ] || { echo "$so missing" >&2; exit 1; }
port=${RPC_PORT:-18899}
ledger=$(mktemp -d)
id=$(cd tests && node -e "import('@solana/web3.js').then(w => console.log(w.Keypair.generate().publicKey.toBase58()))")
solana-test-validator --reset --quiet --ledger "$ledger" --rpc-port "$port" --faucet-port $((port + 1001)) \
  --gossip-port $((port + 3)) --dynamic-port-range $((port + 201))-$((port + 401)) \
  --upgradeable-program "$id" "$so" none > "$ledger/out.log" 2>&1 &
v=$!
trap 'kill $v 2>/dev/null; wait $v 2>/dev/null; rm -rf "$ledger"' EXIT
i=0
until solana -u "http://127.0.0.1:$port" cluster-version > /dev/null 2>&1; do
  i=$((i + 1)); [ $i -lt 120 ] || { cat "$ledger/out.log"; exit 1; }; sleep 1
done
echo "solana-test-validator $(solana -u "http://127.0.0.1:$port" cluster-version); smoke program $id"
solana -u "http://127.0.0.1:$port" feature status b1sgUiJ3qu7hYm3tNDyyqZNQd6gLGJmJppnLNa93PCQ | head -2
RPC="http://127.0.0.1:$port" SMOKE_ID=$id node --test --test-concurrency=1 tests/groth16-smoke.test.ts
