#!/bin/sh
# Runs tests/groth16-smoke.test.ts (Phase 4c step 1) and tests/withdraw-smoke.test.ts (step 2) against a fresh
# solana-test-validator (no mocks): build/groth16_smoke.so checks the Foundation's BLS12-381 Groth16 vector, and
# build/withdraw_smoke.so a real withdraw proof from circuit/, through the SIMD-0388 syscalls.
# Prints the SIMD-0388 feature status first. Ports avoid the default 8899.
# Needs: build/groth16_smoke.so and build/withdraw_smoke.so (lake exe lean-svm build Smoke.Groth16
# Smoke.Groth16.entrypoint -o build/groth16_smoke.so; same for Smoke.Withdraw),
# solana-test-validator, node >= 24, and `npm ci` in tests/.
set -eu
cd "$(dirname "$0")/.."
so=${SO:-build/groth16_smoke.so}
wso=${WSO:-build/withdraw_smoke.so}
for f in "$so" "$wso"; do [ -f "$f" ] || { echo "$f missing" >&2; exit 1; }; done
port=${RPC_PORT:-18899}
ledger=$(mktemp -d)
ids=$(cd tests && node -e "import('@solana/web3.js').then(w => console.log(w.Keypair.generate().publicKey.toBase58(),
  w.Keypair.generate().publicKey.toBase58()))")
set -- $ids
id=$1 wid=$2
solana-test-validator --reset --quiet --ledger "$ledger" --rpc-port "$port" --faucet-port $((port + 1001)) \
  --gossip-port $((port + 3)) --dynamic-port-range $((port + 201))-$((port + 401)) \
  --upgradeable-program "$id" "$so" none --upgradeable-program "$wid" "$wso" none > "$ledger/out.log" 2>&1 &
v=$!
# Exit with the tests' status, not that of waiting for the killed validator (143).
trap 'st=$?; kill $v 2>/dev/null || true; wait $v 2>/dev/null || true; rm -rf "$ledger"; exit $st' EXIT
i=0
until solana -u "http://127.0.0.1:$port" cluster-version > /dev/null 2>&1; do
  i=$((i + 1)); [ $i -lt 120 ] || { cat "$ledger/out.log"; exit 1; }; sleep 1
done
echo "solana-test-validator $(solana -u "http://127.0.0.1:$port" cluster-version); smoke $id, withdraw $wid"
solana -u "http://127.0.0.1:$port" feature status b1sgUiJ3qu7hYm3tNDyyqZNQd6gLGJmJppnLNa93PCQ | head -2
RPC="http://127.0.0.1:$port" SMOKE_ID=$id WITHDRAW_ID=$wid node --test --test-concurrency=1 \
  tests/groth16-smoke.test.ts tests/withdraw-smoke.test.ts
