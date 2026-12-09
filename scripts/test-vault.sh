#!/bin/sh
# Runs tests/vault.test.ts against a fresh solana-test-validator (no mocks). The validator gets two copies of
# build/vault.so at genesis (upgrades disabled): the vault under test, and another program for fake vaults.
# Its ledger lives in a temporary folder; its ports avoid the default 8899 so another validator can keep running.
# Needs: build/vault.so (scripts/prove-bytecode.sh or lake exe lean-svm build), solana-test-validator, node >= 24,
# and `npm ci` in tests/.
set -eu
cd "$(dirname "$0")/.."
so=${SO:-build/vault.so}
[ -f "$so" ] || { echo "$so missing" >&2; exit 1; }
port=${RPC_PORT:-18899}
ledger=$(mktemp -d)
ids=$(cd tests && node -e "import('@solana/web3.js').then(w => console.log(w.Keypair.generate().publicKey.toBase58(),
  w.Keypair.generate().publicKey.toBase58()))")
set -- $ids
solana-test-validator --reset --quiet --ledger "$ledger" --rpc-port "$port" --faucet-port $((port + 1001)) \
  --gossip-port $((port + 3)) --dynamic-port-range $((port + 201))-$((port + 401)) \
  --upgradeable-program "$1" "$so" none --upgradeable-program "$2" "$so" none > "$ledger/out.log" 2>&1 &
v=$!
# Exit with the tests' status, not that of waiting for the killed validator (143).
trap 'st=$?; kill $v 2>/dev/null || true; wait $v 2>/dev/null || true; rm -rf "$ledger"; exit $st' EXIT
i=0
until solana -u "http://127.0.0.1:$port" cluster-version > /dev/null 2>&1; do
  i=$((i + 1)); [ $i -lt 120 ] || { cat "$ledger/out.log"; exit 1; }; sleep 1
done
echo "solana-test-validator $(solana -u "http://127.0.0.1:$port" cluster-version); vault $1, other $2"
RPC="http://127.0.0.1:$port" VAULT_ID=$1 OTHER_ID=$2 node --test --test-concurrency=1 tests/vault.test.ts
