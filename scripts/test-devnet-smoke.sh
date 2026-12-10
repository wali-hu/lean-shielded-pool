#!/bin/sh
# Dry run of tests/devnet-smoke.ts against a fresh solana-test-validator (no mocks): build/vault.so and build/pool.so
# as upgradeable programs whose upgrade authority is a throwaway keypair made here, which also pays (funded at
# genesis). Everything lives in a temporary folder that is removed on exit. Ports avoid the default 8899.
# Needs: build/vault.so, build/pool.so, circuit/target/release/pool, solana-test-validator, node >= 24, and
# `npm ci` in tests/.
set -eu
cd "$(dirname "$0")/.."
for f in build/vault.so build/pool.so circuit/target/release/pool; do [ -f "$f" ] || { echo "$f missing" >&2; exit 1; }; done
port=${RPC_PORT:-18899}
tmp=$(mktemp -d)
solana-keygen new --no-bip39-passphrase --silent --force -o "$tmp/payer.json" > /dev/null
payer=$(solana-keygen pubkey "$tmp/payer.json")
ids=$(cd tests && node -e "import('@solana/web3.js').then(w => console.log(w.Keypair.generate().publicKey.toBase58(),
  w.Keypair.generate().publicKey.toBase58()))")
set -- $ids
solana-test-validator --reset --quiet --ledger "$tmp/ledger" --rpc-port "$port" --faucet-port $((port + 1001)) \
  --gossip-port $((port + 3)) --dynamic-port-range $((port + 201))-$((port + 401)) --mint "$payer" \
  --upgradeable-program "$1" build/vault.so "$payer" --upgradeable-program "$2" build/pool.so "$payer" \
  > "$tmp/out.log" 2>&1 &
v=$!
trap 'st=$?; kill $v 2>/dev/null || true; wait $v 2>/dev/null || true; rm -rf "$tmp"; exit $st' EXIT
i=0
until solana -u "http://127.0.0.1:$port" cluster-version > /dev/null 2>&1; do
  i=$((i + 1)); [ $i -lt 120 ] || { cat "$tmp/out.log"; exit 1; }; sleep 1
done
echo "solana-test-validator $(solana -u "http://127.0.0.1:$port" cluster-version); vault $1, pool $2"
node tests/devnet-smoke.ts --keypair "$tmp/payer.json" --vault "$1" --pool "$2" --rpc "http://127.0.0.1:$port"
