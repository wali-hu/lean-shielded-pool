#!/bin/sh
# Runs tests/pool.test.ts (SPEC §4.6, PR1–PR9) against a fresh solana-test-validator (no mocks). The validator gets
# two copies of build/pool.so at genesis (upgrades disabled): the pool under test, and another program for pools
# it does not own. Proofs come from circuit/'s `pool` binary (built here). Ports avoid the default 8899.
# Needs: build/pool.so (lake exe lean-svm build Pool.Program PoolProgram.entrypoint -o build/pool.so),
# cargo, solana-test-validator, node >= 24, and `npm ci` in tests/.
set -eu
cd "$(dirname "$0")/.."
so=${SO:-build/pool.so}
[ -f "$so" ] || { echo "$so missing" >&2; exit 1; }
(cd circuit && cargo build --release --locked --quiet --bin pool)
port=${RPC_PORT:-18899}
ledger=$(mktemp -d)
fixture=$(mktemp -d)   # not under the ledger: --reset clears that
ids=$(cd tests && node -e "import('@solana/web3.js').then(w => console.log(w.Keypair.generate().publicKey.toBase58(),
  w.Keypair.generate().publicKey.toBase58()))")
set -- $ids
# PR9 (test only): pools the program cannot produce, loaded at genesis (tests/preload-pool.ts), each with 2 notes
# outstanding: 1 lamport short of 2 x denom (must fail), and today's mainnet/devnet rent-exempt minimum for 528
# bytes (1,689,200 lamports, SIMD-0437 stage 3) + 2 x denom (must withdraw).
denom=100000000
under=$(node tests/preload-pool.ts "$1" "$fixture/underfunded.json" $((2 * denom - 1)))
lowrent=$(node tests/preload-pool.ts "$1" "$fixture/lowrent.json" $((1689200 + 2 * denom)))
solana-test-validator --reset --quiet --ledger "$ledger" --rpc-port "$port" --faucet-port $((port + 1001)) \
  --gossip-port $((port + 3)) --dynamic-port-range $((port + 201))-$((port + 401)) \
  --upgradeable-program "$1" "$so" none --upgradeable-program "$2" "$so" none \
  --account - "$fixture/underfunded.json" --account - "$fixture/lowrent.json" > "$fixture/out.log" 2>&1 &
v=$!
# Exit with the tests' status, not that of waiting for the killed validator (143).
trap 'st=$?; kill $v 2>/dev/null || true; wait $v 2>/dev/null || true; rm -rf "$ledger" "$fixture"; exit $st' EXIT
i=0
until solana -u "http://127.0.0.1:$port" cluster-version > /dev/null 2>&1; do
  i=$((i + 1)); [ $i -lt 120 ] || { cat "$fixture/out.log"; exit 1; }; sleep 1
done
echo "solana-test-validator $(solana -u "http://127.0.0.1:$port" cluster-version); pool $1, other $2"
RPC="http://127.0.0.1:$port" POOL_ID=$1 OTHER_ID=$2 UNDERFUNDED="$under" LOWRENT="$lowrent" node --test --test-concurrency=1 tests/pool.test.ts
