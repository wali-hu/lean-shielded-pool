# Devnet deployment (demo)

> **Devnet only. Test SOL only. Demo trusted setup: anyone can forge withdrawal proofs and take every deposit.**
> The pool's verifying key comes from a demo Groth16 setup with a public seed (`circuit/`, SPEC T5): anyone can
> rebuild its secret values and prove anything. Unaudited.
> Nothing here is frozen: both programs keep their upgrade authority (the owner's deployer key).

What runs where: `build/vault.so` (Vault/Program.lean) and `build/pool.so` (Pool/Program.lean), built from tag
v0.2.1's sources. What is proven about them is in the README (status table) and `docs/SPEC.md` §5. In short: the
vault's bytecode is proven to refine its source; the pool's withdraw rules are proven for the Lean source, not for
`pool.so`.

## 1. Pre-deploy checks (2026-12-10, devnet 4.5.0-rc.1, epoch 1230)

| check | result |
|---|---|
| SIMD-0388 BLS12-381 syscalls (`b1sgUiJ3qu7hYm3tNDyyqZNQd6gLGJmJppnLNa93PCQ`) | active since epoch 1059 (mainnet: since 986) |
| sBPF v3 deploys (SIMD-0178/0189/0377, `5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC`) | active since epoch 1069 |
| SIMD-0500: no new v0–v2 deploys | active since epoch 1224 (our programs are v3) |
| SIMD-0433: program data set to the ELF's length | active since epoch 1223 |
| Rent | **2,575 lamports a byte** (SIMD-0437-3, active since epoch 1222; mainnet: since epoch 1110) |
| Pool account (528 bytes): cluster minimum | 1,689,200 lamports (v0.2.0's hard-coded `rentPool` was 4,565,760) |
| Program data rent: vault (2,080 + 45 bytes) / pool (41,352 + 45 bytes) | 0.005801475 / 0.106926875 SOL |
| Program accounts (36 bytes) | 0.0004223 SOL each |

**Consequence of the rent change (PR9, SPEC §5).** v0.2.0's withdraw also required a hard-coded `rentPool`
(4,565,760), so a pool created at today's minimum refused every withdrawal (custom 11) until topped up. From v0.2.1
the check is `lamports ≥ denom × (deposits − withdrawals)` and rent is left to the runtime; this deployment runs
v0.2.1. The smoke run creates its pool at the cluster's minimum and withdraws every note (S3–S5).

A deployer needs about 0.25 test SOL for both programs: the program data rent above, plus the same again held by
the upload buffer during a deploy (returned when the deploy completes), plus fees. The smoke run needs about
0.35 SOL, most of which comes back.

## 2. Reproducible build (Lean Verify)

`verify/vault/` and `verify/pool/` are what [Lean Verify](https://github.com/MidTermDev/lean-Solana-client#verify-your-lean-program)
writes with `init` (one directory per program, since `init` writes one): a build command and the two Cargo files
solana-verify looks for, with no Rust in them. In the image `ghcr.io/midtermdev/lean-verify:4.36.0`, solana-verify's
`cargo build-sbf` runs that build command: `lake build` (every proof in the repository is checked first; a failing
proof leaves nothing to match) and then `lake exe lean-svm build`, as in the README.

Checked twice (2026-12-10), each time in a fresh clone of `e62b06a` with `verify/` added, in the image pinned by
digest (`sha256:5f780b7f…e6ae381`), with `cargo build-sbf -- --manifest-path verify/<name>/Cargo.toml` (what
solana-verify runs). The first build did vault then pool, the second pool then vault; both gave the same bytes as the
local build:

| program | sha256 of the `.so` | solana-verify hash (trailing zeros removed) | size |
|---|---|---|---|
| vault | `2ef29bc7bdc765ea82f41ccb04c1365ea2aa1ef918644f853a52aad05bb7716b` | `2afc359f7b79cb60a83350ed50d3ae397adcbbfa879aa0f49d22dda68002a78a` | 2,080 bytes |
| pool | `89ecf1b2003fa6018d73768cb02b5b72dc34de2889fe47d70c0acbe2dbdf7392` | `f190d5b65c0a952760b614e70db094e5e62dfc5f6052c16185de221c6db2a494` | 41,352 bytes |

The first program built in each clone takes about 7 minutes (`lake build`, every proof); the second reuses that
build and takes seconds.

## 3. Deploy (the owner runs this; no key reaches the agent)

Run from an up-to-date clone (`git pull`), with the toolchain from the README. Key files stay in
`~/.config/solana/`; the agent never reads them. Names below are examples.

```sh
K=~/.config/solana/lsp-devnet-deployer.json                 # pays, and stays the upgrade authority
solana-keygen new -o "$K"                                   # or reuse an existing devnet key
solana-keygen new --no-bip39-passphrase -o ~/.config/solana/lsp-vault-id.json   # program addresses
solana-keygen new --no-bip39-passphrase -o ~/.config/solana/lsp-pool-id.json
solana airdrop 1 "$(solana-keygen pubkey "$K")" -u devnet   # or https://faucet.solana.com (about 0.6 SOL in all)

# deploy exactly the build checked in §2
sha256sum build/vault.so build/pool.so    # 2ef29bc7…716b and 89ecf1b2…7392 (the hashes in §2)
solana program deploy build/vault.so --program-id ~/.config/solana/lsp-vault-id.json \
  --keypair "$K" --upgrade-authority "$K" -u devnet
solana program deploy build/pool.so --program-id ~/.config/solana/lsp-pool-id.json \
  --keypair "$K" --upgrade-authority "$K" -u devnet

VAULT=$(solana-keygen pubkey ~/.config/solana/lsp-vault-id.json)
POOL=$(solana-keygen pubkey ~/.config/solana/lsp-pool-id.json)
solana program show "$VAULT" -u devnet    # Authority: the deployer's address (upgradeable, not frozen)
solana program show "$POOL" -u devnet

node tests/devnet-smoke.ts --keypair "$K" --vault "$VAULT" --pool "$POOL" --out devnet-smoke.json   # §5
```

A deploy that stops half way leaves a buffer account holding its rent: `solana program show --buffers --keypair "$K"
-u devnet` lists it, `solana program close --buffers --keypair "$K" -u devnet` returns the SOL. Do not pass
`--final` and do not run `solana program set-upgrade-authority … --final`: freezing is the owner's decision, not part
of this deployment.

## 4. Verify (the owner runs this)

Rootless Docker (`~/bin`, `export PATH=$HOME/bin:$PATH DOCKER_HOST=unix:///run/user/$(id -u)/docker.sock`) and
solana-verify 0.6.1 (`cargo install solana-verify --version =0.6.1 --locked`). `IMG` pins the Lean Verify image by
digest; `COMMIT` is a pushed commit that has `verify/` and the sources of §2.

```sh
IMG=ghcr.io/midtermdev/lean-verify@sha256:5f780b7f969f4e2ec99d20d63da875690b370b39af2e24df62fb6e4dcf6ae381
REPO=https://github.com/wali-hu/lean-shielded-pool
COMMIT=$(git rev-parse HEAD)

# 1. the bytes on devnet are the build (no key needed). solana-verify hashes the program with its trailing zero
#    bytes removed, so these differ from the files' sha256 (§2 gives both)
solana-verify get-program-hash -u devnet "$VAULT"   # 2afc359f7b79cb60a83350ed50d3ae397adcbbfa879aa0f49d22dda68002a78a
solana-verify get-program-hash -u devnet "$POOL"    # f190d5b65c0a952760b614e70db094e5e62dfc5f6052c16185de221c6db2a494

# 2. rebuild from the repository in the image and record the build on chain (signed by the upgrade authority;
#    a few thousandths of a SOL of rent each). It asks before uploading: answer y only if the hashes match.
solana-verify verify-from-repo -u devnet --program-id "$VAULT" "$REPO" --commit-hash "$COMMIT" \
  --library-name vault --workspace-path verify/vault --base-image "$IMG" --keypair "$K"
solana-verify verify-from-repo -u devnet --program-id "$POOL" "$REPO" --commit-hash "$COMMIT" \
  --library-name pool --workspace-path verify/pool --base-image "$IMG" --keypair "$K"

# 3. ask OtterSec's devnet verifier (verify-devnet.osec.io) to repeat it, then read its answer
solana-verify remote submit-job -u devnet --program-id "$VAULT" --uploader "$(solana-keygen pubkey "$K")"
solana-verify remote submit-job -u devnet --program-id "$POOL" --uploader "$(solana-keygen pubkey "$K")"
curl -s "https://verify-devnet.osec.io/status/$VAULT"; curl -s "https://verify-devnet.osec.io/status/$POOL"
```

Each rebuild runs `lake build` single-threaded in the image: about 6 minutes and 3 GB of memory on this machine.

## 5. Smoke run

`node tests/devnet-smoke.ts --keypair PATH --vault VAULT_ID --pool POOL_ID --out devnet-smoke.json` checks, against
the deployed programs (it refuses any cluster but devnet):

- **S0** the program accounts hold exactly `build/vault.so` and `build/pool.so`;
- **S1** vault: init stores the owner; the owner withdraws, balances move by exactly the amount;
- **S2** vault must fail: a withdrawal signed by another key (custom 1), nothing changes;
- **S3** a pool account created at the cluster's rent-exempt minimum; two deposits, each moves exactly `denom` in;
- **S4** a withdrawal with a fresh proof pays `denom` to the recipient; after both, the pool holds exactly the minimum
  it was created with;
- **S5** must fail: the same withdrawal again while a note is left (nullifier spent, custom 8), nothing changes.

`scripts/test-devnet-smoke.sh` runs the same script against a fresh local validator, with a throwaway key.

The results of the devnet run are added here after the deploy (§3).

## 6. Listing on Lean Proofs (proofs.leanclient.app)

After §3–§5, each program is listed with cluster `devnet` and these texts (no claim words; name ≤ 48 characters,
description ≤ 280):

- **lean-shielded-pool vault (devnet demo)**: "Devnet only, test SOL only. The vault of lean-shielded-pool, in Lean 4:
  init, then the stored owner withdraws. Its bytecode is proven to refine its Lean source. Unaudited. The pool beside
  it uses a demo trusted setup: anyone can forge withdrawal proofs."
- **lean-shielded-pool pool (devnet demo)**: "Devnet only, test SOL only. Demo trusted setup: anyone can forge
  withdrawal proofs and take every deposit. Shielded pool in Lean 4, Groth16 over BLS12-381. The withdraw rules are
  proven for the Lean source, not for the deployed bytecode. Unaudited."
