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

### Devnet run (2026-12-10, devnet 4.5.0-rc.1, epoch 1230, tag v0.2.1 = `e5773aa`)

| | vault | pool |
|---|---|---|
| program ID | [`C4PWbJmj9SDTrJDoGzeezrEE8GaNeYFEmrU9hgrhT5zu`](https://explorer.solana.com/address/C4PWbJmj9SDTrJDoGzeezrEE8GaNeYFEmrU9hgrhT5zu?cluster=devnet) | [`4KZ9ExNF1ghGc8r6BUQQBgog26ESfZRQFAr9uLWte3Uk`](https://explorer.solana.com/address/4KZ9ExNF1ghGc8r6BUQQBgog26ESfZRQFAr9uLWte3Uk?cluster=devnet) |
| deploy (slot) | [`5431kF6h…`](https://explorer.solana.com/tx/5431kF6h5p6FEZXsspFsED7fsJQsjUMXgw5jDtu79ufLyKtjh4gUyffXKDZedS81Ydszcm7DGyX3TCGXqpmJK7A9?cluster=devnet) (531591509) | [`q3Phkeqq…`](https://explorer.solana.com/tx/q3Phkeqq55M5eAcyWVztdui6sVEPC2MWQrJxGGBx6ZbADkWwezYFDj6kZZ1uuRMJ4LkHF5KU8LexmZ7nQoynG7F?cluster=devnet) (531591571) |
| upgrade authority (not frozen) | `Cm48nXA5fuhQFNhnHm3TyutbjvRD6WeyZ57jg4R3aZkg` | same |
| `solana-verify get-program-hash` | `2afc359f…a78a` = §2 | `f190d5b6…a494` = §2 |
| verified-build upload (`verify-from-repo`, slot) | [`27Vo6ZMF…`](https://explorer.solana.com/tx/27Vo6ZMFbBxsRLkcCrT7R1sUd3BWgskJDEvYm8SN5cTUz1G6kunqC6hHJgpdCC6UkPfAyGtUyuSDqao1LSqGFWmZ?cluster=devnet) (531594376) | [`34Arze58…`](https://explorer.solana.com/tx/34Arze585fg5KDTUbEHEXMD4MkY9ue7SXitVn6Uc6dBEKju2f9Z2EyKFcvBvoW3ZsqyWYqfQjuZZhXsby7kFAHhC?cluster=devnet) (531596206) |
| remote verification (OtterSec) | verified 2026-12-10 16:16 UTC, commit `e5773aa` ([status](https://verify-devnet.osec.io/status/C4PWbJmj9SDTrJDoGzeezrEE8GaNeYFEmrU9hgrhT5zu), [job](https://verify-devnet.osec.io/job/8b5938d0-c5b7-4c68-ad47-8f9ae9801a24)) | verified 2026-12-10 16:20 UTC, commit `e5773aa` ([status](https://verify-devnet.osec.io/status/4KZ9ExNF1ghGc8r6BUQQBgog26ESfZRQFAr9uLWte3Uk), [job](https://verify-devnet.osec.io/job/c6d74625-f0ca-46f8-b5cb-a4df0df04937)) |

`verify-from-repo` rebuilt each program from `e5773aa` in the pinned image; for both, the hash of the rebuild equalled
the on-chain hash before the upload was confirmed. OtterSec's devnet verifier rebuilt both from the same commit
and reports the same hashes (`is_verified: true`); a first submission the same day got 503/504 from the service. The deployer is a fresh devnet-only key; no other key was used.

Smoke run (`node tests/devnet-smoke.ts`, all checks passed, including S0 for both programs; the pool account was
created at the cluster minimum, 1,689,200 lamports; the payer spent 7,201,200 lamports):

| step | what | result | CU | transaction |
|---|---|---|---:|---|
| S1 | create 32-byte account owned by C4PWbJmj… | ok | 150 | [`2P5EzkkJ…`](https://explorer.solana.com/tx/2P5EzkkJZnsA7W8TxJzwuxretXJAyhUyAwcpGLkqU4RYpDdmuBEdM9fDkp7VFWdrnxT3YLRZAmSFo3AtF8Dgxet5?cluster=devnet) |
| S1 | vault init | ok | 72 | [`iU8prFQa…`](https://explorer.solana.com/tx/iU8prFQaXiHFm417NJPnp4BCLMmqU2VCJKoAQKSJKH9KESvmVjQMmHz9WGvdGUabfdf8cPmoP5qKeHkm871EDpq?cluster=devnet) |
| S1 | fund the owner key (so it can be written to) | ok | 150 | [`wZyd175K…`](https://explorer.solana.com/tx/wZyd175KB7YNBw8Tw3tiL8TtmjxtQFX8kRA3mp1mXCQbtXvq3LZroGUj7tseNFPD53GjBS8zv87anoZukWfTY76?cluster=devnet) |
| S1 | vault withdraw 0.005 SOL by the owner | ok | 86 | [`AVQ1g32v…`](https://explorer.solana.com/tx/AVQ1g32vjvTh1FhQuDZTkm4ExnJVoHXm1sWYt3PoTo9MkMy51wPnrZzuH8FjKHWTo8AjUJBFYvbrNdu5eugAVst?cluster=devnet) |
| S2 | vault withdraw signed by another key (must fail) | `{"InstructionError":[0,{"Custom":1}]}` | 69 | [`3P7t7wfE…`](https://explorer.solana.com/tx/3P7t7wfESzUyBxAd9iXy25cuuiqwvvj93wwUf4HqtFzweivk6xTDaNAcUuuCqSeXy6mS9qvzVeGLrwmZnXdD5HJN?cluster=devnet) |
| S3 | create 528-byte account owned by 4KZ9ExNF… | ok | 150 | [`2HgvP2Bu…`](https://explorer.solana.com/tx/2HgvP2BuKAeMhEPFoHEZdMEmutLrCH4GqYsaRa3Yupw22DEUsiyg72ryu2DjEwxyPp4NA9fWLEwtZVQ6oawJHqHM?cluster=devnet) |
| S3 | pool deposit | ok | 1,458 | [`3BRD8TUe…`](https://explorer.solana.com/tx/3BRD8TUeBmDLGDMxgPoQqNSgfBqiNYj2ZNZXWnFTrrXKD1RQq8x4pynbMgFSLAFn9dwtYYpuj14FAgaUmSxY6MSo?cluster=devnet) |
| S3 | pool deposit (2nd note) | ok | 1,474 | [`64A98LSa…`](https://explorer.solana.com/tx/64A98LSaPNHzqTrqGF4dKedfxSeySvuyq3Dn1taDaacvv26pT9F1NUcdkUdPf2FsvweQfiFyvBMojiVdkgxkRgVh?cluster=devnet) |
| S4 | pool withdraw with a fresh proof | ok | 124,412 | [`4r7Kwdvj…`](https://explorer.solana.com/tx/4r7KwdvjMfMnF6pYFq6UbYHn9JLPL8V2ijgzvpCz5gsnjYDavZEyCgv8HWJZTmJWcrSX1C1Df7BR2Qc2kKEVUpZN?cluster=devnet) |
| S5 | the same withdrawal again (must fail) | `{"InstructionError":[1,{"Custom":8}]}` | 261 | [`3CseKVHb…`](https://explorer.solana.com/tx/3CseKVHbe5saCHdTQCUU93son4T6pMqB9awjVZiRvUrKp9VMiMbUcuE4ZS1zMoFgi1Gpw97wPKn7Wb3ce24vmajE?cluster=devnet) |
| S4 | pool withdraw of the 2nd note | ok | 124,428 | [`31eKYUyd…`](https://explorer.solana.com/tx/31eKYUydWWkENjhEChhzUS5WaQKpMfD1toqDnJwdzeQCpqvi1EQwLv2fUzkyy5DdRS1SoQFJco8TFBz12N8KMVpL?cluster=devnet) |
| end | return 6000000 lamports to the payer | ok | 150 | [`5cy9G1si…`](https://explorer.solana.com/tx/5cy9G1siKqdz4iXG36SQ6jKfLtkJvUMir6CPsSEVKsJ5NGYw7a8UkQBZrEDb2wkFKsGPDbpBHoCA2P7RDHzgMSL5?cluster=devnet) |
| end | return 200000000 lamports to the payer | ok | 150 | [`5AVGMVJE…`](https://explorer.solana.com/tx/5AVGMVJEtGtfAQurFPms5j42jgfXWg9QyXe5JvUrtU1inCik1u8mkAcuPW2jkf8VmzCyQYV3QvoECNe4MgPtRK1Q?cluster=devnet) |

The CU column is per transaction. Each pool withdrawal also carries a compute-budget instruction (150 CU), so the
first withdrawal's program cost is 124,262 CU, as on the local validator; the second (another proof, index and
count) 124,278 CU.

## 6. Listing on Lean Proofs (proofs.leanclient.app)

Listed on 2026-12-10 (`POST https://lpm-api-production.up.railway.app/api/programs`, cluster `devnet`, link
`https://github.com/wali-hu/lean-shielded-pool/blob/main/docs/DEVNET.md`, so this file keeps its name and place),
with these texts (no claim words; name ≤ 48 characters, description ≤ 280). A listing's texts cannot be changed by
listing again.

- **lean-shielded-pool vault (devnet demo)**: "Devnet only, test SOL only. The vault of lean-shielded-pool, in Lean 4:
  init, then the stored owner withdraws. Its bytecode is proven to refine its Lean source. Unaudited. The pool beside
  it uses a demo trusted setup: anyone can forge withdrawal proofs."
- **lean-shielded-pool pool (devnet demo)**: "Devnet only, test SOL only. Demo trusted setup: anyone can forge
  withdrawal proofs and take every deposit. Shielded pool in Lean 4, Groth16 over BLS12-381. The withdraw rules are
  proven for the Lean source, not for the deployed bytecode. Unaudited."

| | vault | pool |
|---|---|---|
| page | [`/p/C4PWbJmj…`](https://proofs.leanclient.app/p/C4PWbJmj9SDTrJDoGzeezrEE8GaNeYFEmrU9hgrhT5zu/devnet) | [`/p/4KZ9ExNF…`](https://proofs.leanclient.app/p/4KZ9ExNF1ghGc8r6BUQQBgog26ESfZRQFAr9uLWte3Uk/devnet) |
| listed (UTC) | 17:07:58 | 17:08:07 |
| code read by the site (sha256, trailing zeros removed) | `2afc359f…a78a` = §2 | `f190d5b6…a494` = §2 |
| upgrade authority (site's reading) | `Cm48nXA5…aZkg`, upgradeable | same |
| tier / build match | listed / none | listed / none |

"Build match: none" is Lean Proofs' own check: it compares the chain bytes with the `program.so` of a proof package
posted to Lean Proofs, and none has been posted. It is not the OtterSec verification of §5.
