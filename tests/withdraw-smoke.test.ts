// Phase 4c step 2, rule CR7 (docs/SPEC.md §4.7): one real withdraw proof made by circuit/ (arkworks, BLS12-381) is
// accepted on solana-test-validator by Smoke.Withdraw, the Lean verifier generated with the same demo key, and
// rejected when any public input is changed. Run through scripts/test-smoke.sh (WITHDRAW_ID = build/withdraw_smoke.so).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, Transaction, TransactionInstruction }
  from '@solana/web3.js';

const c = new Connection(process.env.RPC!, 'confirmed');
const PROGRAM = new PublicKey(process.env.WITHDRAW_ID!);
const payer = Keypair.generate();

const v = JSON.parse(readFileSync(new URL('../circuit/vectors/withdraw.json', import.meta.url), 'utf8'));
const PROOF = Buffer.from(v.proof, 'hex');
const INPUTS = Buffer.from(v.publicInputs, 'hex');
const N = 8;   // inputs: slot[0..8], depositCount, nullifier, recipient halves
const at = (k: number) => k * 32;

async function run(data: Buffer): Promise<{ err: unknown; cu: number }> {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }),
    new TransactionInstruction({ programId: PROGRAM, keys: [], data }));
  tx.feePayer = payer.publicKey;
  const bh = await c.getLatestBlockhash();
  tx.recentBlockhash = bh.blockhash;
  tx.sign(payer);
  const sig = await c.sendRawTransaction(tx.serialize(), { skipPreflight: true });
  await c.confirmTransaction({ signature: sig, ...bh });
  const got = await c.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
  return { err: got!.meta!.err, cu: got!.meta!.computeUnitsConsumed! - 150 };
}
const custom = (n: number) => ({ InstructionError: [1, { Custom: n }] });
const report = (name: string, r: { err: unknown; cu: number }) =>
  console.log(`CU ${name}: ${r.cu} (program only), err ${JSON.stringify(r.err)}`);
/** The proof with the public inputs changed by `f`. */
function withInputs(f: (inputs: Buffer) => void): Buffer {
  const inputs = Buffer.from(INPUTS);
  f(inputs);
  return Buffer.concat([PROOF, inputs]);
}

test('setup: fund the fee payer', async () => {
  const sig = await c.requestAirdrop(payer.publicKey, 1_000_000_000);
  await c.confirmTransaction({ signature: sig, ...(await c.getLatestBlockhash()) });
});

test('the real withdraw proof verifies (accept)', async () => {
  const r = await run(Buffer.concat([PROOF, INPUTS]));
  report('valid', r);
  assert.equal(r.err, null);
});

test('the same proof for another recipient is rejected', async () => {
  const r = await run(withInputs(i => { i[at(N + 2) + 31] ^= 1; i[at(N + 3) + 16] ^= 0x80; }));
  report('other recipient', r);
  assert.deepEqual(r.err, custom(4));
});

test('the same proof with another nullifier is rejected', async () => {
  const r = await run(withInputs(i => { i[at(N + 1) + 31] ^= 1; }));
  report('other nullifier', r);
  assert.deepEqual(r.err, custom(4));
});

test('the same proof against a changed commitment list or deposit count is rejected', async () => {
  const slot = await run(withInputs(i => { i[at(3) + 31] = 1; }));   // a 4th deposit after proving (stale list)
  report('stale list', slot);
  assert.deepEqual(slot.err, custom(4));
  const count = await run(withInputs(i => { i[at(N) + 31] += 1; }));
  report('other deposit count', count);
  assert.deepEqual(count.err, custom(4));
});

test('a recipient half or nullifier at or above r is refused before any curve call', async () => {
  const R = Buffer.from('73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001', 'hex');
  for (const k of [N + 1, N + 2, N + 3]) {   // nullifier, recipient[0..16], recipient[16..32]
    const r = await run(withInputs(i => { R.copy(i, at(k)); }));
    assert.deepEqual(r.err, custom(2), `input ${k}`);
  }
});
