// Phase 4c step 1 (docs/RESEARCH.md §9.6 item 3): Smoke.Groth16, built with the lean-svm fork, checks the Solana
// Foundation's BLS12-381 Groth16 test vector on solana-test-validator through sol_curve_group_op and
// sol_curve_pairing_map. Run through scripts/test-smoke.sh, which loads build/groth16_smoke.so as SMOKE_ID.
// Vector: program-examples afbb92d, cryptography/bn254-to-bls12-381/groth16/after/tests/vectors/bls12_381.json
// (circuit x·y = 15, x + y = 8; public inputs 15 and 8).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, Transaction, TransactionInstruction }
  from '@solana/web3.js';

const c = new Connection(process.env.RPC!, 'confirmed');
const SMOKE = new PublicKey(process.env.SMOKE_ID!);
const payer = Keypair.generate();

const PROOF = Buffer.from('0276a27ffa67e4bb306193d49715f69932fd06dcca85a3d535d441f84fbbf9b56316851aa97fb64b7a627515e4ca42820dee59ed552b201bba256835d43518c1003c620f32e35ef916791f4286bf5785e0ee0266bf7b9a7c21bb7408cd66c8770c93ec34016fc35edfb71dca23ac8633fedd8b9b452746dc4b21c69db406519a461bba917ca6afc0fdc4f35f0ed6309401f1f98aceaca91cef653059d12ab685170f3f7f6a6d5ed92f1a2716cbfd8a00b336ea5662326d395f12430b9c1d409115632bd1f9aeb314b7f110095d32627d1bf678594f255c7dd17ded6849a44cf5cca2c06a21151b9324a3c46091538cf20da031550d207c60dc09e822f4e5ae2dfc35099d8bc5a3ad789dc81862209d5736b4939c3112ec2b941edef7a7ce726508d9a4bec2f1954562b6235d1916b91fb709e9abed1af78da6b6cdf8e118b4fbc3e724f655b74a3baf5100d22c2bf9001335100486b7031ff4d89ab3f46a6367ab821dc89287fd7afeced05e957756001d2f531f8d7776189dff67d4542bf2fa', 'hex');
const R = Buffer.from('73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001', 'hex');
const scalar = (n: bigint) => Buffer.from(n.toString(16).padStart(64, '0'), 'hex');
const inputs = (a: bigint, b: bigint) => Buffer.concat([scalar(a), scalar(b)]);
const R_INT = BigInt('0x' + R.toString('hex'));

/** Sends without preflight, so a refused transaction lands on chain; returns its error and compute units. */
async function run(data: Buffer): Promise<{ err: unknown; cu: number }> {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }),
    new TransactionInstruction({ programId: SMOKE, keys: [], data }));
  tx.feePayer = payer.publicKey;
  const bh = await c.getLatestBlockhash();
  tx.recentBlockhash = bh.blockhash;
  tx.sign(payer);
  const sig = await c.sendRawTransaction(tx.serialize(), { skipPreflight: true });
  await c.confirmTransaction({ signature: sig, ...bh });
  const got = await c.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
  return { err: got!.meta!.err, cu: got!.meta!.computeUnitsConsumed! };
}
const custom = (n: number) => ({ InstructionError: [1, { Custom: n }] });
const report = (name: string, r: { err: unknown; cu: number }) =>
  console.log(`CU ${name}: ${r.cu} (total, incl. 150 for the compute-budget instruction), err ${JSON.stringify(r.err)}`);

test('setup: fund the fee payer', async () => {
  const sig = await c.requestAirdrop(payer.publicKey, 1_000_000_000);
  await c.confirmTransaction({ signature: sig, ...(await c.getLatestBlockhash()) });
});

test('the Foundation vector verifies (accept)', async () => {
  const r = await run(Buffer.concat([PROOF, inputs(15n, 8n)]));
  report('valid', r);
  assert.equal(r.err, null);
});

test('a tampered public input is rejected by the pairing check', async () => {
  const r = await run(Buffer.concat([PROOF, inputs(15n, 9n)]));
  report('input 8 -> 9', r);
  assert.deepEqual(r.err, custom(4));
});

test('a proof whose A is not negated is rejected by the pairing check', async () => {
  // Use -(-A) = A in place of -A: a valid curve point, so the syscalls succeed and only the pairing check fails.
  const bad = Buffer.from(PROOF);
  // Negating a G1 point flips y to p - y; p is the BLS12-381 base field modulus.
  const P = BigInt('0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab');
  const y = BigInt('0x' + bad.subarray(48, 96).toString('hex'));
  Buffer.from(((P - y) % P).toString(16).padStart(96, '0'), 'hex').copy(bad, 48);
  const r = await run(Buffer.concat([bad, inputs(15n, 8n)]));
  report('proof A not negated', r);
  assert.deepEqual(r.err, custom(4));
});

test('a proof byte flipped off the curve makes a syscall fail', async () => {
  const bad = Buffer.from(PROOF);
  bad[95] ^= 1;   // last byte of -A.y: no longer on the curve
  const r = await run(Buffer.concat([bad, inputs(15n, 8n)]));
  report('-A.y byte flipped', r);
  assert.deepEqual(r.err, custom(3));
});

test('an input equal to r, or 8 + r, is refused before any curve operation', async () => {
  for (const x of [R_INT, 8n + R_INT]) {
    const r = await run(Buffer.concat([PROOF, inputs(15n, x)]));
    report(`input ${x === R_INT ? 'r' : '8 + r'}`, r);
    assert.deepEqual(r.err, custom(2));
  }
});

test('wrong instruction length is refused', async () => {
  const r = await run(Buffer.concat([PROOF, inputs(15n, 8n), Buffer.from([0])]));
  assert.deepEqual(r.err, custom(1));
});
