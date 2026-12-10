// PR1–PR9 (docs/SPEC.md §4.6) against solana-test-validator: the shielded pool program (build/pool.so) with real
// Groth16 proofs from circuit/ (`circuit/target/release/pool`, fresh OsRng blinding on every proof). No mocks.
// Run through scripts/test-pool.sh, which starts the validator with two copies of build/pool.so: POOL_ID (the
// program under test) and OTHER_ID (a different program, for pools it does not own).
// Keypairs and note secrets are generated in memory; none is written to disk.
//
// Errors (custom): 2 an input not below r, 3 a curve syscall failed, 4 proof rejected, 5 zero commitment,
// 6 commitment already stored, 7 pool full, 8 nullifier already spent, 9 no deposit left to withdraw,
// 10 a verifier input outside the input region, 11 the pool below denom × (deposits − withdrawals) after paying out.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
  LAMPORTS_PER_SOL as SOL } from '@solana/web3.js';

const c = new Connection(process.env.RPC!, 'confirmed');
const POOL = new PublicKey(process.env.POOL_ID!);
const OTHER = new PublicKey(process.env.OTHER_ID!);
const PROVER = process.env.PROVER ?? 'circuit/target/release/pool';
const payer = Keypair.generate();   // pays every fee, so depositors' and recipients' balances move by exactly denom
const DENOM = 100_000_000;
const SIZE = 528;
const R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;

// ---- transactions ----
async function fund(k: PublicKey, lamports: number) {
  const sig = await c.requestAirdrop(k, lamports);
  await c.confirmTransaction({ signature: sig, ...(await c.getLatestBlockhash()) });
}
/** Sends without preflight, so a refused transaction lands on chain; returns its error and compute units. */
async function run(ixs: TransactionInstruction[], signers: Keypair[]): Promise<{ err: unknown; cu: number }> {
  const tx = new Transaction().add(...ixs);
  tx.feePayer = payer.publicKey;
  const bh = await c.getLatestBlockhash();
  tx.recentBlockhash = bh.blockhash;
  tx.sign(payer, ...signers);
  const sig = await c.sendRawTransaction(tx.serialize(), { skipPreflight: true });
  await c.confirmTransaction({ signature: sig, ...bh });
  const got = await c.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
  return { err: got!.meta!.err, cu: got!.meta!.computeUnitsConsumed! };
}
const send = async (ixs: TransactionInstruction[], signers: Keypair[]) => (await run(ixs, signers)).err;
const ixErr = (e: unknown) => ({ InstructionError: [0, e] });
const custom = (n: number) => ixErr({ Custom: n });
async function ok(ixs: TransactionInstruction[], signers: Keypair[]) { assert.equal(await send(ixs, signers), null); }

const bal = (p: PublicKey) => c.getBalance(p);
const data = async (p: PublicKey) => (await c.getAccountInfo(p))!.data;

// ---- the pool account ----
/** A new account of `space` bytes owned by `program`, holding the rent-exempt minimum. */
async function newPool(program = POOL, space = SIZE): Promise<PublicKey> {
  const p = Keypair.generate();
  const lamports = await c.getMinimumBalanceForRentExemption(space);
  await ok([SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: p.publicKey,
    lamports, space, programId: program })], [p]);
  return p.publicKey;
}
type Decoded = { dc: number; wc: number; commitments: Buffer[]; nullifiers: Buffer[]; slots: Buffer };
async function decode(pool: PublicKey): Promise<Decoded> {
  const d = await data(pool);
  assert.equal(d.length, SIZE);
  const dc = Number(d.readBigUInt64LE(0)), wc = Number(d.readBigUInt64LE(8));
  const slot = (k: number) => d.subarray(16 + 32 * k, 48 + 32 * k);
  const nslot = (k: number) => d.subarray(272 + 32 * k, 304 + 32 * k);
  // Decodes (SPEC §4.3): counts ≤ 8, slots past each count all zero.
  assert.ok(dc <= 8 && wc <= 8);
  for (let k = dc; k < 8; k++) assert.deepEqual(slot(k), Buffer.alloc(32));
  for (let k = wc; k < 8; k++) assert.deepEqual(nslot(k), Buffer.alloc(32));
  return { dc, wc, commitments: [...Array(dc).keys()].map(slot), nullifiers: [...Array(wc).keys()].map(nslot),
    slots: Buffer.from(d.subarray(16, 272)) };
}

// ---- notes and proofs (circuit/) ----
type Note = { secret: string; com: Buffer; nf: Buffer };
function note(): Note {
  const secret = randomBytes(31).toString('hex');
  const [com, nf] = execFileSync(PROVER, ['note', secret]).toString().trim().split(' ');
  return { secret, com: Buffer.from(com, 'hex'), nf: Buffer.from(nf, 'hex') };
}
/** A fresh proof that `n` (deposited at `index`) is withdrawn to `recipient`, against the pool as it is now. */
async function prove(pool: PublicKey, n: Note, recipient: PublicKey): Promise<Buffer> {
  const d = await decode(pool);
  const index = d.commitments.findIndex(x => x.equals(n.com));
  assert.ok(index >= 0, 'note not in the pool');
  return Buffer.from(execFileSync(PROVER, ['prove', n.secret, String(index), String(d.dc),
    recipient.toBuffer().toString('hex'), d.slots.toString('hex')]).toString().trim(), 'hex');
}
const be32 = (x: bigint) => Buffer.from(x.toString(16).padStart(64, '0'), 'hex');
const num = (b: Buffer) => BigInt('0x' + b.toString('hex'));

// ---- instructions ----
type Meta = { pubkey: PublicKey; isSigner: boolean; isWritable: boolean };
function depositIx(pool: PublicKey, depositor: PublicKey, cm: Buffer,
    o: { sign?: boolean; poolWritable?: boolean; sys?: PublicKey } = {}) {
  const keys: Meta[] = [
    { pubkey: pool, isSigner: false, isWritable: o.poolWritable ?? true },
    { pubkey: depositor, isSigner: o.sign ?? true, isWritable: true },
    { pubkey: o.sys ?? SystemProgram.programId, isSigner: false, isWritable: false }];
  return new TransactionInstruction({ programId: POOL, data: Buffer.concat([Buffer.from([0]), cm]), keys });
}
function withdrawIx(pool: PublicKey, recipient: PublicKey, nf: Buffer, proof: Buffer,
    o: { recipientWritable?: boolean } = {}) {
  const keys: Meta[] = [
    { pubkey: pool, isSigner: false, isWritable: true },
    { pubkey: recipient, isSigner: false, isWritable: o.recipientWritable ?? true }];
  return new TransactionInstruction({ programId: POOL, data: Buffer.concat([Buffer.from([1]), nf, proof]), keys });
}
async function depositor(): Promise<Keypair> { const k = Keypair.generate(); await fund(k.publicKey, SOL); return k; }
/** Deposits `n` into `pool` from a fresh depositor. */
async function deposit(pool: PublicKey, n: Note) {
  const d = await depositor();
  await ok([depositIx(pool, d.publicKey, n.com)], [d]);
}
/** A program-owned pool holding the given notes. */
async function poolWith(notes: Note[]): Promise<PublicKey> {
  const p = await newPool();
  for (const n of notes) await deposit(p, n);
  return p;
}
/** A refused instruction changes nothing: same data, same balances. */
async function unchanged(accounts: PublicKey[], f: () => Promise<void>) {
  const before = await Promise.all(accounts.map(async a => [await bal(a), (await c.getAccountInfo(a))?.data]));
  await f();
  const after = await Promise.all(accounts.map(async a => [await bal(a), (await c.getAccountInfo(a))?.data]));
  assert.deepEqual(after, before);
}

test('setup', async () => { await fund(payer.publicKey, 500 * SOL); });

// ---- PR1: deposit ----
test('PR1 must succeed: 1st…8th deposit of distinct canonical non-zero commitments, exactly denom each', async () => {
  const pool = await newPool();
  assert.deepEqual(await data(pool), Buffer.alloc(SIZE));          // a fresh pool is the model's init
  const notes = [...Array(8)].map(note);
  for (const [k, n] of notes.entries()) {
    assert.ok(0n < num(n.com) && num(n.com) < R);
    const d = await depositor();
    const [bd, bp] = [await bal(d.publicKey), await bal(pool)];
    const { err, cu } = await run([depositIx(pool, d.publicKey, n.com)], [d]);
    assert.equal(err, null);
    assert.equal(await bal(d.publicKey), bd - DENOM);
    assert.equal(await bal(pool), bp + DENOM);
    const st = await decode(pool);
    assert.equal(st.dc, k + 1); assert.equal(st.wc, 0);
    assert.deepEqual(st.commitments, notes.slice(0, k + 1).map(x => x.com));
    if (k === 0) console.log(`deposit: ${cu} CU (transaction)`);
  }
});

test('PR1 must fail: 9th deposit (pool full)', async () => {
  const pool = await poolWith([...Array(8)].map(note));
  const d = await depositor();
  await unchanged([pool, d.publicKey], async () =>
    assert.deepEqual(await send([depositIx(pool, d.publicKey, note().com)], [d]), custom(7)));
});

test('PR1 must fail: commitment ≥ r (c = r, c = r + 1, c = 2^256 − 1)', async () => {
  const pool = await poolWith([note()]);
  const d = await depositor();
  for (const x of [R, R + 1n, (1n << 256n) - 1n])
    await unchanged([pool, d.publicKey], async () =>
      assert.deepEqual(await send([depositIx(pool, d.publicKey, be32(x))], [d]), custom(2)));
  // r − 1 is canonical (and fresh, non-zero): accepted.
  await ok([depositIx(pool, d.publicKey, be32(R - 1n))], [d]);
});

test('PR1 must fail: zero commitment', async () => {
  const pool = await poolWith([note()]);
  const d = await depositor();
  await unchanged([pool, d.publicKey], async () =>
    assert.deepEqual(await send([depositIx(pool, d.publicKey, Buffer.alloc(32))], [d]), custom(5)));
});

test('PR1 must fail: a commitment already stored (second deposit of the same c, any slot)', async () => {
  const [a, b] = [note(), note()];
  const pool = await poolWith([a, b]);
  const d = await depositor();
  for (const n of [a, b])
    await unchanged([pool, d.publicKey], async () =>
      assert.deepEqual(await send([depositIx(pool, d.publicKey, n.com)], [d]), custom(6)));
});

test('PR1 must fail: depositor not a signer', async () => {
  const pool = await newPool(), d = await depositor();
  await unchanged([pool, d.publicKey], async () =>
    assert.deepEqual(await send([depositIx(pool, d.publicKey, note().com, { sign: false })], []),
      ixErr('MissingRequiredSignature')));
});

test('PR1 must fail: pool not owned by the program (another program, the System program)', async () => {
  const d = await depositor();
  for (const p of [await newPool(OTHER), await newPool(SystemProgram.programId)])
    await unchanged([p, d.publicKey], async () =>
      assert.deepEqual(await send([depositIx(p, d.publicKey, note().com)], [d]), ixErr('IllegalOwner')));
});

test('PR1 must fail: pool of the wrong size (527, 529 bytes); pool not writable', async () => {
  const d = await depositor();
  for (const p of [await newPool(POOL, 527), await newPool(POOL, 529)])
    await unchanged([p, d.publicKey], async () =>
      assert.deepEqual(await send([depositIx(p, d.publicKey, note().com)], [d]), ixErr('InvalidAccountData')));
  const p = await newPool();
  await unchanged([p, d.publicKey], async () =>
    assert.deepEqual(await send([depositIx(p, d.publicKey, note().com, { poolWritable: false })], [d]),
      ixErr('InvalidAccountData')));
});

test('PR1 must fail: third account not the System program', async () => {
  const pool = await newPool(), d = await depositor();
  await unchanged([pool, d.publicKey], async () =>
    assert.deepEqual(await send([depositIx(pool, d.publicKey, note().com, { sys: Keypair.generate().publicKey })],
      [d]), ixErr('IncorrectProgramId')));
});

// ---- PR2: nullifier once ----
test('PR2 must succeed / must fail: first withdrawal with nf; the same nf again, even with a fresh valid proof', async () => {
  const [a, b] = [note(), note()];
  const pool = await poolWith([a, b]);
  const r1 = Keypair.generate().publicKey, r2 = Keypair.generate().publicKey;
  await ok([withdrawIx(pool, r1, a.nf, await prove(pool, a, r1))], []);
  const fresh = await prove(pool, a, r2);
  await unchanged([pool, r2], async () =>
    assert.deepEqual(await send([withdrawIx(pool, r2, a.nf, fresh)], []), custom(8)));
});

// ---- PR3: count ----
test('PR3 must fail: withdraw from an empty pool, and once every deposit is withdrawn', async () => {
  const empty = await newPool(), r = Keypair.generate().publicKey;
  await unchanged([empty, r], async () =>
    assert.deepEqual(await send([withdrawIx(empty, r, note().nf, randomBytes(384))], []), custom(9)));
  const a = note(), pool = await poolWith([a]);
  const proof = await prove(pool, a, r);
  await ok([withdrawIx(pool, r, a.nf, proof)], []);
  await unchanged([pool, r], async () =>
    assert.deepEqual(await send([withdrawIx(pool, r, note().nf, proof)], []), custom(9)));
});

test('PR3 must succeed: all 8 notes withdrawn; the pool is back to its rent-exempt minimum', async () => {
  const notes = [...Array(8)].map(note);
  const pool = await poolWith(notes);
  const rent = await c.getMinimumBalanceForRentExemption(SIZE);
  assert.equal(await bal(pool), rent + 8 * DENOM);
  for (const [k, n] of [...notes.entries()].reverse()) {
    const r = Keypair.generate().publicKey;
    await ok([withdrawIx(pool, r, n.nf, await prove(pool, n, r))], []);
    assert.equal(await bal(r), DENOM);
    assert.equal((await decode(pool)).wc, 8 - k);
  }
  assert.equal(await bal(pool), rent);
  assert.deepEqual((await decode(pool)).nullifiers, [...notes].reverse().map(n => n.nf));
});

// ---- PR4: proof bound to commitments, nf, recipient ----
test('PR4 must succeed / must fail: honest proof; another recipient, another nf, tampered A/B/C, stale list', async () => {
  const [a, b] = [note(), note()];
  const pool = await poolWith([a, b]);
  const r1 = Keypair.generate().publicKey, r2 = Keypair.generate().publicKey;
  const proof = await prove(pool, b, r1);
  await unchanged([pool, r1, r2], async () => {
    // Front-running: the proof is bound to r1.
    assert.deepEqual(await send([withdrawIx(pool, r2, b.nf, proof)], []), custom(4));
    // Another (unspent) nullifier.
    assert.deepEqual(await send([withdrawIx(pool, r1, a.nf, proof)], []), custom(4));
    // Tampered −A, B, C (one byte each): the points leave the curve (syscall error) or the pairing fails.
    for (const at of [40, 96 + 100, 288 + 40]) {
      const t = Buffer.from(proof); t[at] ^= 1;
      const err = await send([withdrawIx(pool, r1, b.nf, t)], []);
      assert.ok([3, 4].includes((err as any)?.InstructionError?.[1]?.Custom), JSON.stringify(err));
    }
  });
  // Stale: a deposit after proving changes the public inputs.
  await deposit(pool, note());
  await unchanged([pool, r1], async () =>
    assert.deepEqual(await send([withdrawIx(pool, r1, b.nf, proof)], []), custom(4)));
  // Honest: re-proved against the current list, the withdrawal goes through.
  await ok([withdrawIx(pool, r1, b.nf, await prove(pool, b, r1))], []);
});

// ---- PR5: canonical inputs ----
test('PR5 must fail: nf + r as the first spend, and after nf was spent; inputs < r succeed', async () => {
  // A third, unspent deposit keeps a withdrawal possible, so only the < r check can refuse `nf + r`.
  const [a, b, x] = [note(), note(), note()];
  const pool = await poolWith([a, b, x]);
  const r = Keypair.generate().publicKey;
  const pa = await prove(pool, a, r);
  await unchanged([pool, r], async () =>
    assert.deepEqual(await send([withdrawIx(pool, r, be32(num(a.nf) + R), pa)], []), custom(2)));
  await ok([withdrawIx(pool, r, a.nf, pa)], []);
  // b spent, then b's nf + r (same field element, different bytes) with a fresh valid proof.
  const pb = await prove(pool, b, r);
  await ok([withdrawIx(pool, r, b.nf, pb)], []);
  const pb2 = await prove(pool, b, r);
  await unchanged([pool, r], async () =>
    assert.deepEqual(await send([withdrawIx(pool, r, be32(num(b.nf) + R), pb2)], []), custom(2)));
  // Recipient halves ≥ r cannot be submitted: the program builds them from the 16-byte halves of the recipient's
  // key (< 2^128 < r). The check itself is exercised by the withdraw smoke test (tests/withdraw-smoke.test.ts).
});

// ---- PR6: exact lamports ----
test('PR6 must succeed: pool −denom, recipient +denom, the nullifier recorded, nothing else changed', async () => {
  const [a, b] = [note(), note()];
  const pool = await poolWith([a, b]);
  const r = Keypair.generate().publicKey;
  await fund(r, 12345678);
  const before = await data(pool);
  const [bp, br] = [await bal(pool), await bal(r)];
  await ok([withdrawIx(pool, r, a.nf, await prove(pool, a, r))], []);
  assert.equal(await bal(pool), bp - DENOM);
  assert.equal(await bal(r), br + DENOM);
  const expect = Buffer.from(before);
  expect.writeBigUInt64LE(1n, 8);
  a.nf.copy(expect, 272);
  assert.deepEqual(await data(pool), expect);
});

test('PR6 must fail: recipient = pool; recipient not writable; pool not owned / wrong size', async () => {
  const a = note(), pool = await poolWith([a]);
  const r = Keypair.generate().publicKey;
  const proof = await prove(pool, a, r);
  await unchanged([pool, r], async () => {
    assert.deepEqual(await send([withdrawIx(pool, pool, a.nf, proof)], []), ixErr('InvalidAccountData'));
    assert.deepEqual(await send([withdrawIx(pool, r, a.nf, proof, { recipientWritable: false })], []),
      ixErr('InvalidAccountData'));
  });
  for (const [p, e] of [[await newPool(OTHER), 'IllegalOwner'], [await newPool(POOL, 529), 'InvalidAccountData']] as const)
    await unchanged([p, r], async () =>
      assert.deepEqual(await send([withdrawIx(p, r, a.nf, proof)], []), ixErr(e)));
});

// ---- PR7: compute ----
test('PR7: a withdrawal stays within 200k compute units', async () => {
  const a = note(), pool = await poolWith([a, note(), note()]);
  const r = Keypair.generate().publicKey;
  const { err, cu } = await run([withdrawIx(pool, r, a.nf, await prove(pool, a, r))], []);
  assert.equal(err, null);
  console.log(`withdraw: ${cu} CU (transaction)`);
  assert.ok(cu <= 200_000, `${cu} CU`);
});

// ---- PR8: the entrypoint takes exactly one shape per instruction ----
const tagged = (tag: number, body: Buffer) => Buffer.concat([Buffer.from([tag]), body]);
const rawIx = (keys: Meta[], data: Buffer) => new TransactionInstruction({ programId: POOL, keys, data });
const wr = (pubkey: PublicKey, isSigner = false): Meta => ({ pubkey, isSigner, isWritable: true });
const ro = (pubkey: PublicKey): Meta => ({ pubkey, isSigner: false, isWritable: false });
/** A valid deposit (accounts and data), not yet sent. */
async function readyDeposit() {
  const pool = await newPool(), d = await depositor();
  return { pool, d, keys: [wr(pool), wr(d.publicKey, true), ro(SystemProgram.programId)], data: tagged(0, note().com) };
}
/** A valid withdrawal (accounts and data) from a pool with two notes, not yet sent. */
async function readyWithdrawal() {
  const a = note(), pool = await poolWith([a, note()]);
  const r = Keypair.generate().publicKey;
  const proof = await prove(pool, a, r);
  return { pool, r, keys: [wr(pool), wr(r)], data: tagged(1, Buffer.concat([a.nf, proof])) };
}
const extra = () => ro(Keypair.generate().publicKey);

test('PR8 must succeed: a deposit and a withdrawal of exactly their shape', async () => {
  const dep = await readyDeposit();
  await ok([rawIx(dep.keys, dep.data)], [dep.d]);
  const wd = await readyWithdrawal();
  await ok([rawIx(wd.keys, wd.data)], []);
});

test('PR8 must fail: empty data, unknown tag, wrong length, the other instruction\'s tag', async () => {
  const dep = await readyDeposit(), wd = await readyWithdrawal();
  const bad = ixErr('InvalidInstructionData');
  const depBody = dep.data.subarray(1), wdBody = wd.data.subarray(1);
  const forDeposit = [Buffer.alloc(0), tagged(2, depBody), tagged(255, depBody), dep.data.subarray(0, 32),
    Buffer.concat([dep.data, Buffer.from([0])]), tagged(1, depBody), wd.data];
  for (const d of forDeposit)
    await unchanged([dep.pool, dep.d.publicKey], async () =>
      assert.deepEqual(await send([rawIx(dep.keys, d)], [dep.d]), bad, `3 accounts, ${d.length} bytes, tag ${d[0]}`));
  const forWithdraw = [Buffer.alloc(0), tagged(2, wdBody), tagged(255, wdBody), wd.data.subarray(0, 416),
    Buffer.concat([wd.data, Buffer.from([0])]), tagged(0, wdBody), dep.data];
  for (const d of forWithdraw)
    await unchanged([wd.pool, wd.r], async () =>
      assert.deepEqual(await send([rawIx(wd.keys, d)], []), bad, `2 accounts, ${d.length} bytes, tag ${d[0]}`));
  // Nothing was consumed: both valid instructions still go through.
  await ok([rawIx(dep.keys, dep.data)], [dep.d]);
  await ok([rawIx(wd.keys, wd.data)], []);
});

test('PR8 must fail: 0 or 1 account; a 4th deposit account; a 3rd or 4th withdrawal account', async () => {
  const dep = await readyDeposit(), wd = await readyWithdrawal();
  await unchanged([wd.pool, wd.r], async () => {
    assert.deepEqual(await send([rawIx([], wd.data)], []), ixErr('NotEnoughAccountKeys'));
    assert.deepEqual(await send([rawIx([wr(wd.pool)], wd.data)], []), ixErr('NotEnoughAccountKeys'));
    // Three accounts are deposit's count; a withdrawal's data does not match it.
    assert.deepEqual(await send([rawIx([...wd.keys, extra()], wd.data)], []), ixErr('InvalidInstructionData'));
    assert.deepEqual(await send([rawIx([...wd.keys, extra(), extra()], wd.data)], []), ixErr('InvalidArgument'));
  });
  await unchanged([dep.pool, dep.d.publicKey], async () =>
    assert.deepEqual(await send([rawIx([...dep.keys, extra()], dep.data)], [dep.d]), ixErr('InvalidArgument')));
  await ok([rawIx(dep.keys, dep.data)], [dep.d]);
  await ok([rawIx(wd.keys, wd.data)], []);
});

test('PR8 must fail: accounts in the wrong order', async () => {
  const dep = await readyDeposit(), wd = await readyWithdrawal();
  const [pool, dpt, sys] = dep.keys;
  await unchanged([dep.pool, dep.d.publicKey], async () => {
    assert.deepEqual(await send([rawIx([dpt, pool, sys], dep.data)], [dep.d]), ixErr('IllegalOwner'));
    assert.deepEqual(await send([rawIx([pool, sys, dpt], dep.data)], [dep.d]), ixErr('MissingRequiredSignature'));
  });
  await unchanged([wd.pool, wd.r], async () =>
    assert.deepEqual(await send([rawIx([wd.keys[1], wd.keys[0]], wd.data)], []), ixErr('IllegalOwner')));
  await ok([rawIx(dep.keys, dep.data)], [dep.d]);
  await ok([rawIx(wd.keys, wd.data)], []);
});

// ---- PR9: solvency at the end of withdraw ----
// After paying out, withdraw requires withdrawCount ≤ depositCount ≤ 8 and lamports ≥ denom × (depositCount −
// withdrawCount), else error 11. Rent is not part of the check: the runtime enforces rent-exemption itself.
const LOW_RENT_528 = 1_689_200;   // today's mainnet/devnet rent-exempt minimum for 528 bytes (2,575 lamports a byte)
const preloaded = (env: string | undefined) => {
  const [pool, ...secrets] = (env ?? '').split(' ');
  return { pool: new PublicKey(pool), notes: secrets.map((secret): Note => {
    const [com, nf] = execFileSync(PROVER, ['note', secret]).toString().trim().split(' ');
    return { secret, com: Buffer.from(com, 'hex'), nf: Buffer.from(nf, 'hex') };
  }) };
};

test('PR9 must succeed: after each withdrawal the pool holds exactly what it was created with + denom × (dc − wc)',
    async () => {
  const notes = [note(), note(), note()];
  const pool = await poolWith(notes);
  const created = await c.getMinimumBalanceForRentExemption(SIZE);   // newPool funds exactly this
  for (const n of notes.slice(0, 2)) {
    const r = Keypair.generate().publicKey;
    await ok([withdrawIx(pool, r, n.nf, await prove(pool, n, r))], []);
    const d = await decode(pool);
    assert.equal(await bal(pool), created + DENOM * (d.dc - d.wc));
  }
});

test('PR9 must fail: a pool preloaded 1 lamport short of denom × outstanding fails with 11, changes nothing; ' +
    'topped up by 1 lamport, it withdraws', async () => {
  const { pool, notes: [n] } = preloaded(process.env.UNDERFUNDED);
  const info = (await c.getAccountInfo(pool))!;
  assert.ok(info.owner.equals(POOL));
  assert.equal(info.lamports, 2 * DENOM - 1);
  const r = Keypair.generate().publicKey;
  await fund(r, SOL);
  const proof = await prove(pool, n, r);
  await unchanged([pool, r], async () =>
    assert.deepEqual(await send([withdrawIx(pool, r, n.nf, proof)], []), custom(11)));
  await ok([SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pool, lamports: 1 })], []);
  const [bp, br] = [await bal(pool), await bal(r)];
  await ok([withdrawIx(pool, r, n.nf, proof)], []);
  assert.equal(await bal(pool), bp - DENOM);
  assert.equal(await bal(r), br + DENOM);
  assert.equal(await bal(pool), DENOM);                            // exactly denom × the 1 note still outstanding
});

test('PR9 must succeed: a pool holding today\'s mainnet/devnet rent minimum (1,689,200) + denom × outstanding withdraws',
    async () => {
  // This validator's own minimum is higher (6,960 lamports a byte), so only one of the two notes is withdrawn here:
  // the second would leave the account below this validator's rent minimum, which the runtime refuses, not the
  // program. On devnet, tests/devnet-smoke.ts (S6) creates a pool at the cluster's minimum and withdraws every note.
  const { pool, notes: [n] } = preloaded(process.env.LOWRENT);
  const info = (await c.getAccountInfo(pool))!;
  assert.ok(info.owner.equals(POOL));
  assert.equal(info.lamports, LOW_RENT_528 + 2 * DENOM);
  const r = Keypair.generate().publicKey;
  const bp = await bal(pool);
  await ok([withdrawIx(pool, r, n.nf, await prove(pool, n, r))], []);
  assert.equal(await bal(pool), bp - DENOM);
  assert.equal(await bal(r), DENOM);
  assert.equal(await bal(pool), LOW_RENT_528 + DENOM);
});
