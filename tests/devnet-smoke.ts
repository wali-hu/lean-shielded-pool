// Devnet smoke run of the deployed vault and pool (docs/DEVNET.md). Not a test of the programs' properties (the
// validator suites and the proofs do that): it checks that what is on devnet is this build and that it behaves as
// the local suites say, and it records every signature and compute-unit figure for docs/DEVNET.md.
//
//   node tests/devnet-smoke.ts --keypair PATH --vault VAULT_ID --pool POOL_ID [--rpc URL] [--out FILE]
//
// PATH is a funded devnet keypair (about 0.35 test SOL; most of it comes back). It pays every fee and every deposit.
// It is read here and nowhere else, and never printed. Every other key (vault owner, recipients, accounts) is made
// in memory for this run; their lamports are sent back to PATH at the end, except the rent locked in the accounts
// the programs keep (a 32-byte vault and a 528-byte pool, about 0.002 SOL at devnet's rent).
// Refuses any cluster but devnet (by genesis hash), or a validator on this machine.
//
// Checks, in order (each a must-succeed or a must-fail, as in docs/SPEC.md):
//   S0 the program accounts hold exactly build/vault.so and build/pool.so (sha256 of the ELF in the programdata);
//   S1 vault: init stores the owner; the owner withdraws, balances move by exactly the amount;
//   S2 vault must fail: a withdrawal signed by another key (custom 1), nothing changes;
//   S3 pool: a pool account created at the cluster's rent-exempt minimum; each deposit moves exactly denom in;
//   S4 pool: a withdrawal with a fresh proof pays denom to the recipient; the pool holds minimum + denom·(dc − wc);
//   S5 pool must fail: the same withdrawal again, with a 2nd note left (nullifier spent, custom 8), nothing changes;
//      then the 2nd note is withdrawn and the pool holds exactly the minimum it was created with (PR9: rent is left
//      to the runtime, so a pool at today's lower rent, SIMD-0437, pays out every note).
import { readFileSync, writeFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { parseArgs } from 'node:util';
import assert from 'node:assert/strict';
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction }
  from '@solana/web3.js';

const { values: a } = parseArgs({ options: {
  keypair: { type: 'string' }, vault: { type: 'string' }, pool: { type: 'string' },
  rpc: { type: 'string', default: 'https://api.devnet.solana.com' }, out: { type: 'string' } } });
if (!a.keypair || !a.vault || !a.pool) {
  console.error('usage: node tests/devnet-smoke.ts --keypair PATH --vault VAULT_ID --pool POOL_ID [--rpc URL] [--out FILE]');
  process.exit(2);
}
const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const PROVER = process.env.PROVER ?? 'circuit/target/release/pool';
const VAULT_SO = process.env.VAULT_SO ?? 'build/vault.so';
const POOL_SO = process.env.POOL_SO ?? 'build/pool.so';
const DENOM = 100_000_000;
const SIZE = 528;
const WITHDRAW_CU = 150_000;   // cu-bound: at most 129,144 for any input (docs/UPSTREAM-ISSUES.md)

const c = new Connection(a.rpc!, 'confirmed');
const payer = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(a.keypair, 'utf8'))));
const VAULT = new PublicKey(a.vault), POOL = new PublicKey(a.pool);
const cluster = new URL(a.rpc!).hostname;
const local = cluster === '127.0.0.1' || cluster === 'localhost';

type Row = { step: string; what: string; sig: string; err: unknown; cu: number };
const rows: Row[] = [];
const explorer = (sig: string) => local ? sig : `https://explorer.solana.com/tx/${sig}?cluster=devnet`;

/** Sends without preflight, so a refused transaction lands on chain too; records its signature, error and CU. */
async function run(step: string, what: string, ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(...ixs);
  tx.feePayer = payer.publicKey;
  const bh = await c.getLatestBlockhash();
  tx.recentBlockhash = bh.blockhash;
  tx.sign(payer, ...signers);
  const sig = await c.sendRawTransaction(tx.serialize(), { skipPreflight: true });
  await c.confirmTransaction({ signature: sig, ...bh }, 'confirmed');
  let got = null;
  for (let i = 0; i < 30 && !got; i++) {
    got = await c.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
    if (!got) await new Promise(r => setTimeout(r, 1000));
  }
  assert.ok(got, `transaction ${sig} not found`);
  const row = { step, what, sig, err: got.meta!.err, cu: got.meta!.computeUnitsConsumed! };
  rows.push(row);
  console.log(`${step} ${what}: ${row.err === null ? 'ok' : JSON.stringify(row.err)}, ${row.cu} CU, ${sig}`);
  return row;
}
async function ok(step: string, what: string, ixs: TransactionInstruction[], signers: Keypair[]) {
  const r = await run(step, what, ixs, signers);
  assert.equal(r.err, null, `${step} ${what}`);
  return r;
}
const custom = (ix: number, n: number) => ({ InstructionError: [ix, { Custom: n }] });
const bal = (p: PublicKey) => c.getBalance(p, 'confirmed');
const data = async (p: PublicKey) => (await c.getAccountInfo(p, 'confirmed'))!.data;
async function snapshot(ps: PublicKey[]) {
  return Promise.all(ps.map(async p => { const i = await c.getAccountInfo(p, 'confirmed'); return [i?.lamports, i?.data]; }));
}
async function newAccount(step: string, owner: PublicKey, space: number, lamports: number): Promise<PublicKey> {
  const k = Keypair.generate();
  await ok(step, `create ${space}-byte account owned by ${owner.toBase58().slice(0, 8)}…`,
    [SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: k.publicKey, lamports, space,
      programId: owner })], [k]);
  return k.publicKey;
}
/** Sends everything `k` holds back to the payer (closes it). */
async function giveBack(k: Keypair) {
  const l = await bal(k.publicKey);
  if (l > 0) await ok('end', `return ${l} lamports to the payer`,
    [SystemProgram.transfer({ fromPubkey: k.publicKey, toPubkey: payer.publicKey, lamports: l })], [k]);
}

// ---- S0: the deployed bytes are this build ----
async function programBytes(id: PublicKey): Promise<Buffer> {
  const prog = await c.getAccountInfo(id);
  assert.ok(prog?.executable, `${id.toBase58()} is not an executable program account`);
  assert.equal(prog.data.readUInt32LE(0), 2, 'not an upgradeable-loader Program account');
  const pd = new PublicKey(prog.data.subarray(4, 36));
  const pdata = (await c.getAccountInfo(pd))!.data;
  return pdata.subarray(45);   // 45-byte ProgramData header: tag, slot, authority option + key
}
async function sameBuild(step: string, id: PublicKey, file: string) {
  const want = readFileSync(file), got = await programBytes(id);
  const sha = (b: Buffer) => createHash('sha256').update(b).digest('hex');
  assert.equal(sha(got.subarray(0, want.length)), sha(want), `${id.toBase58()} does not hold ${file}`);
  assert.ok(got.subarray(want.length).every(b => b === 0), `${id.toBase58()} holds more than ${file}`);
  console.log(`${step} ${id.toBase58()} holds ${file} (sha256 ${sha(want)})`);
}

// ---- vault (Vault/Program.lean) ----
const vInit = (vault: PublicKey, owner: PublicKey) => new TransactionInstruction({ programId: VAULT,
  data: Buffer.from([0]), keys: [{ pubkey: vault, isSigner: false, isWritable: true },
    { pubkey: owner, isSigner: true, isWritable: false }] });
function vWithdraw(vault: PublicKey, owner: PublicKey, amt: number) {
  const d = Buffer.alloc(9); d[0] = 1; d.writeBigUInt64LE(BigInt(amt), 1);
  return new TransactionInstruction({ programId: VAULT, data: d, keys: [
    { pubkey: vault, isSigner: false, isWritable: true }, { pubkey: owner, isSigner: true, isWritable: true }] });
}

// ---- pool (Pool/Program.lean) and the prover (circuit/) ----
function note() {
  const secret = randomBytes(31).toString('hex');
  const [com, nf] = execFileSync(PROVER, ['note', secret]).toString().trim().split(' ');
  return { secret, com: Buffer.from(com, 'hex'), nf: Buffer.from(nf, 'hex') };
}
type Note = ReturnType<typeof note>;
async function prove(pool: PublicKey, n: Note, recipient: PublicKey): Promise<Buffer> {
  const d = await data(pool);
  const dc = Number(d.readBigUInt64LE(0));
  const slots = d.subarray(16, 272);
  const index = [...Array(dc).keys()].findIndex(k => slots.subarray(32 * k, 32 * k + 32).equals(n.com));
  assert.ok(index >= 0, 'note not in the pool');
  return Buffer.from(execFileSync(PROVER, ['prove', n.secret, String(index), String(dc),
    recipient.toBuffer().toString('hex'), slots.toString('hex')]).toString().trim(), 'hex');
}
const pDeposit = (pool: PublicKey, depositor: PublicKey, cm: Buffer) => new TransactionInstruction({ programId: POOL,
  data: Buffer.concat([Buffer.from([0]), cm]), keys: [{ pubkey: pool, isSigner: false, isWritable: true },
    { pubkey: depositor, isSigner: true, isWritable: true },
    { pubkey: SystemProgram.programId, isSigner: false, isWritable: false }] });
/** `units` differs between a withdrawal and its replay, so the replay is a new transaction, not a duplicate. */
const pWithdraw = (pool: PublicKey, recipient: PublicKey, nf: Buffer, proof: Buffer, units = WITHDRAW_CU) => [
  ComputeBudgetProgram.setComputeUnitLimit({ units }),
  new TransactionInstruction({ programId: POOL, data: Buffer.concat([Buffer.from([1]), nf, proof]), keys: [
    { pubkey: pool, isSigner: false, isWritable: true }, { pubkey: recipient, isSigner: false, isWritable: true }] })];
const counts = async (pool: PublicKey) => { const d = await data(pool);
  return { dc: Number(d.readBigUInt64LE(0)), wc: Number(d.readBigUInt64LE(8)) }; };

async function main() {
  const genesis = await c.getGenesisHash();
  if (genesis !== DEVNET_GENESIS && !local) throw new Error(`refusing: ${a.rpc} is not devnet (genesis ${genesis})`);
  const start = await bal(payer.publicKey);
  console.log(`cluster ${a.rpc} (${(await c.getVersion())['solana-core']}), payer ${payer.publicKey.toBase58()}, ` +
    `${start / 1e9} SOL`);
  assert.ok(start >= 350_000_000, 'the payer needs about 0.35 SOL');
  const minPool = await c.getMinimumBalanceForRentExemption(SIZE);
  console.log(`rent-exempt minimum for ${SIZE} bytes: ${minPool}`);

  await sameBuild('S0', VAULT, VAULT_SO);
  await sameBuild('S0', POOL, POOL_SO);

  // S1, S2: vault
  const owner = Keypair.generate(), other = Keypair.generate();
  const vault = await newAccount('S1', VAULT, 32, (await c.getMinimumBalanceForRentExemption(32)) + 10_000_000);
  await ok('S1', 'vault init', [vInit(vault, owner.publicKey)], [owner]);
  assert.deepEqual(await data(vault), owner.publicKey.toBuffer());
  await ok('S1', 'fund the owner key (so it can be written to)',
    [SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: owner.publicKey, lamports: 1_000_000 })], []);
  const [vb, ob] = [await bal(vault), await bal(owner.publicKey)];
  await ok('S1', 'vault withdraw 0.005 SOL by the owner', [vWithdraw(vault, owner.publicKey, 5_000_000)], [owner]);
  assert.deepEqual([await bal(vault), await bal(owner.publicKey)], [vb - 5_000_000, ob + 5_000_000]);
  const s2 = await snapshot([vault, owner.publicKey, other.publicKey]);
  const r2 = await run('S2', 'vault withdraw signed by another key (must fail)',
    [vWithdraw(vault, other.publicKey, 1)], [other]);
  assert.deepEqual(r2.err, custom(0, 1));
  assert.deepEqual(await snapshot([vault, owner.publicKey, other.publicKey]), s2);

  // S3–S5: a pool created at the cluster's rent-exempt minimum
  const pool = await newAccount('S3', POOL, SIZE, minPool);
  // Two notes: with one, a replay is refused for "no deposit left" (custom 9) before the nullifier is looked at.
  const n = note(), n2 = note();
  await ok('S3', 'pool deposit', [pDeposit(pool, payer.publicKey, n.com)], []);
  assert.equal(await bal(pool), minPool + DENOM);
  await ok('S3', 'pool deposit (2nd note)', [pDeposit(pool, payer.publicKey, n2.com)], []);
  assert.equal(await bal(pool), minPool + 2 * DENOM);
  assert.deepEqual(await counts(pool), { dc: 2, wc: 0 });
  const recipient = Keypair.generate();
  const proof = await prove(pool, n, recipient.publicKey);
  await ok('S4', 'pool withdraw with a fresh proof', pWithdraw(pool, recipient.publicKey, n.nf, proof), []);
  assert.equal(await bal(recipient.publicKey), DENOM);
  assert.deepEqual(await counts(pool), { dc: 2, wc: 1 });
  assert.equal(await bal(pool), minPool + DENOM);
  const s5 = await snapshot([pool, recipient.publicKey]);
  const r5 = await run('S5', 'the same withdrawal again (must fail)',
    pWithdraw(pool, recipient.publicKey, n.nf, proof, WITHDRAW_CU + 1), []);
  assert.deepEqual(r5.err, custom(1, 8));
  assert.deepEqual(await snapshot([pool, recipient.publicKey]), s5);
  const proofB = await prove(pool, n2, recipient.publicKey);
  await ok('S4', 'pool withdraw of the 2nd note', pWithdraw(pool, recipient.publicKey, n2.nf, proofB), []);
  assert.equal(await bal(recipient.publicKey), 2 * DENOM);
  assert.deepEqual(await counts(pool), { dc: 2, wc: 2 });
  assert.equal(await bal(pool), minPool);

  for (const k of [owner, recipient]) await giveBack(k);
  const end = await bal(payer.publicKey);
  console.log(`payer: ${start} → ${end} lamports (spent ${start - end})`);

  const md = ['| step | what | result | CU | transaction |', '|---|---|---|---:|---|',
    ...rows.map(r => `| ${r.step} | ${r.what} | ${r.err === null ? 'ok' : '`' + JSON.stringify(r.err) + '`'} | ${r.cu} | ` +
      `[${r.sig.slice(0, 8)}…](${explorer(r.sig)}) |`)].join('\n');
  console.log('\n' + md);
  if (a.out) writeFileSync(a.out, JSON.stringify({ rpc: a.rpc, vault: a.vault, pool: a.pool, payer: payer.publicKey.toBase58(),
    rentMinimum528: minPool, spent: start - end, rows }, null, 2) + '\n');
}
await main();
