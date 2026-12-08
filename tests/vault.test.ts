// VR1–VR3 (docs/SPEC.md §3.4) against solana-test-validator: every must-succeed and must-fail case, each result
// read back over RPC. Run through scripts/test-vault.sh, which starts the validator with two copies of
// build/vault.so: VAULT_ID (the program under test) and OTHER_ID (a different program, for fake vaults).
// Keypairs are generated in memory and funded by the local faucet; none is written to disk.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
  LAMPORTS_PER_SOL as SOL } from '@solana/web3.js';

const c = new Connection(process.env.RPC!, 'confirmed');
const VAULT = new PublicKey(process.env.VAULT_ID!);
const OTHER = new PublicKey(process.env.OTHER_ID!);
const payer = Keypair.generate();   // pays every fee, so owners' balances change by exactly what the program moves

async function fund(k: Keypair, lamports: number) {
  const sig = await c.requestAirdrop(k.publicKey, lamports);
  await c.confirmTransaction({ signature: sig, ...(await c.getLatestBlockhash()) });
}

/** Sends without preflight, so a refused transaction lands on chain; returns its error as the cluster records it. */
async function send(ixs: TransactionInstruction[], signers: Keypair[]): Promise<unknown> {
  const tx = new Transaction().add(...ixs);
  tx.feePayer = payer.publicKey;
  const bh = await c.getLatestBlockhash();
  tx.recentBlockhash = bh.blockhash;
  tx.sign(payer, ...signers);
  const sig = await c.sendRawTransaction(tx.serialize(), { skipPreflight: true });
  await c.confirmTransaction({ signature: sig, ...bh });
  const got = await c.getTransaction(sig, { commitment: 'confirmed', maxSupportedTransactionVersion: 0 });
  return got!.meta!.err;
}
const ixErr = (e: unknown) => ({ InstructionError: [0, e] });
async function ok(ixs: TransactionInstruction[], signers: Keypair[]) { assert.equal(await send(ixs, signers), null); }

const rent32 = () => c.getMinimumBalanceForRentExemption(32);
const bal = (p: PublicKey) => c.getBalance(p);
const data = async (p: PublicKey) => (await c.getAccountInfo(p))!.data;

/** A new account of `space` bytes owned by `program`, holding rent + `extra` lamports. */
async function newVault(program: PublicKey, extra = 0, space = 32): Promise<Keypair> {
  const v = Keypair.generate();
  const lamports = (await c.getMinimumBalanceForRentExemption(space)) + extra;
  await ok([SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: v.publicKey,
    lamports, space, programId: program })], [v]);
  return v;
}
function initIx(program: PublicKey, vault: PublicKey, owner: PublicKey, o = { sign: true, vaultWritable: true }) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([0]), keys: [
    { pubkey: vault, isSigner: false, isWritable: o.vaultWritable },
    { pubkey: owner, isSigner: o.sign, isWritable: false }] });
}
function withdrawIx(program: PublicKey, vault: PublicKey, owner: PublicKey, amt: bigint, o = { sign: true }) {
  const d = Buffer.alloc(9); d[0] = 1; d.writeBigUInt64LE(amt, 1);
  return new TransactionInstruction({ programId: program, data: d, keys: [
    { pubkey: vault, isSigner: false, isWritable: true },
    { pubkey: owner, isSigner: o.sign, isWritable: true }] });
}
async function owner(): Promise<Keypair> { const k = Keypair.generate(); await fund(k, SOL); return k; }
/** A vault of `program` initialized by `o`, holding rent + `extra`. */
async function readyVault(o: Keypair, extra: number, program = VAULT) {
  const v = await newVault(program, extra);
  await ok([initIx(program, v.publicKey, o.publicKey)], [o]);
  return v;
}

test('setup', async () => { await fund(payer, 100 * SOL); });

test('VR1 must succeed: init on a fresh program-owned 32-byte vault stores the owner key', async () => {
  const o = await owner(), v = await newVault(VAULT);
  assert.deepEqual(await data(v.publicKey), Buffer.alloc(32));
  const b = await bal(v.publicKey);
  await ok([initIx(VAULT, v.publicKey, o.publicKey)], [o]);
  assert.deepEqual(await data(v.publicKey), o.publicKey.toBuffer());
  assert.equal(await bal(v.publicKey), b);                          // V2: no lamports touched
});

test('VR1 must fail: re-init (data already set), even by the same owner or another signer', async () => {
  const o = await owner(), x = await owner(), v = await readyVault(o, 0);
  assert.deepEqual(await send([initIx(VAULT, v.publicKey, o.publicKey)], [o]), ixErr('AccountAlreadyInitialized'));
  assert.deepEqual(await send([initIx(VAULT, v.publicKey, x.publicKey)], [x]), ixErr('AccountAlreadyInitialized'));
  assert.deepEqual(await data(v.publicKey), o.publicKey.toBuffer());
});

test('VR1 must fail: vault not owned by the program (System-owned, or owned by another program)', async () => {
  const o = await owner();
  const sys = await newVault(SystemProgram.programId), other = await newVault(OTHER);
  assert.deepEqual(await send([initIx(VAULT, sys.publicKey, o.publicKey)], [o]), ixErr('IllegalOwner'));
  assert.deepEqual(await send([initIx(VAULT, other.publicKey, o.publicKey)], [o]), ixErr('IllegalOwner'));
  assert.deepEqual(await data(other.publicKey), Buffer.alloc(32));
});

test('VR1 must fail: data length is not 32', async () => {
  const o = await owner();
  for (const space of [0, 31, 33, 40]) {
    const v = await newVault(VAULT, 0, space);
    assert.deepEqual(await send([initIx(VAULT, v.publicKey, o.publicKey)], [o]), ixErr('InvalidAccountData'), `space ${space}`);
  }
});

test('VR1 must fail: owner did not sign; vault not writable', async () => {
  const o = await owner(), v = await newVault(VAULT);
  assert.deepEqual(await send([initIx(VAULT, v.publicKey, o.publicKey, { sign: false, vaultWritable: true })], []),
    ixErr('MissingRequiredSignature'));
  assert.deepEqual(await send([initIx(VAULT, v.publicKey, o.publicKey, { sign: true, vaultWritable: false })], [o]),
    ixErr('InvalidArgument'));
  assert.deepEqual(await data(v.publicKey), Buffer.alloc(32));
});

test('VR2 + VR3 must succeed: the stored owner withdraws; owner +amt and vault -amt exactly', async () => {
  const o = await owner(), v = await readyVault(o, 2 * SOL);
  // a deposit is a plain System transfer to the vault
  const vb0 = await bal(v.publicKey);
  await ok([SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: v.publicKey, lamports: SOL })], []);
  assert.equal(await bal(v.publicKey), vb0 + SOL);
  const [vb, ob] = [await bal(v.publicKey), await bal(o.publicKey)];
  const amt = 1_234_567_891;
  await ok([withdrawIx(VAULT, v.publicKey, o.publicKey, BigInt(amt))], [o]);
  assert.equal(await bal(o.publicKey), ob + amt);
  assert.equal(await bal(v.publicKey), vb - amt);
  // down to exactly the rent-exempt minimum
  const rest = (await bal(v.publicKey)) - (await rent32());
  await ok([withdrawIx(VAULT, v.publicKey, o.publicKey, BigInt(rest))], [o]);
  assert.equal(await bal(v.publicKey), await rent32());
  assert.equal(await bal(o.publicKey), ob + amt + rest);
});

test('VR2 must fail: another signer; owner did not sign; same account twice', async () => {
  const o = await owner(), x = await owner(), v = await readyVault(o, SOL);
  const [vb, ob, xb] = [await bal(v.publicKey), await bal(o.publicKey), await bal(x.publicKey)];
  assert.deepEqual(await send([withdrawIx(VAULT, v.publicKey, x.publicKey, 1n)], [x]), ixErr({ Custom: 1 }));
  assert.deepEqual(await send([withdrawIx(VAULT, v.publicKey, o.publicKey, 1n, { sign: false })], []),
    ixErr('MissingRequiredSignature'));
  // the vault passed as both accounts (it can sign: its keypair created it)
  assert.deepEqual(await send([withdrawIx(VAULT, v.publicKey, v.publicKey, 1n)], [v]), ixErr('InvalidAccountData'));
  assert.deepEqual([await bal(v.publicKey), await bal(o.publicKey), await bal(x.publicKey)], [vb, ob, xb]);
});

test('VR2 must fail: fake vault owned by another program, holding the same bytes', async () => {
  const o = await owner();
  const fake = await readyVault(o, SOL, OTHER);                    // initialized by the other program: same 32 bytes
  assert.deepEqual(await data(fake.publicKey), o.publicKey.toBuffer());
  const [fb, ob] = [await bal(fake.publicKey), await bal(o.publicKey)];
  assert.deepEqual(await send([withdrawIx(VAULT, fake.publicKey, o.publicKey, 1n)], [o]), ixErr('IllegalOwner'));
  assert.deepEqual([await bal(fake.publicKey), await bal(o.publicKey)], [fb, ob]);
});

test('VR3 must fail: amt above the balance (and 2^64-1); leaving the vault below rent-exempt', async () => {
  const o = await owner(), v = await readyVault(o, SOL);
  const [vb, ob] = [await bal(v.publicKey), await bal(o.publicKey)];
  assert.deepEqual(await send([withdrawIx(VAULT, v.publicKey, o.publicKey, BigInt(vb + 1))], [o]),
    ixErr('InsufficientFunds'));
  assert.deepEqual(await send([withdrawIx(VAULT, v.publicKey, o.publicKey, 2n ** 64n - 1n)], [o]),
    ixErr('InsufficientFunds'));
  const ix = withdrawIx(VAULT, v.publicKey, o.publicKey, BigInt(SOL + 1));
  const m = new Transaction({ feePayer: payer.publicKey, recentBlockhash: PublicKey.default.toBase58() }).add(ix);
  const vaultIndex = m.compileMessage().accountKeys.findIndex((k) => k.equals(v.publicKey));
  assert.deepEqual(await send([ix], [o]), { InsufficientFundsForRent: { account_index: vaultIndex } });
  assert.deepEqual([await bal(v.publicKey), await bal(o.publicKey)], [vb, ob]);
});

test('instruction data other than [0] or [1, u64] is refused', async () => {
  const o = await owner(), v = await readyVault(o, SOL);
  for (const d of [[], [2], [1], [0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) {
    const ix = new TransactionInstruction({ programId: VAULT, data: Buffer.from(d), keys: [
      { pubkey: v.publicKey, isSigner: false, isWritable: true }, { pubkey: o.publicKey, isSigner: true, isWritable: true }] });
    assert.deepEqual(await send([ix], [o]), ixErr('InvalidInstructionData'), `data [${d}]`);
  }
});
