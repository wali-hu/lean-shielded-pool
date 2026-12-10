// Test-only setup for PR9's must-fail case (docs/SPEC.md §4.6), run by scripts/test-pool.sh before the validator
// starts: writes an account dump for `solana-test-validator --account` of a pool that the program itself cannot
// produce. Owned by the program under test, 528 bytes, 2 real commitments (from circuit/'s `pool note`), no
// withdrawals, and 1 lamport short of rentPool + 2 × denom.
// Usage: node tests/preload-pool.ts PROGRAM_ID OUT.json   Prints: POOL_ADDRESS SECRET1 SECRET2
import { execFileSync } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { writeFileSync } from 'node:fs';
import { Keypair } from '@solana/web3.js';

const [program, out] = process.argv.slice(2);
const PROVER = process.env.PROVER ?? 'circuit/target/release/pool';
const RENT_POOL = 4_565_760;   // (128 + 528) × 6,960: the program's `rentPool`
const DENOM = 100_000_000;

const secrets = [randomBytes(31).toString('hex'), randomBytes(31).toString('hex')];
const data = Buffer.alloc(528);
data.writeBigUInt64LE(2n, 0);                                  // depositCount = 2, withdrawCount = 0
for (const [k, s] of secrets.entries()) {
  const com = execFileSync(PROVER, ['note', s]).toString().trim().split(' ')[0];
  Buffer.from(com, 'hex').copy(data, 16 + 32 * k);
}
const pool = Keypair.generate().publicKey.toBase58();
writeFileSync(out, JSON.stringify({ pubkey: pool, account: { lamports: RENT_POOL + 2 * DENOM - 1,
  data: [data.toString('base64'), 'base64'], owner: program, executable: false, rentEpoch: 0, space: 528 } }));
console.log(pool, ...secrets);
