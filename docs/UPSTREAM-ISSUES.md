# `lsk prove` results and upstream issue drafts

Every `lsk prove` run on our code is recorded here (owner rule 4). For each `NOT PROVEN`: program, instruction,
exit path or program counter, the blocking construct, time and memory, and the exact output. Entries are drafts;
the owner decides what to file upstream (MidTermDev/lean-solana-kit or aeyakovenko/lean-svm).

| Date | Program | Result | Where | Blocking construct | Time / memory | Draft issue |
|---|---|---|---|---|---|---|
| — | — | no runs yet | — | — | — | — |

Expected from reading lsk v0.2.0 (to be confirmed, not yet observed):
* Pool withdraw: the BLS12-381 syscalls (`sol_curve_group_op`, `sol_curve_pairing_map`) are not in lsk's sBPF model.
* Pool: loops over commitment/nullifier slots, unless unrolled.
