-- Read by scripts/check-axioms.sh: every pool theorem and non-vacuity obligation (model and program), with the axioms it depends on.
import Pool.Theorems
import Pool.RefinementTheorems
import Pool.ProgramHistory
import Pool.VerifierFrame
import Pool.Dispatch
open Pool
#print axioms nullifier_once
#print axioms withdrawn_le_deposited
#print axioms only_valid_proof
#print axioms backed_by_distinct_deposits
#print axioms nv1a
#print axioms nv1b
#print axioms nv2a
#print axioms nv2b
#print axioms nv3a
#print axioms nv3b
#print axioms nv4a
#print axioms nv4b
open PoolProgram.Examples
#print axioms nv_r_t6
#print axioms nv_r_a3
#print axioms nv_r_fresh
#print axioms nv_rb

-- The pool program: R for both handlers, its (a) witnesses, and P1-P4 for every history of program runs.
open PoolProgram
#print axioms deposit_refines
#print axioms withdraw_refines
#print axioms program_refines
#print axioms nv_ra_deposit
#print axioms nv_ra_withdraw
#print axioms history_decodes
#print axioms history_p1
#print axioms history_p2
#print axioms history_p3
#print axioms history_p4
#print axioms nv_history
-- The deployed verifier routine: A3's frame half, its guard, and A3 from its answer half alone.
#print axioms verify_frame
#print axioms verify_inputs_apart
#print axioms guard_of_layout
#print axioms a3_of_answer
#print axioms verify_refuses_heap_pool
#print axioms verify_refuses_scratch_nullifier
#print axioms verify_refuses_wrapping_proof
-- The entrypoint's dispatch (PR8): every success is one handler's, and the right shape runs exactly that handler.
#print axioms entrypoint_ok
#print axioms entrypoint_count
#print axioms entrypoint_deposit
#print axioms entrypoint_withdraw

-- The forked lean-svm's BLS12-381 syscall model (opaque curve functions, no new axiom).
#print axioms LeanSVM.sysCurveGroupOp_spec
#print axioms LeanSVM.sysCurvePairingMap_spec
