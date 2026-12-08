-- Read by scripts/check-axioms.sh: every pool theorem and non-vacuity obligation, with the axioms it depends on.
import Pool.Theorems
import Pool.RefinementTheorems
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

-- The forked lean-svm's BLS12-381 syscall model (opaque curve functions, no new axiom).
#print axioms LeanSVM.sysCurveGroupOp_spec
#print axioms LeanSVM.sysCurvePairingMap_spec
