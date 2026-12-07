import Submission.P2M.Sol_434a4cceac4e463b9014e4b65435c6bc
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.signed_cone_output_relation (b : ℂ) (p : SignedHomogeneousTuple)
    (hc : signedConeEquation b p) :
    CartesianHomogeneousEquationsOn b p.toHomogeneousTriple.toVector
      (signedConeOutput b p).toVector := by
  first
    | (revert b p hc; exact @_root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution)
    | (revert b p hc; exact no_implicit_lambda% _root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution)
    | (revert b p hc; exact _root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution)
    | (apply _root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution <;> assumption)
    | exact _root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution
    | (intros; apply _root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution <;> assumption)
