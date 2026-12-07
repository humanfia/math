import Submission.P2M.Sol_f55d21d50fbb46598a5d3ed43d7131c7
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_reversal_iff (b : ℂ) (p q : Fin 3 → ℂ) :
    CartesianHomogeneousEquationsOn b p q ↔
      CartesianHomogeneousEquationsOn (-b) q p := by
  first
    | (revert b p q; exact @_root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution)
    | (revert b p q; exact no_implicit_lambda% _root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution)
    | (revert b p q; exact _root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution)
    | (apply _root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution <;> assumption)
    | exact _root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution
    | (intros; apply _root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution <;> assumption)
