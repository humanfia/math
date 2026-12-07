import Submission.P2M.Sol_24049a42636449e89b5d623f16fe71a4
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_scaling_iff (b : ℂ) (p q : Fin 3 → ℂ)
    (a c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0) :
    CartesianHomogeneousEquationsOn b (a • p) (c • q) ↔
      CartesianHomogeneousEquationsOn b p q := by
  first
    | (revert b p q a c ha hc; exact @_root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution)
    | (revert b p q a c ha hc; exact no_implicit_lambda% _root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution)
    | (revert b p q a c ha hc; exact _root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution)
    | (apply _root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution <;> assumption)
    | exact _root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution
    | (intros; apply _root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution <;> assumption)
