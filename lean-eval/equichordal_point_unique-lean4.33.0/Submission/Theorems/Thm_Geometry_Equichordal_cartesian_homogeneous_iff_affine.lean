import Submission.P2M.Sol_5c9ba211cae6402586bdc6e5b83b0552
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_iff_affine (b : ℂ) (p q : Fin 3 → ℂ) (hp : p 2 ≠ 0) (hq : q 2 ≠ 0) :
    CartesianHomogeneousEquationsOn b p q ↔
      CartesianAffineRelation b (p 0 / p 2, p 1 / p 2)
        (q 0 / q 2, q 1 / q 2) := by
  first
    | (revert b p q hp hq; exact @_root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution)
    | (revert b p q hp hq; exact no_implicit_lambda% _root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution)
    | (revert b p q hp hq; exact _root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution)
    | (apply _root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution <;> assumption)
    | exact _root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution
    | (intros; apply _root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution <;> assumption)
