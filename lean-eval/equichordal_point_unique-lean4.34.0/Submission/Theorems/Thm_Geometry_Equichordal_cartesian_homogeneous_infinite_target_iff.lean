import Submission.P2M.Sol_acd05a2c76e946d89380e2defd0b7ee0
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_infinite_target_iff (b : ℂ) (p q : Fin 3 → ℂ)
    (hp : p 2 ≠ 0) (hq : q ≠ 0) (hq2 : q 2 = 0) :
    CartesianHomogeneousEquationsOn b p q ↔
      ∃ s : Bool, q 0 ≠ 0 ∧ q 1 = isotropicSign s * q 0 ∧
        p 1 = isotropicSign s * (p 0 - b * p 2) := by
  first
    | (revert b p q hp hq hq2; exact @_root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution)
    | (revert b p q hp hq hq2; exact no_implicit_lambda% _root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution)
    | (revert b p q hp hq hq2; exact _root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution)
    | (apply _root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution <;> assumption)
    | exact _root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution
    | (intros; apply _root_.P2M_Sol_acd05a2c76e946d89380e2defd0b7ee0.solution <;> assumption)
