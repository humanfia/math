import Submission.P2M.Sol_419f18774a804547abeef0e5c8eae74b
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_homogeneous_finite_isotropic_fiber (b : ℂ) (p q : Fin 3 → ℂ) (hp2 : p 2 ≠ 0) (hq : q ≠ 0)
    (hD : (p 0 - b * p 2) ^ 2 + p 1 ^ 2 = 0)
    (hcenter : ¬ (p 0 = b * p 2 ∧ p 1 = 0)) :
    CartesianHomogeneousEquationsOn b p q ↔
      ∃ c : ℂ, c ≠ 0 ∧ q = c • ![p 0 - b * p 2, p 1, 0] := by
  first
    | (revert b p q hp2 hq hD hcenter; exact @_root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution)
    | (revert b p q hp2 hq hD hcenter; exact no_implicit_lambda% _root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution)
    | (revert b p q hp2 hq hD hcenter; exact _root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution)
    | (apply _root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution <;> assumption)
    | exact _root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution
    | (intros; apply _root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution <;> assumption)
