import Submission.P2M.Sol_cc53c98da9d24fa581921c3e91949e8b
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_iff_unique_parameters (b : ℂ) (p q : ℂ × ℂ) :
    CartesianAffineRelation b p q ↔
      ∃! z : ℂ × ℂˣ, affineRelationParam b z = (p, q) := by
  first
    | (revert b p q; exact @_root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution)
    | (revert b p q; exact no_implicit_lambda% _root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution)
    | (revert b p q; exact _root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution)
    | (apply _root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution <;> assumption)
    | exact _root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution
    | (intros; apply _root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution <;> assumption)
