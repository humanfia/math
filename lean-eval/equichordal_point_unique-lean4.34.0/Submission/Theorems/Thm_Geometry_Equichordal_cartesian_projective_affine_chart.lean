import Submission.P2M.Sol_481616a5deff48039d61f68aa9ed9cf7
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_affine_chart (b : ℂ) :
    IsOpenEmbedding affineToCP2 ∧
    (∀ (p : Fin 3 → ℂ) (hp : p ≠ 0), p 2 ≠ 0 →
      projectivizeVector 2 p hp = affineToCP2 (p 0 / p 2, p 1 / p 2)) ∧
    (∀ p q : ℂ × ℂ,
      CartesianProjectiveRelation b (affineToCP2 p) (affineToCP2 q) ↔
        CartesianAffineRelation b p q) := by
  first
    | (revert b; exact @_root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution)
    | (revert b; exact _root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution)
    | (apply _root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution <;> assumption)
    | exact _root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution
    | (intros; apply _root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution <;> assumption)
