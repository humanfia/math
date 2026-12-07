import Submission.P2M.Sol_b9fa1fdf87d74d34b3e07a98634793c4
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveDivisors
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesianProjectiveExceptionalLocus_compl (b : ℂ) (p : CP2) :
    p ∉ cartesianProjectiveExceptionalLocus b ↔
      ∃ z : ℂ × ℂ, p = affineToCP2 z ∧
        (z.1 - b) ^ 2 + z.2 ^ 2 ≠ 0 ∧ (z.1 + b) ^ 2 + z.2 ^ 2 ≠ 0 := by
  first
    | (revert b p; exact @_root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution)
    | (revert b p; exact no_implicit_lambda% _root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution)
    | (revert b p; exact _root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution)
    | (apply _root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution <;> assumption)
    | exact _root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution
    | (intros; apply _root_.P2M_Sol_b9fa1fdf87d74d34b3e07a98634793c4.solution <;> assumption)
