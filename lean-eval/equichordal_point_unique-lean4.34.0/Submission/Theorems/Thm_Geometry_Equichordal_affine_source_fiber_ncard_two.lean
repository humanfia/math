import Submission.P2M.Sol_b3abab08ea7644e8943d92522fba370f
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Data.Set.Card

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affine_source_fiber_ncard_two (b : ℂ) (p : ℂ × ℂ)
    (hp : (p.1 - b)^2 + p.2^2 ≠ 0) :
    Set.ncard {z : ℂ × ℂˣ | (affineRelationParam b z).1 = p} = 2 := by
  first
    | (revert b p hp; exact @_root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution)
    | (revert b p hp; exact no_implicit_lambda% _root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution)
    | (revert b p hp; exact _root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution)
    | (apply _root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution <;> assumption)
    | exact _root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution
    | (intros; apply _root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution <;> assumption)
