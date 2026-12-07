import Submission.P2M.Sol_b7ec4910fb2843d3859bb3df5c7fc0bf
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_fiber_ncard_two (b : ℂ) :
    (∀ p : ℂ × ℂ, (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0 →
      {q : ℂ × ℂ | CartesianAffineRelation b p q}.ncard = 2) ∧
    (∀ q : ℂ × ℂ, (q.1 + b) ^ 2 + q.2 ^ 2 ≠ 0 →
      {p : ℂ × ℂ | CartesianAffineRelation b p q}.ncard = 2) := by
  first
    | (revert b; exact @_root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution)
    | (revert b; exact _root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution)
    | (apply _root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution <;> assumption)
    | exact _root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution
    | (intros; apply _root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution <;> assumption)
