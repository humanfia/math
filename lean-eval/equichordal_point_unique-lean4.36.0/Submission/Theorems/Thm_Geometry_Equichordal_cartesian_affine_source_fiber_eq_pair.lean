import Submission.P2M.Sol_014614cbee4b41e48b505a71eabd08b6
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_source_fiber_eq_pair (b : ℂ) (p q : ℂ × ℂ)
    (h : CartesianAffineRelation b p q) (hp : p ≠ (b, 0)) :
    q ≠ - (2 : ℂ) • p - q ∧
      ∀ q' : ℂ × ℂ, CartesianAffineRelation b p q' ↔
        q' = q ∨ q' = - (2 : ℂ) • p - q := by
  first
    | (revert b p q h hp; exact @_root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution)
    | (revert b p q h hp; exact no_implicit_lambda% _root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution)
    | (revert b p q h hp; exact _root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution)
    | (apply _root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution <;> assumption)
    | exact _root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution
    | (intros; apply _root_.P2M_Sol_014614cbee4b41e48b505a71eabd08b6.solution <;> assumption)
