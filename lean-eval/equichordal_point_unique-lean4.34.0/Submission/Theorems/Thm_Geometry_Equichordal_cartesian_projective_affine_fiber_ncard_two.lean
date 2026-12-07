import Submission.P2M.Sol_a4f7e48a07e441428d28eca1a8e25714
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_affine_fiber_ncard_two (b : ℂ) (p : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0) :
    {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q} =
      affineToCP2 '' {q : ℂ × ℂ | CartesianAffineRelation b p q} ∧
    {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q}.Finite ∧
    {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q}.ncard = 2 := by
  first
    | (revert b p hp; exact @_root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution)
    | (revert b p hp; exact no_implicit_lambda% _root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution)
    | (revert b p hp; exact _root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution)
    | (apply _root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution <;> assumption)
    | exact _root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution
    | (intros; apply _root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution <;> assumption)
