import Submission.P2M.Sol_ec954a37334848808a52737cbf994565
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Data.Set.Card

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_nonexceptional_fiber_cardinality (b : ℂ) (p : Fin 3 → ℂ) (hp : p ≠ 0)
    (hc : ¬ (p 0 = b * p 2 ∧ p 1 = 0))
    (hi : ¬ (p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 = 0)) :
    {q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q}.Finite ∧
    ({q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q}.ncard = 2 ↔
      p 2 ≠ 0 ∧ (p 0 - b * p 2) ^ 2 + p 1 ^ 2 ≠ 0) ∧
    ({q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q}.ncard = 1 ↔
      p 2 = 0 ∨ (p 0 - b * p 2) ^ 2 + p 1 ^ 2 = 0) := by
  first
    | (revert b p hp hc hi; exact @_root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution)
    | (revert b p hp hc hi; exact no_implicit_lambda% _root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution)
    | (revert b p hp hc hi; exact _root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution)
    | (apply _root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution <;> assumption)
    | exact _root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution
    | (intros; apply _root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution <;> assumption)
