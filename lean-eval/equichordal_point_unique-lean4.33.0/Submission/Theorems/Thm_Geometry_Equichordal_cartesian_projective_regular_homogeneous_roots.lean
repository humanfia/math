import Submission.P2M.Sol_2d3e4e03ff6d42b99f63482e8d5da604
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_regular_homogeneous_roots (b : ℂ) (P : Fin 3 → ℂ) (hP : P ≠ 0) (hZ : P 2 ≠ 0)
    (hD : (P 0 - b * P 2) ^ 2 + P 1 ^ 2 ≠ 0) :
    let D := (P 0 - b * P 2) ^ 2 + P 1 ^ 2
    let V : ℂ → Fin 3 → ℂ := fun r =>
      ![-P 0 * r + P 2 * (P 0 - b * P 2), P 1 * (P 2 - r), r * P 2]
    (∀ r, r ^ 2 = D → ∃ hv : V r ≠ 0,
      CartesianProjectiveRelation b (projectivizeVector 2 P hP)
        (projectivizeVector 2 (V r) hv)) ∧
    (∀ q : CP2, CartesianProjectiveRelation b (projectivizeVector 2 P hP) q ↔
      ∃ r : ℂ, r ^ 2 = D ∧ ∃ hv : V r ≠ 0,
        q = projectivizeVector 2 (V r) hv) := by
  first
    | (revert b P hP hZ hD; exact @_root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution)
    | (revert b P hP hZ hD; exact no_implicit_lambda% _root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution)
    | (revert b P hP hZ hD; exact _root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution)
    | (apply _root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution <;> assumption)
    | exact _root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution
    | (intros; apply _root_.P2M_Sol_2d3e4e03ff6d42b99f63482e8d5da604.solution <;> assumption)
