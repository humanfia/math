import Submission.P2M.Sol_0f747be3dc94439e9834b2cd0da23772
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.principal_fan_predecessor_lipschitz (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let L := (1 + μ) / (2 * μ ^ 2)
    0 < μ ∧ μ < 1 ∧ 0 < L ∧ L * μ ^ 2 < 1 ∧
    ∃ r : ℝ, 0 < r ∧ ball ((-1 / 2 : ℂ), (0 : ℂ)) r ⊆ fanPredecessorDomain (b : ℂ) ∧
      ∀ p ∈ ball ((-1 / 2 : ℂ), (0 : ℂ)) r,
      ∀ q ∈ ball ((-1 / 2 : ℂ), (0 : ℂ)) r,
        ‖fanPredecessor (b : ℂ) false p - fanPredecessor (b : ℂ) false q‖ ≤
          L * ‖p - q‖ := by
  first
    | (revert b hb hb'; exact @_root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution)
    | (revert b hb hb'; exact no_implicit_lambda% _root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution)
    | (revert b hb hb'; exact _root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution)
    | (apply _root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution <;> assumption)
    | exact _root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution
    | (intros; apply _root_.P2M_Sol_0f747be3dc94439e9834b2cd0da23772.solution <;> assumption)
