import Submission.P2M.Sol_8b04d0136cb4421fb590a10349923f57
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Mathlib.Data.Set.Countable

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_uncountable_principal_horizontal_incidence (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (N : ℕ) (κ : ℂ) (hκ : κ ≠ 0)
    (hunc : ¬ {z : ℂ | ‖z‖ < D.r ∧ ‖κ / z‖ < D.r ∧
      ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
        H.val 0 = affineToCP2 (-boundaryFanPhase D [] z) ∧
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D [] (κ / z))}.Countable) :
    ¬ {z : ℂ | ∃ (hz : z ∈ ball (0 : ℂ) D.r) (ht : κ / z ∈ ball (0 : ℂ) D.r),
      (⟨z, hz⟩, ⟨κ / z, ht⟩) ∈ boundaryHorizontalEndpointMatches D N}.Countable := by
  first
    | (revert cfg D N κ hκ hunc; exact @_root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution)
    | (revert cfg D N κ hκ hunc; exact no_implicit_lambda% _root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution)
    | (revert cfg D N κ hκ hunc; exact _root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution)
    | (apply _root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution <;> assumption)
    | exact _root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution
    | (intros; apply _root_.P2M_Sol_8b04d0136cb4421fb590a10349923f57.solution <;> assumption)
