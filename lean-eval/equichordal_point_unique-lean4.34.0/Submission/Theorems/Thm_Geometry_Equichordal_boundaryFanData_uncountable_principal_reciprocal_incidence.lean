import Submission.P2M.Sol_922cc135a69d460d837fcda196a20910
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Mathlib.Data.Set.Countable

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_uncountable_principal_reciprocal_incidence (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ (N : ℕ) (u v : List Bool) (κ : ℂ),
        (¬ {z : ℂ | ‖z‖ < r ∧ ‖κ / z‖ < r ∧
          ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u z) ∧
            H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D v (κ / z))}.Countable) →
        ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
          ¬ {z : ℂ | ‖z‖ < R ∧ ‖(D.B.μ : ℂ)^(2*k) * κ / z‖ < R ∧
            ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) (N + 2*k),
              H.val 0 = affineToCP2 (-boundaryFanPhase D [] z) ∧
              H.val (Fin.last (N + 2*k)) =
                affineToCP2 (boundaryFanPhase D [] ((D.B.μ : ℂ)^(2*k) * κ / z))}.Countable := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution)
    | (apply _root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution <;> assumption)
    | exact _root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution
    | (intros; apply _root_.P2M_Sol_922cc135a69d460d837fcda196a20910.solution <;> assumption)
