import Submission.P2M.Sol_c091ebad9d3f4e65a49b637654767d10
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_core_principal_history_extension (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ)
    (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      (∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
        boundaryFanPhase D w z = boundaryFanPhase D (fanWordCore w) z) ∧
      ∀ (N : ℕ) (A B : List Bool) (z t : ℂ)
        (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ < r → ‖t‖ < r →
        H.val 0 = affineToCP2 (-boundaryFanPhase D A z) →
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D B t) →
        ∀ k : ℕ, (fanWordCore A).length ≤ k → (fanWordCore B).length ≤ k →
          ∃ G : CartesianProjectiveHistory (cfg.b : ℂ) (N + 2 * k),
            G.val 0 = affineToCP2
              (-boundaryFanPhase D [] ((D.B.μ : ℂ) ^ k * z)) ∧
            G.val (Fin.last (N + 2 * k)) = affineToCP2
              (boundaryFanPhase D [] ((D.B.μ : ℂ) ^ k * t)) ∧
            ((D.B.μ : ℂ) ^ k * z) * ((D.B.μ : ℂ) ^ k * t) /
                (D.B.μ : ℂ) ^ (N + 2 * k) = z * t / (D.B.μ : ℂ) ^ N := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution)
    | (apply _root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution <;> assumption)
    | exact _root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution
    | (intros; apply _root_.P2M_Sol_c091ebad9d3f4e65a49b637654767d10.solution <;> assumption)
