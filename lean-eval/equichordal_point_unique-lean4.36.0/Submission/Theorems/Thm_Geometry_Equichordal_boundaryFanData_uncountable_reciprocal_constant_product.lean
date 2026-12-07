import Submission.P2M.Sol_ac90c8adeefb468183dea41d86f84d5c
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum

open Geometry.Equichordal Set Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_uncountable_reciprocal_constant_product (cfg : GeneralizedConfig)
    (D : BoundaryFanData cfg) :
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ (N : ℕ) (u v : List Bool) (κ : ℂ), κ ≠ 0 →
        (¬ {z : ℂ | ‖z‖ < r ∧ ‖κ / z‖ < r ∧
          ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u z) ∧
            H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D v (κ / z))}.Countable) →
        κ / (D.B.μ : ℂ)^N ∈ boundaryHorizontalConstantProductSpectrum D := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution)
    | (revert cfg D; exact _root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution)
    | (apply _root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution <;> assumption)
    | exact _root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution
    | (intros; apply _root_.P2M_Sol_ac90c8adeefb468183dea41d86f84d5c.solution <;> assumption)
