import Submission.P2M.Sol_220fcee9f787458c95bd936b0fbdf2db
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_principal_history_extension (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ (N : ℕ) (A B : List Bool) (z t : ℂ)
        (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ < r → ‖t‖ < r →
        H.val 0 = affineToCP2 (-boundaryFanPhase D A z) →
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D B t) →
        ∀ k : ℕ, ∃ G : CartesianProjectiveHistory (cfg.b : ℂ) (N + 2 * k),
          G.val 0 = affineToCP2
            (-boundaryFanPhase D (A.drop k) ((D.B.μ : ℂ) ^ k * z)) ∧
          G.val (Fin.last (N + 2 * k)) = affineToCP2
            (boundaryFanPhase D (B.drop k) ((D.B.μ : ℂ) ^ k * t)) ∧
          ((D.B.μ : ℂ) ^ k * z) * ((D.B.μ : ℂ) ^ k * t) /
              (D.B.μ : ℂ) ^ (N + 2 * k) = z * t / (D.B.μ : ℂ) ^ N := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution)
    | (revert cfg D; exact _root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution)
    | (apply _root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution <;> assumption)
    | exact _root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution
    | (intros; apply _root_.P2M_Sol_220fcee9f787458c95bd936b0fbdf2db.solution <;> assumption)
