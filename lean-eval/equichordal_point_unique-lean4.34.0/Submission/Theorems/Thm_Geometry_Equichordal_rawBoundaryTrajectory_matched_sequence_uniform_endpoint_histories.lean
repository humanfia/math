import Submission.P2M.Sol_51d71131e43b45a08d274296973841f2
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Mathlib.Analysis.SpecificLimits.Basic

open Geometry.Equichordal Filter Topology Set Function Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_matched_sequence_uniform_endpoint_histories (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (J : CP2 → CP2) (hJ : ∀ w : ℂ × ℂ, J (affineToCP2 w) = affineToCP2 (-w))
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ a : ℝ, 0 < a → ∀ c : ℂ, ∃ N : ℕ, 0 < N ∧
        ∀ (A B : ℕ → DirectLimit (BoundaryAnchoredHistory D) T.transition) (z : ℂ),
          a ≤ ‖z‖ → ‖z‖ ≤ r / 2 →
          Tendsto (T.parameter ∘ A) atTop (𝓝 z) →
          Tendsto (T.parameter ∘ B) atTop (𝓝 (c / z)) →
          (∀ n, T.phase (B n) = J (T.phase (A n))) →
          ∃ (k : ℕ) (u v : ℕ → List Bool) (p : ℕ → ℂ × ℂ),
            (∀ n, p n = (T.parameter (A (n + k)),
              T.parameter (T.shift^[N] (B (n + k))))) ∧
            Tendsto p atTop (𝓝 (z, (D.B.μ : ℂ)^N * c / z)) ∧
            ∀ n, fanWordCore (u n) = u n ∧ fanWordCore (v n) = v n ∧
              ‖(p n).1‖ < r ∧ ‖(p n).2‖ < r ∧
              T.phase (A (n + k)) = affineToCP2 (boundaryFanPhase D (u n) (p n).1) ∧
              T.phase (T.shift^[N] (B (n + k))) =
                affineToCP2 (boundaryFanPhase D (v n) (p n).2) ∧
              ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
                H.val 0 = affineToCP2 (-boundaryFanPhase D (u n) (p n).1) ∧
                H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v n) (p n).2) ∧
                ∀ i : Fin (N + 1), H.val i = T.phase (T.shift^[i.val] (B (n + k))) := by
  first
    | (revert cfg D T J hJ R hR; exact @_root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution)
    | (revert cfg D T J hJ R hR; exact no_implicit_lambda% _root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution)
    | (revert cfg D T J hJ R hR; exact _root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution)
    | (apply _root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution <;> assumption)
    | exact _root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution
    | (intros; apply _root_.P2M_Sol_51d71131e43b45a08d274296973841f2.solution <;> assumption)
