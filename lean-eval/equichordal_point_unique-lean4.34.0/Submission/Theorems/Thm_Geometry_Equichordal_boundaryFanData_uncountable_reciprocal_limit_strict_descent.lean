import Submission.P2M.Sol_e42ea05e94874e6c91eae7ac5d9b9789
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Submission.Definitions.Def_Geometry_Equichordal_HolomorphicEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Mathlib.Topology.Sequences

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_uncountable_reciprocal_limit_strict_descent (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ r : ℝ, 0 < r ∧ r < D.r ∧
      ∀ (N : ℕ) (S : Set ℂ) (c : ℂ), ¬ S.Countable → c ≠ 0 →
      ∀ (u v : ℂ → ℕ → List Bool) (p : ℂ → ℕ → ℂ × ℂ),
        (∀ z ∈ S, ∀ n, ‖(p z n).1‖ ≤ r ∧ ‖(p z n).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto (p z) atTop (𝓝 (z, (D.B.μ : ℂ)^N * c / z))) →
        (∀ z ∈ S, Function.Injective (fun n =>
          (fanWordCore (u z n), fanWordCore (v z n)))) →
        (∀ z ∈ S, ∀ n, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D (u z n) (p z n).1) ∧
          H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v z n) (p z n).2)) →
        ∃ a : ℝ, a ∈ fanCharacteristicSet cfg.b ∧ 0 < a ∧ a ≤ ν ∧
          (a : ℂ) * c ∈ boundaryHorizontalConstantProductSpectrum D := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution)
    | (revert cfg D; exact _root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution)
    | (apply _root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution <;> assumption)
    | exact _root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution
    | (intros; apply _root_.P2M_Sol_e42ea05e94874e6c91eae7ac5d9b9789.solution <;> assumption)
