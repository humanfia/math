import Submission.P2M.Sol_3afe1470f9b04b889740ad0bd5f33573
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Analysis.Normed.Group.Continuity

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanMajorant_uniform_local_bounds (P Q A R : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hR : 0 < R) (hsmall : A * R ^ 2 ≤ 1 / 2) :
    (∀ (k : ℤ) (φ : ℂ → ℂ × ℂ), FanMajorantBound P Q A R k φ →
      ∀ z ∈ ball (0 : ℂ) R,
        ‖φ z - (fanHalfCenter k, 0)‖ ≤ max (4 * P * ‖z‖ ^ 2) (2 * Q * ‖z‖) ∧
        ‖φ z - (fanHalfCenter k, 0)‖ ≤ max (4 * P * R ^ 2) (2 * Q * R)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ (k : ℤ) (φ : ℂ → ℂ × ℂ), FanMajorantBound P Q A R k φ →
        ∀ z ∈ ball (0 : ℂ) r, ‖φ z - (fanHalfCenter k, 0)‖ < ρ) := by
  first
    | (revert P Q A R hP hQ hA hR hsmall; exact @_root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution)
    | (revert P Q A R hP hQ hA hR hsmall; exact no_implicit_lambda% _root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution)
    | (revert P Q A R hP hQ hA hR hsmall; exact _root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution)
    | (apply _root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution <;> assumption)
    | exact _root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution
    | (intros; apply _root_.P2M_Sol_3afe1470f9b04b889740ad0bd5f33573.solution <;> assumption)
