import ChallengeDeps
import Submission

theorem infinity_harmonic_c1alpha (d : ℕ) (hd : 3 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ ∃ C : ℝ,
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        IsInfinityHarmonic (Metric.ball 0 1) u →
        BddAbove (u '' Metric.ball 0 1) → BddBelow (u '' Metric.ball 0 1) →
        let osc := sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient u x‖ ≤ C * osc) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ‖gradient u x - gradient u y‖ ≤ C * osc * ‖x - y‖ ^ α) := by
  exact Submission.infinity_harmonic_c1alpha d hd
