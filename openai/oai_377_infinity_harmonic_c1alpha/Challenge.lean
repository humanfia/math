import ChallengeDeps

/-- Theorem 1.1 (uniform interior estimate): for every `d ≥ 3` there are `α_d ∈ (0, 1/3]` and
`C_d < ∞` such that every bounded infinity-harmonic `u ∈ C(B₁)` is `C^{1,α_d}` on `B_{1/2}` with
`‖∇u‖_{L∞(B_{1/2})} + [∇u]_{C^{0,α_d}(B_{1/2})} ≤ C_d osc_{B₁} u`. -/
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
  sorry
