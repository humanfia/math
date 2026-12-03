import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientInterpolation


/-- The exact raw finite coefficient reduction proposed for the split. -/
theorem Submission.br3_weighted_coefficients_of_unit_populations :
    ∀ C₀ Q Cu B δ : ℝ, 1 ≤ C₀ → 0 ≤ Q → 0 < Cu → 1 ≤ B → 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ n m : ℕ,
    ∀ (V : Fin n → EuclideanSpace ℝ (Fin 2)) (T : Fin n → Fin m → ℂ),
    (n : ℝ) ≤ C₀ * lam ^ Q →
    (∀ (F : Finset (Fin n)) (u : Fin n → ℂ), (∀ i ∈ F, ‖u i‖ ≤ 1) →
      ∀ K : ℝ, 0 < K →
      (∀ (cap : Finset (Fin n)), cap ⊆ F → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
        ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
          (z : EuclideanSpace ℝ (Fin 2)),
        (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
        (cap.card : ℝ) ≤ K * lam ^ (-(a + b))) →
      (∑ j, ‖∑ i ∈ F, u i * T i j‖ ^ 3) ≤ Cu * lam ^ δ * F.card * Real.sqrt K) →
    ∀ (co : Fin n → ℂ) (s : ℝ), 0 < s →
    (∑ i, ‖co i‖ ^ 2) ≤ B * s →
    (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B * s →
    (∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        (z : EuclideanSpace ℝ (Fin 2)),
      (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
      (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B * lam ^ (-(a + b))) →
    (∑ j, ‖∑ i, co i * T i j‖ ^ 3) ≤ C * lam ^ (2 * δ) * s := by
  intro C₀ Q Cu B δ hC₀ hQ hCu hB hδ
  exact Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.weighted_of_unit C₀ Q Cu B δ hC₀ hQ hCu hB hδ

