import Submission.Obl.k4_profile_adapted_quadratic_completion.LargeRho

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open Model

abbrev SmallRhoAssertion : Prop := (Multilinear → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ, 0 ≤ d₁ → d₁ < 1 → 0 < κ₁ → κ₁ ≤ 1 → 0 < S → 0 < η → 0 < ρ → ρ < 1/2 → d₁+ρ < 1 → ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D → ∀ J : ℕ, 1 ≤ J → DenseJet D J → ∀ e : ℝ, 0 < e → e ≤ 1/8 → ∃ e0 θ : ℝ, 0 < e0 ∧ e0 ≤ 1/8 ∧ 0 < θ ∧ θ ≤ (1-d₁)*ρ/1000 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ), Grid κ₁ ρ m s gain δ₀ u0 → δ₀ ≤ θ*gain → gain ≤ e0 → gain ≤ e*κ₁^2/64 → CompletionAt cc J D 2 d₁ κ₁ S η ρ e m s gain δ₀ u0)

/-- The exact frozen completion assertion reduces to the remaining
regime `rho < 1/2`, with its order of thresholds unchanged. -/
theorem assertion_of_small_rho (hsmall : SmallRhoAssertion) : Model.Assertion := by
  intro hmk cc hcc d₁ κ₁ S η ρ hd hd1 hκ₁ hκ₁1 hS hη hρ hsum
  by_cases hlarge : 1 / 2 ≤ ρ
  · refine ⟨0, ?_⟩
    intro D hD J hJ hjet e he he8
    refine ⟨1 / 8, (1 - d₁) * ρ / 1000, by norm_num, le_rfl, ?_, le_rfl, ?_⟩
    · exact div_pos (mul_pos (sub_pos.mpr hd1) hρ) (by norm_num)
    · intro m s gain δ₀ u0 hgrid hratio hgain hfit
      exact completionAt_large_rho cc J D 2 d₁ κ₁ S η ρ e m s gain δ₀ u0 hd hlarge hgrid
  · exact hsmall hmk cc hcc d₁ κ₁ S η ρ hd hd1 hκ₁ hκ₁1 hS hη hρ
      (lt_of_not_ge hlarge) hsum

end Submission.Obl.k4_profile_adapted_quadratic_completion
