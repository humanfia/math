import ChallengeDeps

open MeasureTheory

/-- Theorem 1.1: for every `δ > 0` there is a finite constant `C_δ` with
`‖T_δ f‖_{L³(ℝ³)} ≤ C_δ ‖f‖_{L³(ℝ³)}` for all Schwartz functions `f`. (By interpolation and
duality this gives boundedness on `L^p(ℝ³)` for all `δ > max{3|1/p - 1/2| - 1/2, 0}`.) -/
theorem bochner_riesz_three (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      eLpNorm (bochnerRiesz δ f) 3 volume ≤ ENNReal.ofReal C * eLpNorm (⇑f) 3 volume := by
  sorry
