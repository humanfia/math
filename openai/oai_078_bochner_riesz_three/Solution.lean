import ChallengeDeps
import Submission

open MeasureTheory

theorem bochner_riesz_three (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      eLpNorm (bochnerRiesz δ f) 3 volume ≤ ENNReal.ofReal C * eLpNorm (⇑f) 3 volume := by
  exact Submission.bochner_riesz_three δ hδ
