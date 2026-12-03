import Submission.Lib.K4ModelReduction.PlankCaps
import Submission.Lib.K4ModelReduction.RawSupport

/-!
Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper.
 The projected full-time cap for the unchanged indexed smoothing prior. -/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory Metric Set
open scoped ENNReal

theorem raw_projected_full_time_plank_cap {n : ℕ}
    (b s : Fin n → EuclideanSpace ℝ (Fin 3)) {δ R c₀ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hR : 0 ≤ R) (hc₀ : 0 < c₀)
    (hb : ∀ i, ‖b i‖ ≤ R) (hs : ∀ i, ‖s i‖ ≤ R)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (s i) (s j))
    (hmass : c₀ ≤ (n : ℝ) * δ ^ 3)
    (c w e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : inner ℝ e₁ e₂ = 0)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    rawSmoothedTrajectoryLaw b s δ {l | ∀ t ∈ Icc (0 : ℝ) 1,
      |inner ℝ (baseProjection ((coefficientPairEquiv l.2).1 +
        t • (coefficientPairEquiv l.2).2) - c - t • w) e₁| ≤ a ∧
      |inner ℝ (baseProjection ((coefficientPairEquiv l.2).1 +
        t • (coefficientPairEquiv l.2).2) - c - t • w) e₂| ≤ β} ≤
      ENNReal.ofReal (32 * (48 / (Real.pi * c₀)) * (R + δ / 4) * a * β) := by
  have hdom (Z : Set (EuclideanSpace ℝ (Fin 3))) :
      rawSmoothedTrajectoryLaw b s δ {l | (coefficientPairEquiv l.2).2 ∈ Z} ≤
        ENNReal.ofReal (48 / (Real.pi * c₀)) * volume Z := by
    simpa only [coefficientPairEquiv_slope_vector] using
      rawSmoothedTrajectoryLaw_slope_preimage_le b s hn hδ hc₀ hsep hmass Z
  have hhidden : ∀ᵐ l ∂rawSmoothedTrajectoryLaw b s δ,
      |(coefficientPairEquiv l.2).2 2| ≤ R + δ / 4 := by
    filter_upwards [rawSmoothedTrajectoryLaw_coefficient_bound b s hn hδ hb hs] with l hl
    rw [coefficientPairEquiv_slope]
    exact hl 5
  exact projected_full_time_plank_cap (rawSmoothedTrajectoryLaw b s δ)
    (fun l => (coefficientPairEquiv l.2).1) (fun l => (coefficientPairEquiv l.2).2)
    (by positivity) (by positivity) hdom hhidden c w e₁ e₂ he₁ he₂ he ha hβ

end Submission.Lib.K4ModelReduction
