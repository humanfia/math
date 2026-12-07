import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set MeasureTheory

/-- The Cauchy-Schwarz estimate on a compact interval, in squared form. -/
lemma sq_intervalIntegral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hgI : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have hg2I : IntervalIntegrable (fun t => (g t) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab.le
  let m := ∫ t in a..b, g t
  have hn : 0 ≤ ∫ t in a..b, ((b - a) * g t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have heq : (∫ t in a..b, ((b - a) * g t - m) ^ 2) =
      (b - a) ^ 2 * (∫ t in a..b, (g t) ^ 2) - (b - a) * m ^ 2 := by
    calc
      _ = ∫ t in a..b, (b - a) ^ 2 * (g t) ^ 2 - (2 * (b - a) * m) * g t + m ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((hg2I.const_mul _).sub (hgI.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub (hg2I.const_mul _) (hgI.const_mul _)]
        simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul]
        dsimp [m]
        ring
  rw [heq] at hn
  have hpos : 0 < b - a := sub_pos.mpr hab
  nlinarith [mul_nonneg hpos.le hn]

/-- A curve's squared displacement is bounded by time length times squared-speed energy. -/
lemma sq_norm_sub_le_intervalIntegral_sq {F : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hFc : ContinuousOn F (Icc a b))
    (hFd : DifferentiableOn ℝ F (Ioo a b)) (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ t ∈ Ioo a b, ‖deriv F t‖ ≤ g t) :
    ‖F b - F a‖ ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  have hnorm := norm_sub_le_integral_of_norm_deriv_le_of_le hab hFc hFd
    (Filter.Eventually.of_forall hbound) (hg.intervalIntegrable_of_Icc hab)
  have hsq : ‖F b - F a‖ ^ 2 ≤ (∫ t in a..b, g t) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).mpr hnorm
  exact hsq.trans (sq_intervalIntegral_le hab hg)

end Submission.Obl.jordan_biholomorph_uniform_continuity
