import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Adapted from: here:o001

Finite-interval integration by parts for an oscillatory complex exponential,
including endpoint terms and a fourfold estimate for a chain of derivatives.
Written in this tree from the pinned Mathlib API.
-/

open MeasureTheory Set

namespace Submission.Lib.BR3Oscillatory

noncomputable def oscPhase (ω t : ℝ) : ℂ :=
  Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ))

theorem norm_oscPhase (ω t : ℝ) : ‖oscPhase ω t‖ = 1 := by
  simp [oscPhase, Complex.norm_exp]

theorem hasDerivAt_oscPhase (ω t : ℝ) :
    HasDerivAt (oscPhase ω) ((ω : ℂ) * Complex.I * oscPhase ω t) t := by
  have hlin : HasDerivAt (fun s : ℝ => (ω : ℂ) * Complex.I * (s : ℂ))
      ((ω : ℂ) * Complex.I) t := by
    simpa using
      ((hasDerivAt_id t).ofReal_comp).const_mul ((ω : ℂ) * Complex.I)
  change HasDerivAt (fun s : ℝ => Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)))
    ((ω : ℂ) * Complex.I * Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ))) t
  convert hlin.cexp using 1
  ring

/-- Integration by parts with a finite interval and its endpoint terms retained. -/
theorem osc_integral_parts {a b ω : ℝ} {g g' : ℝ → ℂ}
    (hg : ContinuousOn g (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt g (g' t) t)
    (hgd : IntervalIntegrable g' volume a b) :
    ((ω : ℂ) * Complex.I) * (∫ t in a..b, oscPhase ω t * g t) =
      oscPhase ω b * g b - oscPhase ω a * g a -
        ∫ t in a..b, oscPhase ω t * g' t := by
  have he : Continuous (oscPhase ω) := by
    unfold oscPhase
    fun_prop
  have hed : Continuous (fun t => (ω : ℂ) * Complex.I * oscPhase ω t) := by
    exact continuous_const.mul he
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    he.continuousOn hg (fun t _ => hasDerivAt_oscPhase ω t) hd
    (hed.intervalIntegrable a b) hgd
  have heq : (∫ t in a..b, (ω : ℂ) * Complex.I * oscPhase ω t * g t) =
      ((ω : ℂ) * Complex.I) * ∫ t in a..b, oscPhase ω t * g t := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [heq] at hparts
  linear_combination hparts

/-- An integration-by-parts step retaining cancellation in the remainder. -/
theorem norm_osc_integral_step {a b ω : ℝ} {g g' : ℝ → ℂ}
    (hg : ContinuousOn g (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt g (g' t) t)
    (hgd : IntervalIntegrable g' volume a b) :
    |ω| * ‖∫ t in a..b, oscPhase ω t * g t‖ ≤
      ‖g b‖ + ‖g a‖ + ‖∫ t in a..b, oscPhase ω t * g' t‖ := by
  have hparts := osc_integral_parts (ω := ω) hg hd hgd
  have hn : ‖(ω : ℂ) * Complex.I‖ = |ω| := by simp
  rw [← hn, ← norm_mul, hparts]
  exact (norm_sub_le _ _).trans (add_le_add
    (by simpa only [norm_mul, norm_oscPhase, one_mul] using
      norm_sub_le (oscPhase ω b * g b) (oscPhase ω a * g a)) le_rfl)

/-- The single integration-by-parts bound that can be iterated on a truncated interval. -/
theorem norm_osc_integral_le {a b ω : ℝ} {g g' : ℝ → ℂ} (hab : a ≤ b)
    (hg : ContinuousOn g (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt g (g' t) t)
    (hgd : IntervalIntegrable g' volume a b) :
    |ω| * ‖∫ t in a..b, oscPhase ω t * g t‖ ≤
      ‖g b‖ + ‖g a‖ + ∫ t in a..b, ‖g' t‖ := by
  have hparts := osc_integral_parts (ω := ω) hg hd hgd
  have hn : ‖(ω : ℂ) * Complex.I‖ = |ω| := by simp
  rw [← hn, ← norm_mul, hparts]
  calc
    _ ≤ ‖oscPhase ω b * g b - oscPhase ω a * g a‖ +
        ‖∫ t in a..b, oscPhase ω t * g' t‖ := norm_sub_le _ _
    _ ≤ (‖oscPhase ω b * g b‖ + ‖oscPhase ω a * g a‖) +
        ∫ t in a..b, ‖oscPhase ω t * g' t‖ :=
      add_le_add (norm_sub_le _ _) (intervalIntegral.norm_integral_le_integral_norm hab)
    _ = _ := by simp only [norm_mul, norm_oscPhase, one_mul]

/-- Four integrations by parts, requiring differentiability only on the truncated interval. -/
theorem norm_osc_integral_four {a b ω : ℝ} (hab : a ≤ b) (g : ℕ → ℝ → ℂ)
    (hc : ∀ k < 4, ContinuousOn (g k) (uIcc a b))
    (hd : ∀ k < 4, ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt (g k) (g (k + 1) t) t)
    (hi : ∀ k < 4, IntervalIntegrable (g (k + 1)) volume a b) :
    |ω| ^ 4 * ‖∫ t in a..b, oscPhase ω t * g 0 t‖ ≤
      |ω| ^ 3 * (‖g 0 b‖ + ‖g 0 a‖) +
      |ω| ^ 2 * (‖g 1 b‖ + ‖g 1 a‖) +
      |ω| * (‖g 2 b‖ + ‖g 2 a‖) +
      (‖g 3 b‖ + ‖g 3 a‖) + ∫ t in a..b, ‖g 4 t‖ := by
  have h0 := norm_osc_integral_step (ω := ω) (hc 0 (by norm_num))
    (hd 0 (by norm_num)) (hi 0 (by norm_num))
  have h1 := norm_osc_integral_step (ω := ω) (hc 1 (by norm_num))
    (hd 1 (by norm_num)) (hi 1 (by norm_num))
  have h2 := norm_osc_integral_step (ω := ω) (hc 2 (by norm_num))
    (hd 2 (by norm_num)) (hi 2 (by norm_num))
  have h3 := norm_osc_integral_le (ω := ω) hab (hc 3 (by norm_num))
    (hd 3 (by norm_num)) (hi 3 (by norm_num))
  have H0 := mul_le_mul_of_nonneg_left h0 (pow_nonneg (abs_nonneg ω) 3)
  have H1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg ω) 2)
  have H2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ω)
  nlinarith only [H0, H1, H2, h3]

end Submission.Lib.BR3Oscillatory
