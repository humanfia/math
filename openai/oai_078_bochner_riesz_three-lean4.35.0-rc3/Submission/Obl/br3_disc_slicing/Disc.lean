import Mathlib

open MeasureTheory Set Metric

namespace Submission.Obl.br3_disc_slicing

/-- The radial moment which occurs when integrating a power over a two-dimensional disc. -/
theorem radial_moment {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ r in (0 : ℝ)..Real.sqrt a, r * (a - r ^ 2) ^ δ) =
      a ^ (δ + 1) / (2 * (δ + 1)) := by
  have hδ1 : 1 ≤ δ + 1 := by linarith
  have hn : 2 * (δ + 1) ≠ 0 := by positivity
  have hd (r : ℝ) :
      HasDerivAt (fun r : ℝ => -(a - r ^ 2) ^ (δ + 1) / (2 * (δ + 1)))
        (r * (a - r ^ 2) ^ δ) r := by
    have h := (((hasDerivAt_const r a).sub ((hasDerivAt_id r).pow 2)).rpow_const
      (Or.inr hδ1)).neg.div_const (2 * (δ + 1))
    convert h using 1 <;> dsimp
    rw [show δ + 1 - 1 = δ by ring]
    field_simp
    ring
  have hc : Continuous (fun r : ℝ => r * (a - r ^ 2) ^ δ) :=
    continuous_id.mul ((continuous_const.sub (continuous_id.pow 2)).rpow_const
      (fun _ => Or.inr hδ.le))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.intervalIntegrable _ _)]
  rw [Real.sq_sqrt ha]
  simp [Real.zero_rpow (by linarith : δ + 1 ≠ 0), neg_div]

/-- The radial moment with its natural positive-part support. -/
theorem radial_moment_pospart {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (∫ r in Ioi (0 : ℝ), r * max (a - r ^ 2) 0 ^ δ) =
      max a 0 ^ (δ + 1) / (2 * (δ + 1)) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have he : (∫ r in Ioi (0 : ℝ), r * max (a - r ^ 2) 0 ^ δ) =
        ∫ r in Ioc (0 : ℝ) (Real.sqrt a), r * max (a - r ^ 2) 0 ^ δ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun r hr => hr.1)
      intro r hr
      have hr' : Real.sqrt a < r := lt_of_not_ge (fun hle => hr.2 ⟨hr.1, hle⟩)
      rw [max_eq_right (by nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a] :
        a - r ^ 2 ≤ 0), Real.zero_rpow hδ.ne', mul_zero]
    rw [he, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg a)]
    convert radial_moment hδ ha using 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (Real.sqrt_nonneg a)] at hr
    dsimp only
    have hs := mul_nonneg (sub_nonneg.mpr hr.2) (add_nonneg (Real.sqrt_nonneg a) hr.1)
    rw [max_eq_left (by nlinarith [Real.sq_sqrt ha] : 0 ≤ a - r ^ 2)]
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    rw [max_eq_right ha', Real.zero_rpow (by linarith : δ + 1 ≠ 0), zero_div]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r _
    rw [max_eq_right (by nlinarith [sq_nonneg r] : a - r ^ 2 ≤ 0),
      Real.zero_rpow hδ.ne', mul_zero]

/-- Integrating a radial positive-part power over the transverse plane. -/
theorem integral_disc_rpow {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 2), max (a - ‖y‖ ^ 2) 0 ^ δ) =
      Real.pi / (δ + 1) * max a 0 ^ (δ + 1) := by
  rw [integral_fun_norm_addHaar volume (fun r => max (a - r ^ 2) 0 ^ δ)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul]
  rw [radial_moment_pospart hδ a]
  have hv : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [Measure.real, Real.pi_nonneg]
  rw [hv]
  field_simp
  ring

end Submission.Obl.br3_disc_slicing
