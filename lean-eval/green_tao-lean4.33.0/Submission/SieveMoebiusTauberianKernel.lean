import Submission.SieveMoebiusPrimitives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Submission.SieveMoebiusTauberianKernel

open Complex MeasureTheory Set
open Submission.SieveMoebiusPrimitives

noncomputable def newmanTruncatedLaplace
    (profile : ℝ → ℂ) (time : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioc (0 : ℝ) time, profile u * exp (-z * u)

lemma newmanTruncatedLaplace_zero (profile : ℝ → ℂ) (time : ℝ) :
    newmanTruncatedLaplace profile time 0 = newmanPrimitive profile time := by
  simp [newmanTruncatedLaplace, newmanPrimitive]

theorem norm_laplaceTail_le
    {profile : ℝ → ℂ} {bound time : ℝ} {z : ℂ}
    (hMeasurable : AEStronglyMeasurable profile (volume.restrict (Ioi time)))
    (hProfile : ∀ u : ℝ, time < u → ‖profile u‖ ≤ bound)
    (hz : 0 < z.re) :
    ‖∫ u in Ioi time, profile u * exp (-z * u)‖ ≤
      bound * Real.exp (-z.re * time) / z.re := by
  let decay := fun u : ℝ => bound * Real.exp (-z.re * u)
  have hDecay : Integrable decay (volume.restrict (Ioi time)) := by
    exact (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) time).const_mul bound
  have hIntegrandMeasurable :
      AEStronglyMeasurable (fun u : ℝ => profile u * exp (-z * u))
        (volume.restrict (Ioi time)) :=
    hMeasurable.mul (by fun_prop)
  have hPointwise : ∀ᵐ u ∂volume.restrict (Ioi time),
      ‖profile u * exp (-z * u)‖ ≤ decay u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, norm_exp]
    simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hProfile u hu) (Real.exp_pos _).le
  have hIntegrand :
      Integrable (fun u : ℝ => profile u * exp (-z * u))
        (volume.restrict (Ioi time)) :=
    hDecay.mono' hIntegrandMeasurable hPointwise
  calc
    ‖∫ u in Ioi time, profile u * exp (-z * u)‖ ≤
        ∫ u in Ioi time, ‖profile u * exp (-z * u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi time, decay u :=
      integral_mono_ae hIntegrand.norm hDecay hPointwise
    _ = bound * Real.exp (-z.re * time) / z.re := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -z.re) (by linarith)]
      field_simp

theorem norm_newmanTruncatedLaplace_le
    {profile : ℝ → ℂ} {bound time : ℝ} {z : ℂ}
    (hMeasurable : AEStronglyMeasurable profile (volume.restrict (Ioc 0 time)))
    (hProfile : ∀ u : ℝ, 0 ≤ u → ‖profile u‖ ≤ bound)
    (hz : z.re < 0) :
    ‖newmanTruncatedLaplace profile time z‖ ≤
      bound * Real.exp (-z.re * time) / |z.re| := by
  let growth := fun u : ℝ => bound * Real.exp (-z.re * u)
  have hBound : 0 ≤ bound :=
    (norm_nonneg (profile 0)).trans (hProfile 0 le_rfl)
  have hGrowth : Integrable growth (volume.restrict (Iic time)) := by
    exact (integrableOn_exp_mul_Iic (a := -z.re) (by linarith) time).const_mul bound
  have hGrowthIoc : Integrable growth (volume.restrict (Ioc 0 time)) :=
    hGrowth.mono_measure (Measure.restrict_mono (by intro u hu; exact hu.2) le_rfl)
  have hIntegrandMeasurable :
      AEStronglyMeasurable (fun u : ℝ => profile u * exp (-z * u))
        (volume.restrict (Ioc 0 time)) :=
    hMeasurable.mul (by fun_prop)
  have hPointwise : ∀ᵐ u ∂volume.restrict (Ioc 0 time),
      ‖profile u * exp (-z * u)‖ ≤ growth u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, norm_exp]
    simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hProfile u hu.1.le) (Real.exp_pos _).le
  have hIntegrand :
      Integrable (fun u : ℝ => profile u * exp (-z * u))
        (volume.restrict (Ioc 0 time)) :=
    hGrowthIoc.mono' hIntegrandMeasurable hPointwise
  calc
    ‖newmanTruncatedLaplace profile time z‖ ≤
        ∫ u in Ioc (0 : ℝ) time, ‖profile u * exp (-z * u)‖ := by
      rw [newmanTruncatedLaplace]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioc (0 : ℝ) time, growth u :=
      integral_mono_ae hIntegrand.norm hGrowthIoc hPointwise
    _ ≤ ∫ u in Iic time, growth u := by
      apply integral_mono_measure
      · exact Measure.restrict_mono (by intro u hu; exact hu.2) le_rfl
      · filter_upwards with u
        exact mul_nonneg hBound (Real.exp_pos _).le
      · exact hGrowth
    _ = bound * Real.exp (-z.re * time) / |z.re| := by
      rw [integral_const_mul, integral_exp_mul_Iic (a := -z.re) (by linarith)]
      rw [abs_of_neg hz]
      field_simp

lemma circleRegularizer_div_eq
    {radius : ℝ} {z : ℂ} (hRadius : 0 < radius) (hz : ‖z‖ = radius) :
    (1 + z ^ 2 / (radius : ℂ) ^ 2) / z =
      (((2 * z.re / radius ^ 2 : ℝ) : ℂ)) := by
  have hRadiusNe : radius ≠ 0 := ne_of_gt hRadius
  have hzNe : z ≠ 0 := by
    intro h
    subst z
    simp at hz
    linarith
  have hNormSq : Complex.normSq z = radius ^ 2 := by
    rw [← Complex.sq_norm, hz]
  calc
    (1 + z ^ 2 / (radius : ℂ) ^ 2) / z =
        ((z * (starRingEnd ℂ) z) / (radius : ℂ) ^ 2 +
          z ^ 2 / (radius : ℂ) ^ 2) / z := by
      rw [Complex.mul_conj, hNormSq]
      push_cast
      field_simp [hRadiusNe]
    _ = ((starRingEnd ℂ) z + z) / (radius : ℂ) ^ 2 := by
      field_simp [hzNe, hRadiusNe]
    _ = (((2 * z.re / radius ^ 2 : ℝ) : ℂ)) := by
      rw [add_comm, Complex.add_conj]
      push_cast
      field_simp [hRadiusNe]

noncomputable def newmanContourWeight
    (time radius : ℝ) (z : ℂ) : ℂ :=
  exp (z * time) * ((1 + z ^ 2 / (radius : ℂ) ^ 2) / z)

lemma norm_newmanContourWeight
    (time : ℝ) {radius : ℝ} {z : ℂ}
    (hRadius : 0 < radius) (hz : ‖z‖ = radius) :
    ‖newmanContourWeight time radius z‖ =
      Real.exp (z.re * time) * (2 * |z.re| / radius ^ 2) := by
  rw [newmanContourWeight, circleRegularizer_div_eq hRadius hz, norm_mul,
    norm_exp, Complex.mul_re]
  simp only [ofReal_re, ofReal_im, mul_zero, sub_zero, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
    abs_pow, abs_of_pos hRadius]

theorem norm_laplaceTail_mul_newmanContourWeight_le
    {profile : ℝ → ℂ} {bound time radius : ℝ} {z : ℂ}
    (hRadius : 0 < radius)
    (hzCircle : ‖z‖ = radius)
    (hMeasurable : AEStronglyMeasurable profile (volume.restrict (Ioi time)))
    (hProfile : ∀ u : ℝ, time < u → ‖profile u‖ ≤ bound)
    (hz : 0 < z.re) :
    ‖(∫ u in Ioi time, profile u * exp (-z * u)) *
        newmanContourWeight time radius z‖ ≤ 2 * bound / radius ^ 2 := by
  rw [norm_mul, norm_newmanContourWeight time hRadius hzCircle, abs_of_pos hz]
  calc
    ‖∫ u in Ioi time, profile u * exp (-z * u)‖ *
          (Real.exp (z.re * time) * (2 * z.re / radius ^ 2)) ≤
        (bound * Real.exp (-z.re * time) / z.re) *
          (Real.exp (z.re * time) * (2 * z.re / radius ^ 2)) := by
      gcongr
      exact norm_laplaceTail_le hMeasurable hProfile hz
    _ = 2 * bound / radius ^ 2 := by
      have hzNe : z.re ≠ 0 := ne_of_gt hz
      have hRadiusNe : radius ≠ 0 := ne_of_gt hRadius
      field_simp [hzNe, hRadiusNe]
      calc
        bound * Real.exp (-(z.re * time)) * Real.exp (z.re * time) =
            bound * (Real.exp (-(z.re * time)) * Real.exp (z.re * time)) := by ring
        _ = bound := by rw [← Real.exp_add]; simp

theorem norm_newmanTruncatedLaplace_mul_contourWeight_le
    {profile : ℝ → ℂ} {bound time radius : ℝ} {z : ℂ}
    (hRadius : 0 < radius)
    (hzCircle : ‖z‖ = radius)
    (hMeasurable : AEStronglyMeasurable profile (volume.restrict (Ioc 0 time)))
    (hProfile : ∀ u : ℝ, 0 ≤ u → ‖profile u‖ ≤ bound)
    (hz : z.re < 0) :
    ‖newmanTruncatedLaplace profile time z * newmanContourWeight time radius z‖ ≤
      2 * bound / radius ^ 2 := by
  rw [norm_mul, norm_newmanContourWeight time hRadius hzCircle]
  calc
    ‖newmanTruncatedLaplace profile time z‖ *
          (Real.exp (z.re * time) * (2 * |z.re| / radius ^ 2)) ≤
        (bound * Real.exp (-z.re * time) / |z.re|) *
          (Real.exp (z.re * time) * (2 * |z.re| / radius ^ 2)) := by
      gcongr
      exact norm_newmanTruncatedLaplace_le hMeasurable hProfile hz
    _ = 2 * bound / radius ^ 2 := by
      have hzAbs : |z.re| ≠ 0 := abs_ne_zero.mpr (ne_of_lt hz)
      have hRadiusNe : radius ≠ 0 := ne_of_gt hRadius
      field_simp [hzAbs, hRadiusNe]
      calc
        bound * Real.exp (-(z.re * time)) * Real.exp (z.re * time) =
            bound * (Real.exp (-(z.re * time)) * Real.exp (z.re * time)) := by ring
        _ = bound := by rw [← Real.exp_add]; simp

end Submission.SieveMoebiusTauberianKernel
