import Submission.SieveMoebiusTauberianEntire
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace Submission.SieveMoebiusTauberianBoundary

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology
open Submission.SieveMoebiusProfileContinuation

noncomputable def newmanImaginaryAmplitude
    (continuation : ℂ → ℂ) (radius : ℝ) (ordinate : ℝ) : ℂ :=
  I * dslope continuation 0 ((ordinate : ℂ) * I) *
    (1 + ((ordinate : ℂ) * I) ^ 2 / (radius : ℂ) ^ 2)

noncomputable def newmanImaginaryDiameterIntegral
    (continuation : ℂ → ℂ) (time radius : ℝ) : ℂ :=
  ∫ ordinate in radius..-radius,
    I * (continuation ((ordinate : ℂ) * I) *
      Submission.SieveMoebiusTauberianKernel.newmanContourWeight
        time radius ((ordinate : ℂ) * I))

lemma imaginaryPathIntegrand_eq
    {continuation : ℂ → ℂ} {time radius ordinate : ℝ}
    (hZero : continuation 0 = 0) (hOrdinate : ordinate ≠ 0) :
    I * (continuation ((ordinate : ℂ) * I) *
      Submission.SieveMoebiusTauberianKernel.newmanContourWeight
        time radius ((ordinate : ℂ) * I)) =
      exp (((ordinate * time : ℝ) : ℂ) * I) *
        newmanImaginaryAmplitude continuation radius ordinate := by
  open Submission.SieveMoebiusTauberianKernel in
    have hz : (ordinate : ℂ) * I ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hOrdinate) I_ne_zero
    rw [newmanContourWeight, newmanImaginaryAmplitude, dslope_of_ne _ hz,
      slope_def_field, hZero]
    push_cast
    field_simp [hz]
    simp [pow_succ, I_mul_I]
    field_simp [hOrdinate, I_ne_zero]

theorem continuousOn_newmanImaginaryAmplitude
    {continuation : ℂ → ℂ} {radius : ℝ}
    (hContinuation :
      ContinuousOn (dslope continuation 0)
        ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius)) :
    ContinuousOn (newmanImaginaryAmplitude continuation radius)
      (Icc (-radius) radius) := by
  unfold newmanImaginaryAmplitude
  apply ContinuousOn.mul
  · apply ContinuousOn.mul continuousOn_const
    exact hContinuation.comp (by fun_prop) (by intro ordinate hOrdinate; exact ⟨ordinate, hOrdinate, rfl⟩)
  · apply Continuous.continuousOn
    fun_prop

theorem integrable_compactlySupported_newmanImaginaryAmplitude
    {continuation : ℂ → ℂ} {radius : ℝ}
    (hContinuation :
      ContinuousOn (dslope continuation 0)
        ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius)) :
    Integrable ((Icc (-radius) radius).indicator
      (newmanImaginaryAmplitude continuation radius)) := by
  exact (continuousOn_newmanImaginaryAmplitude hContinuation).integrableOn_Icc
    |>.integrable_indicator measurableSet_Icc

theorem tendsto_newmanImaginaryIntegral
    {continuation : ℂ → ℂ} {radius : ℝ}
    (hContinuation :
      ContinuousOn (dslope continuation 0)
        ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius)) :
    Tendsto (fun time : ℝ =>
      ∫ ordinate : ℝ,
        exp (((ordinate * time : ℝ) : ℂ) * I) *
          (Icc (-radius) radius).indicator
            (newmanImaginaryAmplitude continuation radius) ordinate)
      atTop (𝓝 0) := by
  let amplitude : ℝ → ℂ :=
    (Icc (-radius) radius).indicator
      (newmanImaginaryAmplitude continuation radius)
  have hAmplitudeIntegrable : Integrable amplitude := by
    dsimp [amplitude]
    exact integrable_compactlySupported_newmanImaginaryAmplitude hContinuation
  have hFrequency : Tendsto (fun time : ℝ => -time / (2 * Real.pi))
      atTop (cocompact ℝ) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop 0
    have hScaled : Tendsto (fun time : ℝ => time / (2 * Real.pi)) atTop atTop :=
      Filter.tendsto_id.atTop_div_const (by positivity)
    apply hScaled.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with time hTime
    rw [Real.dist_eq, sub_zero, abs_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hTime) (by positivity))]
    ring
  have hRiemannLebesgue :=
    (Real.tendsto_integral_exp_smul_cocompact amplitude).comp hFrequency
  have _ := hAmplitudeIntegrable
  apply hRiemannLebesgue.congr'
  filter_upwards with time
  simp only [Function.comp_apply]
  apply integral_congr_ae
  filter_upwards with ordinate
  dsimp [amplitude]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

theorem tendsto_setIntegral_newmanImaginaryAmplitude
    {continuation : ℂ → ℂ} {radius : ℝ}
    (hContinuation :
      ContinuousOn (dslope continuation 0)
        ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius)) :
    Tendsto (fun time : ℝ =>
      ∫ ordinate in Icc (-radius) radius,
        exp (((ordinate * time : ℝ) : ℂ) * I) *
          newmanImaginaryAmplitude continuation radius ordinate)
      atTop (𝓝 0) := by
  apply (tendsto_newmanImaginaryIntegral hContinuation).congr'
  filter_upwards with time
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with ordinate
  by_cases hOrdinate : ordinate ∈ Icc (-radius) radius
  · simp [Set.indicator_of_mem hOrdinate]
  · simp [Set.indicator_of_notMem hOrdinate]

theorem newmanImaginaryDiameterIntegral_eq
    {continuation : ℂ → ℂ} {time radius : ℝ}
    (hZero : continuation 0 = 0) (hRadius : 0 ≤ radius) :
    newmanImaginaryDiameterIntegral continuation time radius =
      -(∫ ordinate in Icc (-radius) radius,
        exp (((ordinate * time : ℝ) : ℂ) * I) *
          newmanImaginaryAmplitude continuation radius ordinate) := by
  rw [newmanImaginaryDiameterIntegral, intervalIntegral.integral_symm]
  congr 1
  rw [intervalIntegral.integral_of_le (neg_le_self hRadius),
    integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  have hNonzero : ∀ᵐ ordinate : ℝ ∂volume, ordinate ≠ 0 := by
    rw [ae_iff]
    have hSet : {ordinate : ℝ | ¬ordinate ≠ 0} = ({0} : Set ℝ) := by
      ext ordinate
      simp
    rw [hSet]
    exact measure_singleton 0
  filter_upwards [ae_restrict_le hNonzero] with ordinate hOrdinate
  exact imaginaryPathIntegrand_eq hZero hOrdinate

theorem tendsto_newmanImaginaryDiameterIntegral
    {continuation : ℂ → ℂ} {radius : ℝ}
    (hZero : continuation 0 = 0) (hRadius : 0 ≤ radius)
    (hContinuation :
      ContinuousOn (dslope continuation 0)
        ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius)) :
    Tendsto (fun time : ℝ =>
      newmanImaginaryDiameterIntegral continuation time radius)
      atTop (𝓝 0) := by
  have hLimit : Tendsto (fun time : ℝ =>
      -(∫ ordinate in Icc (-radius) radius,
        exp (((ordinate * time : ℝ) : ℂ) * I) *
          newmanImaginaryAmplitude continuation radius ordinate))
      atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_newmanImaginaryAmplitude hContinuation).neg
  apply hLimit.congr'
  filter_upwards with time
  exact (newmanImaginaryDiameterIntegral_eq hZero hRadius).symm

theorem continuousOn_dslope_timeProfileLaplaceContinuation
    (modulus : ℕ) [NeZero modulus] (radius : ℝ) :
    ContinuousOn (dslope (timeProfileLaplaceContinuation modulus) 0)
      ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius) := by
  have hZeroDomain : (0 : ℂ) ∈ timeProfileLaplaceDomain modulus :=
    closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus (by simp)
  have hDomainNhd : timeProfileLaplaceDomain modulus ∈ 𝓝 (0 : ℂ) :=
    (isOpen_timeProfileLaplaceDomain modulus).mem_nhds hZeroDomain
  have hDslopeDifferentiable :
      DifferentiableOn ℂ (dslope (timeProfileLaplaceContinuation modulus) 0)
        (timeProfileLaplaceDomain modulus) :=
    (Complex.differentiableOn_dslope hDomainNhd).2
      (differentiableOn_timeProfileLaplaceContinuation modulus)
  apply hDslopeDifferentiable.continuousOn.mono
  rintro z ⟨ordinate, hOrdinate, rfl⟩
  apply closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus
  simp

theorem tendsto_timeProfileLaplaceImaginaryIntegral
    (modulus : ℕ) [NeZero modulus] (radius : ℝ) :
    Tendsto (fun time : ℝ =>
      ∫ ordinate in Icc (-radius) radius,
        exp (((ordinate * time : ℝ) : ℂ) * I) *
          newmanImaginaryAmplitude
            (timeProfileLaplaceContinuation modulus) radius ordinate)
      atTop (𝓝 0) :=
  tendsto_setIntegral_newmanImaginaryAmplitude
    (continuousOn_dslope_timeProfileLaplaceContinuation modulus radius)

theorem tendsto_timeProfileLaplaceImaginaryDiameterIntegral
    (modulus : ℕ) [NeZero modulus] {radius : ℝ} (hRadius : 0 ≤ radius) :
    Tendsto (fun time : ℝ =>
      newmanImaginaryDiameterIntegral
        (timeProfileLaplaceContinuation modulus) time radius)
      atTop (𝓝 0) :=
  tendsto_newmanImaginaryDiameterIntegral
    (timeProfileLaplaceContinuation_zero modulus) hRadius
    (continuousOn_dslope_timeProfileLaplaceContinuation modulus radius)

end Submission.SieveMoebiusTauberianBoundary
