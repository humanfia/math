import Submission.SieveMoebiusSecondProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Submission.SieveMoebiusPrimitiveLaplace

open Complex Filter MeasureTheory Set
open scoped Topology
open Submission.SieveMoebiusPrimitives
open Submission.SieveMoebiusProfileContinuation
open Submission.SieveMoebiusSecondProfile
open Submission.SieveMoebiusTimeProfile

private lemma integrableOn_expKernel_Ioc (z : ℂ) (time : ℝ) :
    IntegrableOn (fun t : ℝ => exp (-z * t)) (Ioc (0 : ℝ) time) := by
  have hOne : IntegrableOn (fun _t : ℝ => (1 : ℂ)) (Ioc (0 : ℝ) time) :=
    integrableOn_const measure_Ioc_lt_top.ne
  simpa only [one_mul] using hOne.mul_continuousOn_of_subset
    (by fun_prop : ContinuousOn (fun t : ℝ => exp (-z * t)) (Icc 0 time))
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self

private lemma finite_primitive_laplace_identity
    (modulus : ℕ) {z : ℂ} {time : ℝ} (hTime : 0 ≤ time) (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..time,
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) t * exp (-z * t)) =
      ((∫ u in (0 : ℝ)..time,
          coprimeMoebiusTimeProfile modulus u * exp (-z * u)) -
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time)) / z := by
  let profile := coprimeMoebiusTimeProfile modulus
  let interval := Ioc (0 : ℝ) time
  let triangle := fun t u : ℝ => if u ≤ t then exp (-z * t) * profile u else 0
  have hProfile : IntegrableOn profile interval := by
    simpa [interval] using integrableOn_coprimeMoebiusTimeProfile_Ioc modulus 0 time
  have hExp : IntegrableOn (fun t : ℝ => exp (-z * t)) interval := by
    simpa [interval] using integrableOn_expKernel_Ioc z time
  have hTriangle : Integrable (Function.uncurry triangle)
      ((volume.restrict interval).prod (volume.restrict interval)) := by
    have hProduct := hExp.mul_prod hProfile
    have hIndicator := hProduct.indicator
      (measurableSet_le measurable_snd measurable_fst)
    apply hIndicator.congr
    filter_upwards with point
    simp [triangle, Function.uncurry, indicator]
  have hSwap := integral_integral_swap hTriangle
  change (∫ t in interval, ∫ u in interval, triangle t u) =
    ∫ u in interval, ∫ t in interval, triangle t u at hSwap
  have hLeft : (∫ t in interval, ∫ u in interval, triangle t u) =
      ∫ t in interval, newmanPrimitive profile t * exp (-z * t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change (∫ u in interval,
      (Iic t).indicator (fun u => exp (-z * t) * profile u) u) =
        (∫ u in Ioc 0 t, profile u) * exp (-z * t)
    rw [setIntegral_indicator measurableSet_Iic]
    rw [show interval ∩ Iic t = Ioc 0 t by
      ext u
      simp only [interval, mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨hu0, huTime⟩, hut⟩
        exact ⟨hu0, hut⟩
      · rintro ⟨hu0, hut⟩
        exact ⟨⟨hu0, hut.trans ht.2⟩, hut⟩]
    rw [integral_const_mul]
    ring
  have hRightInner (u : ℝ) (hu : u ∈ interval) :
      (∫ t in interval, triangle t u) =
        profile u * ((exp (-z * time) - exp (-z * u)) / (-z)) := by
    change (∫ t in interval,
      (Ici u).indicator (fun t => exp (-z * t) * profile u) t) = _
    rw [setIntegral_indicator measurableSet_Ici]
    rw [show interval ∩ Ici u = Icc u time by
      ext t
      simp only [interval, mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨⟨ht0, htTime⟩, hut⟩
        exact ⟨hut, htTime⟩
      · rintro ⟨hut, htTime⟩
        exact ⟨⟨hu.1.trans_le hut, htTime⟩, hut⟩]
    rw [integral_mul_const]
    rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hu.2]
    rw [integral_exp_mul_complex (neg_ne_zero.mpr hz)]
    ring
  have hRight : (∫ u in interval, ∫ t in interval, triangle t u) =
      ((∫ u in interval, profile u * exp (-z * u)) -
        newmanPrimitive profile time * exp (-z * time)) / z := by
    calc
      (∫ u in interval, ∫ t in interval, triangle t u) =
          ∫ u in interval,
            profile u * ((exp (-z * time) - exp (-z * u)) / (-z)) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        exact hRightInner
      _ = ∫ u in interval,
          (profile u * exp (-z * u) - profile u * exp (-z * time)) / z := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        field_simp
        ring
      _ = ((∫ u in interval, profile u * exp (-z * u)) -
          (∫ u in interval, profile u * exp (-z * time))) / z := by
        rw [← integral_sub, integral_div]
        · exact (MeasureTheory.IntegrableOn.mul_continuousOn_of_subset hProfile
            (by fun_prop : ContinuousOn (fun u : ℝ => exp (-z * u)) (Icc 0 time))
            measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self)
        · exact hProfile.mul_const _
      _ = ((∫ u in interval, profile u * exp (-z * u)) -
          newmanPrimitive profile time * exp (-z * time)) / z := by
        rw [newmanPrimitive, integral_mul_const]
  rw [intervalIntegral.integral_of_le hTime,
    intervalIntegral.integral_of_le hTime]
  exact hRight ▸ hLeft ▸ hSwap


theorem integrableOn_newmanPrimitive_mul_exp_Ioi
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun time : ℝ =>
      newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time))
      (Ioi (0 : ℝ)) := by
  obtain ⟨bound, hBound, hPrimitive⟩ :=
    exists_uniform_bound_newmanPrimitive modulus
  let decay := fun time : ℝ => bound * Real.exp (-z.re * time)
  have hDecay : Integrable decay (volume.restrict (Ioi (0 : ℝ))) := by
    exact (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul bound
  have hIntegrandMeasurable : AEStronglyMeasurable (fun time : ℝ =>
      newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_newmanPrimitive_coprimeMoebiusTimeProfile modulus).aestronglyMeasurable.restrict.mul
      (by fun_prop)
  apply hDecay.mono' hIntegrandMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with time hTime
  rw [norm_mul, norm_exp]
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (hPrimitive time hTime.le) (Real.exp_pos _).le

private theorem tendsto_primitive_mul_exp_zero
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun time : ℝ =>
      newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time))
      atTop (𝓝 0) := by
  obtain ⟨bound, hBound, hPrimitive⟩ :=
    exists_uniform_bound_newmanPrimitive modulus
  have hLinear : Tendsto (fun time : ℝ => -z.re * time) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz)
  have hDecay : Tendsto (fun time : ℝ => bound * Real.exp (-z.re * time))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hLinear).const_mul bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ hDecay
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with time hTime
  rw [norm_mul, norm_exp]
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (hPrimitive time hTime) (Real.exp_pos _).le

theorem primitiveLaplace_eq_continuation_div
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    (∫ time in Ioi (0 : ℝ),
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time)) =
      timeProfileLaplaceContinuation modulus z / z := by
  have hzZero : z ≠ 0 := by
    intro hz0
    subst z
    norm_num at hz
  have hPrimitiveLimit := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_newmanPrimitive_mul_exp_Ioi modulus hz) tendsto_id
  have hProfileMeasurable : AEStronglyMeasurable
      (coprimeMoebiusTimeProfile modulus) :=
    (measurable_coprimeMoebiusTimeProfile modulus).aestronglyMeasurable
  have hProfileIntegrable : IntegrableOn (fun u : ℝ =>
      coprimeMoebiusTimeProfile modulus u * exp (-z * u)) (Ioi (0 : ℝ)) :=
    Submission.SieveMoebiusTauberianLimit.integrableOn_profile_mul_exp_Ioi
      hProfileMeasurable
      (fun u hu => norm_coprimeMoebiusTimeProfile_le_one modulus u) hz
  have hProfileLimit := intervalIntegral_tendsto_integral_Ioi 0
    hProfileIntegrable tendsto_id
  have hBoundaryLimit := tendsto_primitive_mul_exp_zero modulus hz
  have hRightLimit : Tendsto (fun time : ℝ =>
      ((∫ u in (0 : ℝ)..time,
          coprimeMoebiusTimeProfile modulus u * exp (-z * u)) -
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time)) / z)
      atTop (𝓝 (timeProfileLaplaceContinuation modulus z / z)) := by
    rw [timeProfileLaplaceContinuation_eq_integral modulus hz]
    simpa only [id_eq, sub_zero] using
      (hProfileLimit.sub hBoundaryLimit).div_const z
  have hEventuallyEq : ∀ᶠ time : ℝ in atTop,
      (∫ t in (0 : ℝ)..time,
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) t * exp (-z * t)) =
      ((∫ u in (0 : ℝ)..time,
          coprimeMoebiusTimeProfile modulus u * exp (-z * u)) -
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time)) / z := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with time hTime
    exact finite_primitive_laplace_identity modulus hTime hzZero
  exact tendsto_nhds_unique hPrimitiveLimit (hRightLimit.congr' (hEventuallyEq.mono fun _ hEq => hEq.symm))


noncomputable def primitiveLaplaceContinuation
    (modulus : ℕ) [NeZero modulus] (z : ℂ) : ℂ :=
  dslope (timeProfileLaplaceContinuation modulus) 0 z

theorem differentiableOn_primitiveLaplaceContinuation
    (modulus : ℕ) [NeZero modulus] :
    DifferentiableOn ℂ (primitiveLaplaceContinuation modulus)
      (timeProfileLaplaceDomain modulus) := by
  have hZeroDomain : (0 : ℂ) ∈ timeProfileLaplaceDomain modulus :=
    closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus (by simp)
  have hDomainNhd : timeProfileLaplaceDomain modulus ∈ 𝓝 (0 : ℂ) :=
    (isOpen_timeProfileLaplaceDomain modulus).mem_nhds hZeroDomain
  change DifferentiableOn ℂ
    (dslope (timeProfileLaplaceContinuation modulus) 0)
      (timeProfileLaplaceDomain modulus)
  exact (Complex.differentiableOn_dslope hDomainNhd).2
    (differentiableOn_timeProfileLaplaceContinuation modulus)

theorem primitiveLaplaceContinuation_eq_integral
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    primitiveLaplaceContinuation modulus z =
      ∫ time in Ioi (0 : ℝ),
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time) := by
  have hzZero : z ≠ 0 := by
    intro hz0
    subst z
    norm_num at hz
  rw [primitiveLaplaceContinuation, dslope_of_ne _ hzZero, slope_def_field,
    timeProfileLaplaceContinuation_zero]
  simp only [sub_zero]
  exact (primitiveLaplace_eq_continuation_div modulus hz).symm

@[simp] theorem primitiveLaplaceContinuation_zero
    (modulus : ℕ) [NeZero modulus] :
    primitiveLaplaceContinuation modulus 0 =
      (modulus : ℂ) / Nat.totient modulus := by
  rw [primitiveLaplaceContinuation, dslope_same,
    deriv_timeProfileLaplaceContinuation_zero]

end Submission.SieveMoebiusPrimitiveLaplace
