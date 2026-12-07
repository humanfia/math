import Submission.SieveMoebiusTauberianHalfDisk

namespace Submission.SieveMoebiusTauberianLimit

open Complex Filter MeasureTheory Metric Set
open scoped Topology
open Submission.SieveMoebiusPrimitives
open Submission.SieveMoebiusProfileContinuation
open Submission.SieveMoebiusTauberianBoundary
open Submission.SieveMoebiusTauberianCircle
open Submission.SieveMoebiusTauberianEntire
open Submission.SieveMoebiusTauberianHalfDisk
open Submission.SieveMoebiusTauberianKernel
open Submission.SieveMoebiusTimeProfile

noncomputable def newmanLeftSemicircleIntegral
    (transform : ℂ → ℂ) (time radius : ℝ) : ℂ :=
  ∫ angle in Real.pi / 2..Real.pi + Real.pi / 2,
    (circleMap 0 radius angle * I) *
      (transform (circleMap 0 radius angle) *
        newmanContourWeight time radius (circleMap 0 radius angle))

private noncomputable def newmanCircleParameterIntegrand
    (transform : ℂ → ℂ) (time radius : ℝ) (angle : ℝ) : ℂ :=
  (circleMap 0 radius angle * I) *
    (transform (circleMap 0 radius angle) *
      newmanContourWeight time radius (circleMap 0 radius angle))

private theorem periodic_newmanCircleParameterIntegrand
    (transform : ℂ → ℂ) (time radius : ℝ) :
    Function.Periodic (newmanCircleParameterIntegrand transform time radius)
      (2 * Real.pi) := by
  intro angle
  unfold newmanCircleParameterIntegrand
  rw [periodic_circleMap 0 radius angle]

private theorem continuous_newmanCircleParameterIntegrand
    {transform : ℂ → ℂ} (hTransform : Continuous transform)
    (time : ℝ) {radius : ℝ} (hRadius : radius ≠ 0) :
    Continuous (newmanCircleParameterIntegrand transform time radius) := by
  rw [continuous_iff_continuousAt]
  intro angle
  unfold newmanCircleParameterIntegrand newmanContourWeight
  have hCircle : circleMap 0 radius angle ≠ 0 := circleMap_ne_center hRadius
  fun_prop

theorem circleIntegral_eq_semicircles
    {transform : ℂ → ℂ} (hTransform : Continuous transform)
    (time : ℝ) {radius : ℝ} (hRadius : 0 < radius) :
    (∮ z in C(0, radius), transform z * newmanContourWeight time radius z) =
      newmanRightSemicircleIntegral transform time radius +
        newmanLeftSemicircleIntegral transform time radius := by
  let integrand := newmanCircleParameterIntegrand transform time radius
  have hContinuous : Continuous integrand :=
    continuous_newmanCircleParameterIntegrand hTransform time hRadius.ne'
  have hPeriodic : Function.Periodic integrand (2 * Real.pi) :=
    periodic_newmanCircleParameterIntegrand transform time radius
  have hShift := hPeriodic.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  have hShiftEndpoint :
      -(Real.pi / 2) + 2 * Real.pi = Real.pi + Real.pi / 2 := by ring
  rw [hShiftEndpoint, zero_add] at hShift
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume)
    (hContinuous.intervalIntegrable (μ := volume)
      (-(Real.pi / 2)) (Real.pi / 2))
    (hContinuous.intervalIntegrable (μ := volume)
      (Real.pi / 2) (Real.pi + Real.pi / 2))
  rw [circleIntegral, newmanRightSemicircleIntegral,
    newmanLeftSemicircleIntegral]
  simp_rw [deriv_circleMap, smul_eq_mul]
  change (∫ angle in 0..2 * Real.pi, integrand angle) = _
  calc
    (∫ angle in 0..2 * Real.pi, integrand angle) =
        ∫ angle in -(Real.pi / 2)..Real.pi + Real.pi / 2, integrand angle := by
      exact hShift.symm
    _ = (∫ angle in -(Real.pi / 2)..Real.pi / 2, integrand angle) +
        ∫ angle in Real.pi / 2..Real.pi + Real.pi / 2, integrand angle :=
      hSplit.symm
    _ = _ := rfl

theorem integrableOn_profile_mul_exp_Ioi
    {profile : ℝ → ℂ} {start : ℝ} {z : ℂ}
    (hMeasurable : AEStronglyMeasurable profile)
    (hProfile : ∀ u : ℝ, start < u → ‖profile u‖ ≤ 1)
    (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => profile u * exp (-z * u)) (Ioi start) := by
  let decay : ℝ → ℝ := fun u => Real.exp (-z.re * u)
  have hDecay : Integrable decay (volume.restrict (Ioi start)) :=
    integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) start
  have hIntegrandMeasurable :
      AEStronglyMeasurable (fun u : ℝ => profile u * exp (-z * u))
        (volume.restrict (Ioi start)) :=
    hMeasurable.restrict.mul (by fun_prop)
  apply hDecay.mono' hIntegrandMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, norm_exp]
  simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  simpa [decay] using
    mul_le_mul_of_nonneg_right (hProfile u hu) (Real.exp_pos _).le

theorem timeProfileLaplaceContinuation_sub_truncated_eq_tail
    (modulus : ℕ) [NeZero modulus] {time : ℝ} (hTime : 0 ≤ time)
    {z : ℂ} (hz : 0 < z.re) :
    timeProfileLaplaceContinuation modulus z -
        newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time z =
      ∫ u in Ioi time,
        coprimeMoebiusTimeProfile modulus u * exp (-z * u) := by
  let integrand : ℝ → ℂ := fun u =>
    coprimeMoebiusTimeProfile modulus u * exp (-z * u)
  have hMeasurable : AEStronglyMeasurable
      (coprimeMoebiusTimeProfile modulus) :=
    (measurable_coprimeMoebiusTimeProfile modulus).aestronglyMeasurable
  have hWhole : IntegrableOn integrand (Ioi (0 : ℝ)) :=
    integrableOn_profile_mul_exp_Ioi hMeasurable
      (fun u hu => norm_coprimeMoebiusTimeProfile_le_one modulus u) hz
  have hTail : IntegrableOn integrand (Ioi time) :=
    hWhole.mono_set (Ioi_subset_Ioi hTime)
  have hSplit := intervalIntegral.integral_interval_add_Ioi hWhole hTail
  rw [intervalIntegral.integral_of_le hTime] at hSplit
  rw [timeProfileLaplaceContinuation_eq_integral modulus hz,
    newmanTruncatedLaplace]
  exact sub_eq_of_eq_add' hSplit.symm

noncomputable def newmanRightSemicircleError
    (first second : ℂ → ℂ) (time radius : ℝ) : ℂ :=
  ∫ angle in -(Real.pi / 2)..Real.pi / 2,
    newmanCircleParameterIntegrand first time radius angle -
      newmanCircleParameterIntegrand second time radius angle

set_option maxHeartbeats 2000000 in
private theorem intervalIntegrable_right_continuation
    (modulus : ℕ) [NeZero modulus] (time : ℝ) {radius : ℝ}
    (hRadius : 0 < radius) :
    IntervalIntegrable
      (newmanCircleParameterIntegrand
        (timeProfileLaplaceContinuation modulus) time radius)
      volume (-(Real.pi / 2)) (Real.pi / 2) := by
  apply ContinuousOn.intervalIntegrable
  unfold newmanCircleParameterIntegrand newmanContourWeight
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.mul
  · apply (differentiableOn_timeProfileLaplaceContinuation modulus).continuousOn.comp
      (by fun_prop)
    intro angle hAngle
    apply closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus
    have hAngle' : angle ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simpa [uIcc_of_le (by linarith [Real.pi_pos] :
        -(Real.pi / 2) ≤ Real.pi / 2)] using hAngle
    change 0 ≤ (circleMap 0 radius angle).re
    rw [circleMap_zero_re]
    exact mul_nonneg hRadius.le
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hAngle'.1 hAngle'.2)
  · apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro angle hAngle
    exact circleMap_ne_center hRadius.ne'

private theorem intervalIntegrable_right_truncated
    (modulus : ℕ) (time : ℝ) {radius : ℝ} (hRadius : 0 < radius) :
    IntervalIntegrable
      (newmanCircleParameterIntegrand
        (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
        time radius)
      volume (-(Real.pi / 2)) (Real.pi / 2) := by
  have hProfile := integrableOn_coprimeMoebiusTimeProfile_Ioc modulus 0 time
  have hTransform : Continuous
      (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time) :=
    (differentiable_newmanTruncatedLaplace hProfile).continuous
  exact (continuous_newmanCircleParameterIntegrand hTransform time hRadius.ne').intervalIntegrable
    _ _

theorem rightSemicircle_truncated_sub_continuation
    (modulus : ℕ) [NeZero modulus] (time : ℝ) {radius : ℝ}
    (hRadius : 0 < radius) :
    newmanRightSemicircleIntegral
        (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
        time radius -
      newmanRightSemicircleIntegral
        (timeProfileLaplaceContinuation modulus) time radius =
      newmanRightSemicircleError
        (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
        (timeProfileLaplaceContinuation modulus) time radius := by
  rw [newmanRightSemicircleIntegral, newmanRightSemicircleIntegral,
    newmanRightSemicircleError]
  exact (intervalIntegral.integral_sub
    (intervalIntegrable_right_truncated modulus time hRadius)
    (intervalIntegrable_right_continuation modulus time hRadius)).symm

private theorem ae_ne_real (point : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ point := by
  rw [ae_iff]
  have hSet : {x : ℝ | ¬x ≠ point} = ({point} : Set ℝ) := by
    ext x
    simp
  rw [hSet]
  exact measure_singleton point

theorem norm_rightSemicircleError_le
    (modulus : ℕ) [NeZero modulus] {time radius : ℝ}
    (hTime : 0 ≤ time) (hRadius : 0 < radius) :
    ‖newmanRightSemicircleError
        (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
        (timeProfileLaplaceContinuation modulus) time radius‖ ≤
      2 * Real.pi / radius := by
  rw [newmanRightSemicircleError]
  have hPointwise : ∀ᵐ angle : ℝ ∂volume,
      angle ∈ uIoc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖newmanCircleParameterIntegrand
              (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
              time radius angle -
            newmanCircleParameterIntegrand
              (timeProfileLaplaceContinuation modulus) time radius angle‖ ≤
          2 / radius := by
    filter_upwards [ae_ne_real (Real.pi / 2)] with angle hUpper hAngle
    have hAngleIoc : angle ∈ Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
      simpa [uIoc_of_le (by linarith [Real.pi_pos] :
        -(Real.pi / 2) ≤ Real.pi / 2)] using hAngle
    have hAngleIoo : angle ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨hAngleIoc.1, lt_of_le_of_ne hAngleIoc.2 hUpper⟩
    let z := circleMap 0 radius angle
    have hzCircle : ‖z‖ = radius := by
      simp [z, norm_circleMap_zero, abs_of_pos hRadius]
    have hzReal : 0 < z.re := by
      change 0 < (circleMap 0 radius angle).re
      rw [circleMap_zero_re]
      exact mul_pos hRadius (Real.cos_pos_of_mem_Ioo hAngleIoo)
    let tail : ℂ := ∫ u in Ioi time,
      coprimeMoebiusTimeProfile modulus u * exp (-z * u)
    have hDifference :
        newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time z -
            timeProfileLaplaceContinuation modulus z = -tail := by
      rw [← neg_sub, timeProfileLaplaceContinuation_sub_truncated_eq_tail
        modulus hTime hzReal]
    have hTailBound : ‖tail * newmanContourWeight time radius z‖ ≤
        2 / radius ^ 2 := by
      have hBound := norm_laplaceTail_mul_newmanContourWeight_le
        (profile := coprimeMoebiusTimeProfile modulus) (bound := 1)
        (time := time) hRadius hzCircle
        (measurable_coprimeMoebiusTimeProfile modulus).aestronglyMeasurable.restrict
        (fun u hu => norm_coprimeMoebiusTimeProfile_le_one modulus u) hzReal
      simpa [tail] using hBound
    have hPathNorm : ‖circleMap 0 radius angle * I‖ = radius := by
      rw [norm_mul, norm_circleMap_zero, abs_of_pos hRadius, norm_I, mul_one]
    unfold newmanCircleParameterIntegrand
    change ‖(z * I) *
        (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time z *
          newmanContourWeight time radius z) -
      (z * I) *
        (timeProfileLaplaceContinuation modulus z *
          newmanContourWeight time radius z)‖ ≤ 2 / radius
    rw [show (z * I) *
          (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time z *
            newmanContourWeight time radius z) -
        (z * I) *
          (timeProfileLaplaceContinuation modulus z *
            newmanContourWeight time radius z) =
        (z * I) * ((newmanTruncatedLaplace
            (coprimeMoebiusTimeProfile modulus) time z -
          timeProfileLaplaceContinuation modulus z) *
            newmanContourWeight time radius z) by ring]
    rw [hDifference, neg_mul, norm_mul, norm_neg, hPathNorm]
    calc
      radius * ‖tail * newmanContourWeight time radius z‖ ≤
          radius * (2 / radius ^ 2) :=
        mul_le_mul_of_nonneg_left hTailBound hRadius.le
      _ = 2 / radius := by field_simp [hRadius.ne']
  calc
    ‖∫ angle in -(Real.pi / 2)..Real.pi / 2,
        newmanCircleParameterIntegrand
            (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
            time radius angle -
          newmanCircleParameterIntegrand
            (timeProfileLaplaceContinuation modulus) time radius angle‖ ≤
        (2 / radius) * |Real.pi / 2 - -(Real.pi / 2)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hPointwise
    _ = 2 * Real.pi / radius := by
      rw [abs_of_pos (by linarith [Real.pi_pos] :
        0 < Real.pi / 2 - -(Real.pi / 2))]
      field_simp [hRadius.ne']
      ring

theorem norm_leftSemicircle_truncated_le
    (modulus : ℕ) {time radius : ℝ} (hRadius : 0 < radius) :
    ‖newmanLeftSemicircleIntegral
        (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
        time radius‖ ≤ 2 * Real.pi / radius := by
  rw [newmanLeftSemicircleIntegral]
  have hPointwise : ∀ᵐ angle : ℝ ∂volume,
      angle ∈ uIoc (Real.pi / 2) (Real.pi + Real.pi / 2) →
        ‖newmanCircleParameterIntegrand
          (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
          time radius angle‖ ≤ 2 / radius := by
    filter_upwards [ae_ne_real (Real.pi + Real.pi / 2)] with angle hUpper hAngle
    have hAngleIoc : angle ∈ Ioc (Real.pi / 2) (Real.pi + Real.pi / 2) := by
      simpa [uIoc_of_le (by linarith [Real.pi_pos] :
        Real.pi / 2 ≤ Real.pi + Real.pi / 2)] using hAngle
    have hAngleIoo : angle ∈ Ioo (Real.pi / 2) (Real.pi + Real.pi / 2) :=
      ⟨hAngleIoc.1, lt_of_le_of_ne hAngleIoc.2 hUpper⟩
    let z := circleMap 0 radius angle
    have hzCircle : ‖z‖ = radius := by
      simp [z, norm_circleMap_zero, abs_of_pos hRadius]
    have hzReal : z.re < 0 := by
      change (circleMap 0 radius angle).re < 0
      rw [circleMap_zero_re]
      exact mul_neg_of_pos_of_neg hRadius
        (Real.cos_neg_of_pi_div_two_lt_of_lt hAngleIoo.1 hAngleIoo.2)
    have hTruncatedBound :
        ‖newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time z *
            newmanContourWeight time radius z‖ ≤ 2 / radius ^ 2 := by
      have hBound := norm_newmanTruncatedLaplace_mul_contourWeight_le
        (profile := coprimeMoebiusTimeProfile modulus) (bound := 1)
        (time := time) hRadius hzCircle
        (measurable_coprimeMoebiusTimeProfile modulus).aestronglyMeasurable.restrict
        (fun u hu => norm_coprimeMoebiusTimeProfile_le_one modulus u) hzReal
      simpa using hBound
    have hPathNorm : ‖circleMap 0 radius angle * I‖ = radius := by
      rw [norm_mul, norm_circleMap_zero, abs_of_pos hRadius, norm_I, mul_one]
    unfold newmanCircleParameterIntegrand
    change ‖(z * I) *
      (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time z *
        newmanContourWeight time radius z)‖ ≤ 2 / radius
    rw [norm_mul, hPathNorm]
    calc
      radius * ‖newmanTruncatedLaplace
          (coprimeMoebiusTimeProfile modulus) time z *
            newmanContourWeight time radius z‖ ≤
          radius * (2 / radius ^ 2) :=
        mul_le_mul_of_nonneg_left hTruncatedBound hRadius.le
      _ = 2 / radius := by field_simp [hRadius.ne']
  calc
    ‖∫ angle in Real.pi / 2..Real.pi + Real.pi / 2,
        newmanCircleParameterIntegrand
          (newmanTruncatedLaplace (coprimeMoebiusTimeProfile modulus) time)
          time radius angle‖ ≤
        (2 / radius) * |(Real.pi + Real.pi / 2) - Real.pi / 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hPointwise
    _ = 2 * Real.pi / radius := by
      rw [abs_of_pos (by linarith [Real.pi_pos] :
        0 < (Real.pi + Real.pi / 2) - Real.pi / 2)]
      field_simp [hRadius.ne']
      ring

theorem scaled_norm_newmanPrimitive_le
    (modulus : ℕ) [NeZero modulus] {time radius : ℝ}
    (hTime : 0 ≤ time) (hRadius : 0 < radius) :
    2 * Real.pi *
        ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ ≤
      4 * Real.pi / radius +
        ‖newmanImaginaryDiameterIntegral
          (timeProfileLaplaceContinuation modulus) time radius‖ := by
  let profile := coprimeMoebiusTimeProfile modulus
  let truncated := newmanTruncatedLaplace profile time
  let continuation := timeProfileLaplaceContinuation modulus
  let rightTruncated := newmanRightSemicircleIntegral truncated time radius
  let rightContinuation := newmanRightSemicircleIntegral continuation time radius
  let leftTruncated := newmanLeftSemicircleIntegral truncated time radius
  let error := newmanRightSemicircleError truncated continuation time radius
  let diameter := newmanImaginaryDiameterIntegral continuation time radius
  have hProfile : IntegrableOn profile (Ioc (0 : ℝ) time) :=
    integrableOn_coprimeMoebiusTimeProfile_Ioc modulus 0 time
  have hTruncatedDifferentiable : Differentiable ℂ truncated :=
    differentiable_newmanTruncatedLaplace hProfile
  have hResidue :
      (∮ z in C(0, radius), truncated z * newmanContourWeight time radius z) =
        2 * Real.pi * I * newmanPrimitive profile time :=
    circleIntegral_truncatedLaplace_mul_contourWeight profile time hRadius
      hTruncatedDifferentiable
  have hSplit :
      (∮ z in C(0, radius), truncated z * newmanContourWeight time radius z) =
        rightTruncated + leftTruncated := by
    exact circleIntegral_eq_semicircles hTruncatedDifferentiable.continuous time hRadius
  have hHalfDisk : rightContinuation + diameter = 0 :=
    rightSemicircle_add_imaginaryDiameter_eq_zero modulus time hRadius
  have hRightDifference : rightTruncated - rightContinuation = error :=
    rightSemicircle_truncated_sub_continuation modulus time hRadius
  have hContourIdentity :
      2 * Real.pi * I * newmanPrimitive profile time =
        error + leftTruncated - diameter := by
    calc
      2 * Real.pi * I * newmanPrimitive profile time =
          (∮ z in C(0, radius), truncated z * newmanContourWeight time radius z) :=
        hResidue.symm
      _ = rightTruncated + leftTruncated := hSplit
      _ = error + leftTruncated - diameter := by
        linear_combination hRightDifference + hHalfDisk
  have hErrorBound : ‖error‖ ≤ 2 * Real.pi / radius :=
    norm_rightSemicircleError_le modulus hTime hRadius
  have hLeftBound : ‖leftTruncated‖ ≤ 2 * Real.pi / radius :=
    norm_leftSemicircle_truncated_le modulus hRadius
  have hNormFactor : ‖(2 * Real.pi : ℂ) * I‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_I,
      mul_one]
  calc
    2 * Real.pi * ‖newmanPrimitive profile time‖ =
        ‖2 * Real.pi * I * newmanPrimitive profile time‖ := by
      rw [norm_mul, hNormFactor]
    _ = ‖error + leftTruncated - diameter‖ := by rw [hContourIdentity]
    _ ≤ ‖error‖ + ‖leftTruncated‖ + ‖diameter‖ := by
      calc
        ‖error + leftTruncated - diameter‖ ≤
            ‖error + leftTruncated‖ + ‖diameter‖ := norm_sub_le _ _
        _ ≤ (‖error‖ + ‖leftTruncated‖) + ‖diameter‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (2 * Real.pi / radius) + (2 * Real.pi / radius) + ‖diameter‖ := by
      gcongr
    _ = 4 * Real.pi / radius + ‖diameter‖ := by
      field_simp [hRadius.ne']
      ring

theorem tendsto_newmanPrimitive_coprimeMoebiusTimeProfile_zero
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (newmanPrimitive (coprimeMoebiusTimeProfile modulus))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let radius : ℝ := 4 / ε
  have hRadius : 0 < radius := div_pos (by norm_num) hε
  have hDiameter := tendsto_timeProfileLaplaceImaginaryDiameterIntegral
    modulus hRadius.le
  have hDiameterSmall : ∀ᶠ time in atTop,
      dist (newmanImaginaryDiameterIntegral
        (timeProfileLaplaceContinuation modulus) time radius) 0 <
          Real.pi * ε :=
    (Metric.tendsto_nhds.mp hDiameter) (Real.pi * ε) (mul_pos Real.pi_pos hε)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hDiameterSmall] with time hTime hSmall
  have hEstimate := scaled_norm_newmanPrimitive_le modulus hTime hRadius
  have hRadiusTerm : 4 * Real.pi / radius = Real.pi * ε := by
    dsimp [radius]
    field_simp [ne_of_gt hε]
  rw [hRadiusTerm] at hEstimate
  rw [dist_zero_right] at hSmall ⊢
  have hScaled :
      2 * Real.pi * ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ <
        2 * Real.pi * ε := by
    calc
      2 * Real.pi * ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ ≤
          Real.pi * ε +
            ‖newmanImaginaryDiameterIntegral
              (timeProfileLaplaceContinuation modulus) time radius‖ := hEstimate
      _ < Real.pi * ε + Real.pi * ε := add_lt_add_right hSmall _
      _ = 2 * Real.pi * ε := by ring
  exact (mul_lt_mul_iff_of_pos_left (mul_pos two_pos Real.pi_pos)).mp hScaled

end Submission.SieveMoebiusTauberianLimit
