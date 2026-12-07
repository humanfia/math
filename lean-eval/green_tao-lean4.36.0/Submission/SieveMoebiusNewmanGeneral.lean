import Submission.SieveMoebiusPrimitiveLaplace

namespace Submission.SieveMoebiusNewmanGeneral

open Complex Filter MeasureTheory Metric Set
open scoped Topology
open Submission.SieveMoebiusPrimitives
open Submission.SieveMoebiusTauberianBoundary
open Submission.SieveMoebiusTauberianCircle
open Submission.SieveMoebiusTauberianEntire
open Submission.SieveMoebiusTauberianHalfDisk
open Submission.SieveMoebiusTauberianKernel
open Submission.SieveMoebiusTauberianLimit

private theorem differentiableOn_regularized_of
    {continuation : ℂ → ℂ} {domain : Set ℂ}
    (hOpen : IsOpen domain) (hZeroMem : (0 : ℂ) ∈ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (time radius : ℝ) :
    DifferentiableOn ℂ
      (newmanRegularizedIntegrand continuation time radius) domain := by
  have hDomainNhd : domain ∈ 𝓝 (0 : ℂ) := hOpen.mem_nhds hZeroMem
  have hDslope : DifferentiableOn ℂ (dslope continuation 0) domain :=
    (Complex.differentiableOn_dslope hDomainNhd).2 hDifferentiable
  intro z hz
  have hSlopeAt : DifferentiableAt ℂ (dslope continuation 0) z :=
    (hDslope z hz).differentiableAt (hOpen.mem_nhds hz)
  have hElementary : DifferentiableAt ℂ (fun w : ℂ =>
      exp (w * time) * (1 + w ^ 2 / (radius : ℂ) ^ 2)) z := by
    fun_prop
  unfold newmanRegularizedIntegrand
  exact (hElementary.mul hSlopeAt).differentiableWithinAt

private theorem rightSemicircle_add_imaginaryDiameter_eq_zero_of
    {continuation : ℂ → ℂ} {domain : Set ℂ} (time : ℝ) {radius : ℝ}
    (hRadius : 0 < radius) (hOpen : IsOpen domain)
    (hDiskDomain : newmanRightHalfDisk radius ⊆ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (hZero : continuation 0 = 0) :
    newmanRightSemicircleIntegral continuation time radius +
      newmanImaginaryDiameterIntegral continuation time radius = 0 := by
  let regularized := newmanRegularizedIntegrand continuation time radius
  let disk := newmanRightHalfDisk radius
  have hZeroDisk : (0 : ℂ) ∈ disk := by
    dsimp [disk, newmanRightHalfDisk]
    simp [hRadius.le]
  obtain ⟨thickness, hThickness, hThickeningSubset⟩ :=
    (isCompact_newmanRightHalfDisk radius).exists_cthickening_subset_open
      hOpen hDiskDomain
  let neighborhood := thickening thickness disk
  have hNeighborhoodOpen : IsOpen neighborhood := isOpen_thickening
  have hNeighborhoodConvex : Convex ℝ neighborhood :=
    (convex_newmanRightHalfDisk radius).thickening thickness
  have hNeighborhoodSubset : neighborhood ⊆ domain :=
    (thickening_subset_cthickening thickness disk).trans hThickeningSubset
  have hRegularizedDifferentiable : DifferentiableOn ℂ regularized neighborhood :=
    (differentiableOn_regularized_of hOpen (hDiskDomain hZeroDisk)
      hDifferentiable time radius).mono hNeighborhoodSubset
  obtain ⟨primitive, hPrimitiveWithin⟩ :=
    hNeighborhoodConvex.exists_forall_hasDerivWithinAt hRegularizedDifferentiable
  have hDiskSubset : disk ⊆ neighborhood := self_subset_thickening hThickness disk
  have hPrimitive (z : ℂ) (hz : z ∈ neighborhood) :
      HasDerivAt primitive (regularized z) z :=
    (hPrimitiveWithin z hz).hasDerivAt (hNeighborhoodOpen.mem_nhds hz)
  have hAngleOrder : -(Real.pi / 2) ≤ Real.pi / 2 := by
    linarith [Real.pi_pos]
  let arcIntegrand : ℝ → ℂ := fun angle =>
    (circleMap 0 radius angle * I) * regularized (circleMap 0 radius angle)
  have hArcInDisk {angle : ℝ}
      (hAngle : angle ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2)) :
      circleMap 0 radius angle ∈ disk := by
    apply circleMap_mem_newmanRightHalfDisk hRadius.le
    simpa [uIcc_of_le hAngleOrder] using hAngle
  have hArcDerivative (angle : ℝ)
      (hAngle : angle ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2)) :
      HasDerivAt (fun theta => primitive (circleMap 0 radius theta))
        (arcIntegrand angle) angle := by
    have hChain := (hPrimitive _ (hDiskSubset (hArcInDisk hAngle))).scomp angle
      (hasDerivAt_circleMap 0 radius angle)
    convert! hChain using 1
  have hArcIntegrable : IntervalIntegrable arcIntegrand volume
      (-(Real.pi / 2)) (Real.pi / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul (by fun_prop)
    apply hRegularizedDifferentiable.continuousOn.comp (by fun_prop)
    intro angle hAngle
    exact hDiskSubset (hArcInDisk hAngle)
  have hArcEvaluation :
      (∫ angle in -(Real.pi / 2)..Real.pi / 2, arcIntegrand angle) =
        primitive ((radius : ℂ) * I) - primitive (-((radius : ℂ) * I)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hArcDerivative hArcIntegrable]
    rw [circleMap_zero, circleMap_zero]
    push_cast
    rw [exp_pi_div_two_mul_I]
    have hNegativeArgument :
        (-((Real.pi : ℂ) / 2)) * I = (-(Real.pi : ℂ) / 2) * I := by ring
    rw [hNegativeArgument, exp_neg_pi_div_two_mul_I]
    congr 2
    ring
  let diameterIntegrand : ℝ → ℂ := fun ordinate =>
    I * regularized ((ordinate : ℂ) * I)
  have hDiameterInDisk {ordinate : ℝ}
      (hOrdinate : ordinate ∈ uIcc radius (-radius)) :
      (ordinate : ℂ) * I ∈ disk := by
    apply imaginary_mem_newmanRightHalfDisk
    simpa [uIcc_of_ge (neg_le_self hRadius.le)] using hOrdinate
  have hDiameterDerivative (ordinate : ℝ)
      (hOrdinate : ordinate ∈ uIcc radius (-radius)) :
      HasDerivAt (fun y : ℝ => primitive ((y : ℂ) * I))
        (diameterIntegrand ordinate) ordinate := by
    have hLine : HasDerivAt (fun y : ℝ => (y : ℂ) * I) I ordinate := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.mul_const I).hasDerivAt
    have hChain := (hPrimitive _ (hDiskSubset (hDiameterInDisk hOrdinate))).scomp
      ordinate hLine
    convert! hChain using 1
  have hDiameterIntegrable : IntervalIntegrable diameterIntegrand volume
      radius (-radius) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply hRegularizedDifferentiable.continuousOn.comp (by fun_prop)
    intro ordinate hOrdinate
    exact hDiskSubset (hDiameterInDisk hOrdinate)
  have hDiameterEvaluation :
      (∫ ordinate in radius..-radius, diameterIntegrand ordinate) =
        primitive (-((radius : ℂ) * I)) - primitive ((radius : ℂ) * I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      hDiameterDerivative hDiameterIntegrable]
    push_cast
    ring_nf
  have hArcOriginal :
      newmanRightSemicircleIntegral continuation time radius =
        ∫ angle in -(Real.pi / 2)..Real.pi / 2, arcIntegrand angle := by
    rw [newmanRightSemicircleIntegral]
    apply intervalIntegral.integral_congr
    intro angle hAngle
    have hz : circleMap 0 radius angle ≠ 0 :=
      circleMap_ne_center hRadius.ne'
    dsimp [arcIntegrand, regularized]
    rw [newmanRegularizedIntegrand_eq hZero hz]
  have hDiameterOriginal :
      newmanImaginaryDiameterIntegral continuation time radius =
        ∫ ordinate in radius..-radius, diameterIntegrand ordinate := by
    rw [newmanImaginaryDiameterIntegral]
    apply intervalIntegral.integral_congr_ae
    have hNonzero : ∀ᵐ ordinate : ℝ ∂volume, ordinate ≠ 0 := by
      rw [ae_iff]
      have hSet : {ordinate : ℝ | ¬ordinate ≠ 0} = ({0} : Set ℝ) := by
        ext ordinate
        simp
      rw [hSet]
      exact measure_singleton 0
    filter_upwards [hNonzero] with ordinate hOrdinate
    intro _
    have hz : (ordinate : ℂ) * I ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr hOrdinate) I_ne_zero
    dsimp [diameterIntegrand, regularized]
    rw [newmanRegularizedIntegrand_eq hZero hz]
  rw [hArcOriginal, hDiameterOriginal, hArcEvaluation, hDiameterEvaluation]
  abel


private theorem continuation_sub_truncated_eq_tail
    {profile : ℝ → ℂ} {continuation : ℂ → ℂ}
    (hMeasurable : AEStronglyMeasurable profile)
    (hProfile : ∀ time : ℝ, 0 ≤ time → ‖profile time‖ ≤ 1)
    (hLaplace : ∀ z : ℂ, 0 < z.re →
      continuation z = ∫ u in Ioi (0 : ℝ), profile u * exp (-z * u))
    {time : ℝ} (hTime : 0 ≤ time) {z : ℂ} (hz : 0 < z.re) :
    continuation z - newmanTruncatedLaplace profile time z =
      ∫ u in Ioi time, profile u * exp (-z * u) := by
  let integrand : ℝ → ℂ := fun u => profile u * exp (-z * u)
  have hWhole : IntegrableOn integrand (Ioi (0 : ℝ)) :=
    integrableOn_profile_mul_exp_Ioi hMeasurable
      (fun u hu => hProfile u hu.le) hz
  have hTail : IntegrableOn integrand (Ioi time) :=
    hWhole.mono_set (Ioi_subset_Ioi hTime)
  have hSplit := intervalIntegral.integral_interval_add_Ioi hWhole hTail
  rw [intervalIntegral.integral_of_le hTime] at hSplit
  rw [hLaplace z hz, newmanTruncatedLaplace]
  exact sub_eq_of_eq_add' hSplit.symm

set_option maxHeartbeats 2000000 in
private theorem intervalIntegrable_right_continuation_of
    {continuation : ℂ → ℂ} {domain : Set ℂ}
    (hDomain : {z : ℂ | 0 ≤ z.re} ⊆ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (time : ℝ) {radius : ℝ} (hRadius : 0 < radius) :
    IntervalIntegrable
      (fun angle => (circleMap 0 radius angle * I) *
        (continuation (circleMap 0 radius angle) *
          newmanContourWeight time radius (circleMap 0 radius angle)))
      volume (-(Real.pi / 2)) (Real.pi / 2) := by
  apply ContinuousOn.intervalIntegrable
  unfold newmanContourWeight
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.mul
  · apply hDifferentiable.continuousOn.comp (by fun_prop)
    intro angle hAngle
    apply hDomain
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

set_option maxHeartbeats 2000000 in
private theorem intervalIntegrable_right_truncated_of
    {profile : ℝ → ℂ} (hLocal : ∀ time : ℝ,
      IntegrableOn profile (Ioc (0 : ℝ) time))
    (time : ℝ) {radius : ℝ} (hRadius : 0 < radius) :
    IntervalIntegrable
      (fun angle => (circleMap 0 radius angle * I) *
        (newmanTruncatedLaplace profile time (circleMap 0 radius angle) *
          newmanContourWeight time radius (circleMap 0 radius angle)))
      volume (-(Real.pi / 2)) (Real.pi / 2) := by
  have hTransform : Continuous (newmanTruncatedLaplace profile time) :=
    (differentiable_newmanTruncatedLaplace (hLocal time)).continuous
  unfold newmanContourWeight
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.mul (hTransform.comp_continuousOn (by fun_prop))
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro angle hAngle
  exact circleMap_ne_center hRadius.ne'

noncomputable def newmanRightSemicircleErrorOf
    (profile : ℝ → ℂ) (continuation : ℂ → ℂ) (time radius : ℝ) : ℂ :=
  newmanRightSemicircleIntegral (newmanTruncatedLaplace profile time) time radius -
    newmanRightSemicircleIntegral continuation time radius

private theorem ae_ne_real (point : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ point := by
  rw [ae_iff]
  have hSet : {x : ℝ | ¬x ≠ point} = ({point} : Set ℝ) := by
    ext x
    simp
  rw [hSet]
  exact measure_singleton point

private theorem norm_rightSemicircleErrorOf_le
    {profile : ℝ → ℂ} {continuation : ℂ → ℂ} {domain : Set ℂ}
    (hMeasurable : AEStronglyMeasurable profile)
    (hProfile : ∀ time : ℝ, 0 ≤ time → ‖profile time‖ ≤ 1)
    (hLocal : ∀ time : ℝ, IntegrableOn profile (Ioc (0 : ℝ) time))
    (hDomain : {z : ℂ | 0 ≤ z.re} ⊆ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (hLaplace : ∀ z : ℂ, 0 < z.re →
      continuation z = ∫ u in Ioi (0 : ℝ), profile u * exp (-z * u))
    {time radius : ℝ} (hTime : 0 ≤ time) (hRadius : 0 < radius) :
    ‖newmanRightSemicircleErrorOf profile continuation time radius‖ ≤
      2 * Real.pi / radius := by
  rw [newmanRightSemicircleErrorOf, newmanRightSemicircleIntegral,
    newmanRightSemicircleIntegral,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_right_truncated_of hLocal time hRadius)
      (intervalIntegrable_right_continuation_of hDomain hDifferentiable time hRadius)]
  have hPointwise : ∀ᵐ angle : ℝ ∂volume,
      angle ∈ uIoc (-(Real.pi / 2)) (Real.pi / 2) →
        ‖(circleMap 0 radius angle * I) *
              (newmanTruncatedLaplace profile time (circleMap 0 radius angle) *
                newmanContourWeight time radius (circleMap 0 radius angle)) -
            (circleMap 0 radius angle * I) *
              (continuation (circleMap 0 radius angle) *
                newmanContourWeight time radius (circleMap 0 radius angle))‖ ≤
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
    let tail : ℂ := ∫ u in Ioi time, profile u * exp (-z * u)
    have hDifference :
        newmanTruncatedLaplace profile time z - continuation z = -tail := by
      rw [← neg_sub, continuation_sub_truncated_eq_tail hMeasurable hProfile
        hLaplace hTime hzReal]
    have hTailBound : ‖tail * newmanContourWeight time radius z‖ ≤
        2 / radius ^ 2 := by
      have hBound := norm_laplaceTail_mul_newmanContourWeight_le
        (profile := profile) (bound := 1) (time := time) hRadius hzCircle
        hMeasurable.restrict (fun u hu => hProfile u (hTime.trans hu.le)) hzReal
      simpa [tail] using hBound
    have hPathNorm : ‖circleMap 0 radius angle * I‖ = radius := by
      rw [norm_mul, norm_circleMap_zero, abs_of_pos hRadius, norm_I, mul_one]
    change ‖(z * I) *
        (newmanTruncatedLaplace profile time z * newmanContourWeight time radius z) -
      (z * I) * (continuation z * newmanContourWeight time radius z)‖ ≤
        2 / radius
    rw [show (z * I) *
          (newmanTruncatedLaplace profile time z * newmanContourWeight time radius z) -
        (z * I) * (continuation z * newmanContourWeight time radius z) =
        (z * I) * ((newmanTruncatedLaplace profile time z - continuation z) *
          newmanContourWeight time radius z) by ring]
    rw [hDifference, neg_mul, norm_mul, norm_neg, hPathNorm]
    calc
      radius * ‖tail * newmanContourWeight time radius z‖ ≤
          radius * (2 / radius ^ 2) :=
        mul_le_mul_of_nonneg_left hTailBound hRadius.le
      _ = 2 / radius := by field_simp [hRadius.ne']
  calc
    ‖∫ angle in -(Real.pi / 2)..Real.pi / 2,
        (circleMap 0 radius angle * I) *
              (newmanTruncatedLaplace profile time (circleMap 0 radius angle) *
                newmanContourWeight time radius (circleMap 0 radius angle)) -
            (circleMap 0 radius angle * I) *
              (continuation (circleMap 0 radius angle) *
                newmanContourWeight time radius (circleMap 0 radius angle))‖ ≤
        (2 / radius) * |Real.pi / 2 - -(Real.pi / 2)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hPointwise
    _ = 2 * Real.pi / radius := by
      rw [abs_of_pos (by linarith [Real.pi_pos] :
        0 < Real.pi / 2 - -(Real.pi / 2))]
      field_simp [hRadius.ne']
      ring

private theorem norm_leftSemicircle_truncated_of_le
    {profile : ℝ → ℂ}
    (hMeasurable : AEStronglyMeasurable profile)
    (hProfile : ∀ time : ℝ, 0 ≤ time → ‖profile time‖ ≤ 1)
    {time radius : ℝ} (hRadius : 0 < radius) :
    ‖newmanLeftSemicircleIntegral
        (newmanTruncatedLaplace profile time) time radius‖ ≤
      2 * Real.pi / radius := by
  rw [newmanLeftSemicircleIntegral]
  have hPointwise : ∀ᵐ angle : ℝ ∂volume,
      angle ∈ uIoc (Real.pi / 2) (Real.pi + Real.pi / 2) →
        ‖(circleMap 0 radius angle * I) *
          (newmanTruncatedLaplace profile time (circleMap 0 radius angle) *
            newmanContourWeight time radius (circleMap 0 radius angle))‖ ≤
          2 / radius := by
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
        ‖newmanTruncatedLaplace profile time z *
            newmanContourWeight time radius z‖ ≤ 2 / radius ^ 2 := by
      have hBound := norm_newmanTruncatedLaplace_mul_contourWeight_le
        (profile := profile) (bound := 1) (time := time) hRadius hzCircle
        hMeasurable.restrict (fun u hu => hProfile u hu) hzReal
      simpa using hBound
    have hPathNorm : ‖circleMap 0 radius angle * I‖ = radius := by
      rw [norm_mul, norm_circleMap_zero, abs_of_pos hRadius, norm_I, mul_one]
    change ‖(z * I) *
      (newmanTruncatedLaplace profile time z *
        newmanContourWeight time radius z)‖ ≤ 2 / radius
    rw [norm_mul, hPathNorm]
    calc
      radius * ‖newmanTruncatedLaplace profile time z *
          newmanContourWeight time radius z‖ ≤
          radius * (2 / radius ^ 2) :=
        mul_le_mul_of_nonneg_left hTruncatedBound hRadius.le
      _ = 2 / radius := by field_simp [hRadius.ne']
  calc
    ‖∫ angle in Real.pi / 2..Real.pi + Real.pi / 2,
        (circleMap 0 radius angle * I) *
          (newmanTruncatedLaplace profile time (circleMap 0 radius angle) *
            newmanContourWeight time radius (circleMap 0 radius angle))‖ ≤
        (2 / radius) * |(Real.pi + Real.pi / 2) - Real.pi / 2| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hPointwise
    _ = 2 * Real.pi / radius := by
      rw [abs_of_pos (by linarith [Real.pi_pos] :
        0 < (Real.pi + Real.pi / 2) - Real.pi / 2)]
      field_simp [hRadius.ne']
      ring


private theorem continuousOn_dslope_of
    {continuation : ℂ → ℂ} {domain : Set ℂ}
    (hOpen : IsOpen domain) (hDomain : {z : ℂ | 0 ≤ z.re} ⊆ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (radius : ℝ) :
    ContinuousOn (dslope continuation 0)
      ((fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-radius) radius) := by
  have hZeroDomain : (0 : ℂ) ∈ domain := hDomain (by simp)
  have hDomainNhd : domain ∈ 𝓝 (0 : ℂ) := hOpen.mem_nhds hZeroDomain
  have hDslopeDifferentiable : DifferentiableOn ℂ (dslope continuation 0) domain :=
    (Complex.differentiableOn_dslope hDomainNhd).2 hDifferentiable
  apply hDslopeDifferentiable.continuousOn.mono
  rintro z ⟨ordinate, hOrdinate, rfl⟩
  apply hDomain
  simp

private theorem scaled_norm_newmanPrimitive_of_le
    {profile : ℝ → ℂ} {continuation : ℂ → ℂ} {domain : Set ℂ}
    (hMeasurable : AEStronglyMeasurable profile)
    (hProfile : ∀ time : ℝ, 0 ≤ time → ‖profile time‖ ≤ 1)
    (hLocal : ∀ time : ℝ, IntegrableOn profile (Ioc (0 : ℝ) time))
    (hOpen : IsOpen domain) (hDomain : {z : ℂ | 0 ≤ z.re} ⊆ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (hZero : continuation 0 = 0)
    (hLaplace : ∀ z : ℂ, 0 < z.re →
      continuation z = ∫ u in Ioi (0 : ℝ), profile u * exp (-z * u))
    {time radius : ℝ} (hTime : 0 ≤ time) (hRadius : 0 < radius) :
    2 * Real.pi * ‖newmanPrimitive profile time‖ ≤
      4 * Real.pi / radius +
        ‖newmanImaginaryDiameterIntegral continuation time radius‖ := by
  let truncated := newmanTruncatedLaplace profile time
  let rightTruncated := newmanRightSemicircleIntegral truncated time radius
  let rightContinuation := newmanRightSemicircleIntegral continuation time radius
  let leftTruncated := newmanLeftSemicircleIntegral truncated time radius
  let error := newmanRightSemicircleErrorOf profile continuation time radius
  let diameter := newmanImaginaryDiameterIntegral continuation time radius
  have hTruncatedDifferentiable : Differentiable ℂ truncated :=
    differentiable_newmanTruncatedLaplace (hLocal time)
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
    rightSemicircle_add_imaginaryDiameter_eq_zero_of time hRadius hOpen
      (fun z hz => hDomain hz.2) hDifferentiable hZero
  have hRightDifference : rightTruncated - rightContinuation = error := rfl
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
    norm_rightSemicircleErrorOf_le hMeasurable hProfile hLocal hDomain
      hDifferentiable hLaplace hTime hRadius
  have hLeftBound : ‖leftTruncated‖ ≤ 2 * Real.pi / radius :=
    norm_leftSemicircle_truncated_of_le hMeasurable hProfile hRadius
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

theorem tendsto_newmanPrimitive_zero_of_bounded
    {profile : ℝ → ℂ} {continuation : ℂ → ℂ} {domain : Set ℂ}
    (hMeasurable : AEStronglyMeasurable profile)
    (hProfile : ∀ time : ℝ, 0 ≤ time → ‖profile time‖ ≤ 1)
    (hLocal : ∀ time : ℝ, IntegrableOn profile (Ioc (0 : ℝ) time))
    (hOpen : IsOpen domain) (hDomain : {z : ℂ | 0 ≤ z.re} ⊆ domain)
    (hDifferentiable : DifferentiableOn ℂ continuation domain)
    (hZero : continuation 0 = 0)
    (hLaplace : ∀ z : ℂ, 0 < z.re →
      continuation z = ∫ u in Ioi (0 : ℝ), profile u * exp (-z * u)) :
    Tendsto (newmanPrimitive profile) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let radius : ℝ := 4 / ε
  have hRadius : 0 < radius := div_pos (by norm_num) hε
  have hDiameter := tendsto_newmanImaginaryDiameterIntegral hZero hRadius.le
    (continuousOn_dslope_of hOpen hDomain hDifferentiable radius)
  have hDiameterSmall : ∀ᶠ time in atTop,
      dist (newmanImaginaryDiameterIntegral continuation time radius) 0 <
        Real.pi * ε :=
    (Metric.tendsto_nhds.mp hDiameter) (Real.pi * ε) (mul_pos Real.pi_pos hε)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hDiameterSmall]
    with time hTime hSmall
  have hEstimate := scaled_norm_newmanPrimitive_of_le hMeasurable hProfile hLocal
    hOpen hDomain hDifferentiable hZero hLaplace hTime hRadius
  have hRadiusTerm : 4 * Real.pi / radius = Real.pi * ε := by
    dsimp [radius]
    field_simp [ne_of_gt hε]
  rw [hRadiusTerm] at hEstimate
  rw [dist_zero_right] at hSmall ⊢
  have hScaled : 2 * Real.pi * ‖newmanPrimitive profile time‖ <
      2 * Real.pi * ε := by
    calc
      2 * Real.pi * ‖newmanPrimitive profile time‖ ≤
          Real.pi * ε +
            ‖newmanImaginaryDiameterIntegral continuation time radius‖ := hEstimate
      _ < Real.pi * ε + Real.pi * ε := add_lt_add_right hSmall _
      _ = 2 * Real.pi * ε := by ring
  exact (mul_lt_mul_iff_of_pos_left (mul_pos two_pos Real.pi_pos)).mp hScaled

end Submission.SieveMoebiusNewmanGeneral
