import Submission.SieveMoebiusTauberianBoundary
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

namespace Submission.SieveMoebiusTauberianHalfDisk

open Complex Filter MeasureTheory Metric Set
open scoped Topology
open Submission.SieveMoebiusProfileContinuation
open Submission.SieveMoebiusTauberianBoundary
open Submission.SieveMoebiusTauberianKernel

noncomputable def newmanRightHalfDisk (radius : ℝ) : Set ℂ :=
  closedBall 0 radius ∩ {z : ℂ | 0 ≤ z.re}

theorem isCompact_newmanRightHalfDisk (radius : ℝ) :
    IsCompact (newmanRightHalfDisk radius) := by
  exact (isCompact_closedBall (0 : ℂ) radius).inter_right
    (isClosed_Ici.preimage continuous_re)

theorem convex_newmanRightHalfDisk (radius : ℝ) :
    Convex ℝ (newmanRightHalfDisk radius) :=
  (convex_closedBall 0 radius).inter (convex_halfSpace_re_ge 0)

theorem newmanRightHalfDisk_subset_timeProfileLaplaceDomain
    (modulus : ℕ) [NeZero modulus] (radius : ℝ) :
    newmanRightHalfDisk radius ⊆ timeProfileLaplaceDomain modulus := by
  intro z hz
  exact closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus hz.2

noncomputable def newmanRegularizedIntegrand
    (continuation : ℂ → ℂ) (time radius : ℝ) (z : ℂ) : ℂ :=
  exp (z * time) * (1 + z ^ 2 / (radius : ℂ) ^ 2) *
    dslope continuation 0 z

noncomputable def newmanRightSemicircleIntegral
    (continuation : ℂ → ℂ) (time radius : ℝ) : ℂ :=
  ∫ angle in -(Real.pi / 2)..Real.pi / 2,
    (circleMap 0 radius angle * I) *
      (continuation (circleMap 0 radius angle) *
        newmanContourWeight time radius (circleMap 0 radius angle))

lemma newmanRegularizedIntegrand_eq
    {continuation : ℂ → ℂ} {time radius : ℝ} {z : ℂ}
    (hZero : continuation 0 = 0) (hz : z ≠ 0) :
    newmanRegularizedIntegrand continuation time radius z =
      continuation z * newmanContourWeight time radius z := by
  rw [newmanRegularizedIntegrand, newmanContourWeight, dslope_of_ne _ hz,
    slope_def_field, hZero]
  field_simp [hz]
  ring

theorem differentiableOn_newmanRegularizedIntegrand
    (modulus : ℕ) [NeZero modulus] (time radius : ℝ) :
    DifferentiableOn ℂ
      (newmanRegularizedIntegrand
        (timeProfileLaplaceContinuation modulus) time radius)
      (timeProfileLaplaceDomain modulus) := by
  have hZeroDomain : (0 : ℂ) ∈ timeProfileLaplaceDomain modulus :=
    closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus (by simp)
  have hDomainNhd : timeProfileLaplaceDomain modulus ∈ 𝓝 (0 : ℂ) :=
    (isOpen_timeProfileLaplaceDomain modulus).mem_nhds hZeroDomain
  have hDslope : DifferentiableOn ℂ
      (dslope (timeProfileLaplaceContinuation modulus) 0)
      (timeProfileLaplaceDomain modulus) :=
    (Complex.differentiableOn_dslope hDomainNhd).2
      (differentiableOn_timeProfileLaplaceContinuation modulus)
  intro z hz
  have hSlopeAt : DifferentiableAt ℂ
      (dslope (timeProfileLaplaceContinuation modulus) 0) z :=
    (hDslope z hz).differentiableAt
      ((isOpen_timeProfileLaplaceDomain modulus).mem_nhds hz)
  have hElementary : DifferentiableAt ℂ (fun w : ℂ =>
      exp (w * time) * (1 + w ^ 2 / (radius : ℂ) ^ 2)) z := by
    fun_prop
  unfold newmanRegularizedIntegrand
  exact (hElementary.mul hSlopeAt).differentiableWithinAt

lemma circleMap_mem_newmanRightHalfDisk
    {radius angle : ℝ} (hRadius : 0 ≤ radius)
    (hAngle : angle ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    circleMap 0 radius angle ∈ newmanRightHalfDisk radius := by
  rw [newmanRightHalfDisk, mem_inter_iff]
  constructor
  · simp [mem_closedBall, dist_eq_norm, norm_circleMap_zero,
      abs_of_nonneg hRadius]
  · change 0 ≤ (circleMap 0 radius angle).re
    rw [circleMap_zero_re]
    exact mul_nonneg hRadius
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hAngle.1 hAngle.2)

lemma imaginary_mem_newmanRightHalfDisk
    {radius ordinate : ℝ} (hOrdinate : ordinate ∈ Icc (-radius) radius) :
    (ordinate : ℂ) * I ∈ newmanRightHalfDisk radius := by
  rw [newmanRightHalfDisk, mem_inter_iff]
  constructor
  · rw [mem_closedBall, dist_eq_norm]
    simpa [abs_le] using hOrdinate
  · simp

theorem rightSemicircle_add_imaginaryDiameter_eq_zero
    (modulus : ℕ) [NeZero modulus] (time : ℝ) {radius : ℝ}
    (hRadius : 0 < radius) :
    newmanRightSemicircleIntegral
        (timeProfileLaplaceContinuation modulus) time radius +
      newmanImaginaryDiameterIntegral
        (timeProfileLaplaceContinuation modulus) time radius = 0 := by
  let continuation := timeProfileLaplaceContinuation modulus
  let regularized := newmanRegularizedIntegrand continuation time radius
  let disk := newmanRightHalfDisk radius
  obtain ⟨thickness, hThickness, hThickeningSubset⟩ :=
    (isCompact_newmanRightHalfDisk radius).exists_cthickening_subset_open
      (isOpen_timeProfileLaplaceDomain modulus)
      (newmanRightHalfDisk_subset_timeProfileLaplaceDomain modulus radius)
  let neighborhood := thickening thickness disk
  have hNeighborhoodOpen : IsOpen neighborhood := isOpen_thickening
  have hNeighborhoodConvex : Convex ℝ neighborhood :=
    (convex_newmanRightHalfDisk radius).thickening thickness
  have hNeighborhoodSubset : neighborhood ⊆ timeProfileLaplaceDomain modulus :=
    (thickening_subset_cthickening thickness disk).trans hThickeningSubset
  have hRegularizedDifferentiable : DifferentiableOn ℂ regularized neighborhood :=
    (differentiableOn_newmanRegularizedIntegrand modulus time radius).mono
      hNeighborhoodSubset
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
    dsimp [arcIntegrand]
    dsimp [regularized, continuation]
    rw [newmanRegularizedIntegrand_eq
      (timeProfileLaplaceContinuation_zero modulus) hz]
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
    dsimp [diameterIntegrand]
    dsimp [regularized, continuation]
    rw [newmanRegularizedIntegrand_eq
      (timeProfileLaplaceContinuation_zero modulus) hz]
  rw [hArcOriginal, hDiameterOriginal, hArcEvaluation, hDiameterEvaluation]
  abel

end Submission.SieveMoebiusTauberianHalfDisk
