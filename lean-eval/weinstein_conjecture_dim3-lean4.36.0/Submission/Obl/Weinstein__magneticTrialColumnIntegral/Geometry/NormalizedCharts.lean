-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/NormalizedCharts.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/NormalizedCharts.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.Gaussian
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Lib.FramedWeitzenbock.DiracSquare

/-! # Centered coordinates normalized by the orthonormal frame -/

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Submission.Lib.FramedWeitzenbock
open Filter Set Metric
open scoped Topology ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def boxFrameVector (f : Frame I M) (e : BoxSpace → M) (j : Fin 3) (p : BoxSpace) : BoxSpace :=
  VectorField.mpullback 𝓘(ℝ,BoxSpace) I e (f.vec j) p

omit [FiniteDimensional ℝ E] in
theorem boxFrameVector_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) (j : Fin 3) :
    ContDiffAt ℝ ∞ (boxFrameVector f e j) p := by
  obtain ⟨hs,hc,hc'⟩ := he p hp
  obtain ⟨h₁,h₂⟩ := chart_inverse_derivatives hs hc hc'
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (((f.vec j).contMDiff (e p)).mpullback_vectorField_preimage hc
      (.of_inverse h₁ h₂) (m := ∞) (by simp))

theorem chart_frame_dual (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) (i j : Fin 3) :
    pullOne I e (f.covec i) p (boxFrameVector f e j p) = if i = j then 1 else 0 := by
  have h : mfderiv 𝓘(ℝ,BoxSpace) I e p (boxFrameVector f e j p) = f.vec j (e p) :=
    ((chart_invertible he hp).inverse_apply_eq.mp rfl).symm
  change f.covec i (e p) (mfderiv 𝓘(ℝ,BoxSpace) I e p _) = _
  rw [h,f.dual]

theorem chart_frame_expand (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) (v : BoxSpace) :
    ∑ j, pullOne I e (f.covec j) p v • boxFrameVector f e j p = v := by
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e p
  have inv : D.IsInvertible := chart_invertible he hp
  have h := congrArg D.inverse (f.expand (e p) (D v))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (inv.inverse_apply_self v)

/-- From components in the normalized Euclidean coordinates to the box
coordinates of the vector field at the center. -/
def centerFrameMap (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) : HeatSpace →L[ℝ] BoxSpace :=
  ∑ j, (EuclideanSpace.proj j).smulRight (boxFrameVector f e j p)

def centerCoframeMap (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) : BoxSpace →L[ℝ] HeatSpace :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm : _ ≃L[ℝ] _).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j ↦ pullOne I e (f.covec j) p))

omit [FiniteDimensional ℝ E] in
theorem centerFrameMap_apply (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) (z : HeatSpace) :
    centerFrameMap f e p z = ∑ j, z j • boxFrameVector f e j p := by
  simp only [centerFrameMap,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem centerCoframeMap_apply (f : Frame I M) (e : BoxSpace → M) (p v : BoxSpace) (j : Fin 3) :
    centerCoframeMap f e p v j = pullOne I e (f.covec j) p v := rfl

/-- The linear part of the normalized affine chart. The inverse is the actual
pulled-back global coframe at the center. -/
def centerFrameEquiv (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) : HeatSpace ≃L[ℝ] BoxSpace :=
  ContinuousLinearEquiv.equivOfInverse (centerFrameMap f e p) (centerCoframeMap f e p)
    (by
      intro z
      ext i
      rw [centerCoframeMap_apply,centerFrameMap_apply,map_sum]
      simp only [map_smul,chart_frame_dual f he hp,smul_eq_mul]
      simp)
    (by
      intro v
      rw [centerFrameMap_apply]
      exact chart_frame_expand f he hp v)

omit [FiniteDimensional ℝ E] in
theorem centerFrameMap_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) :
    ContDiffAt ℝ ∞ (centerFrameMap f e) p := by
  apply ContDiffAt.sum
  intro j _
  exact (((ContinuousLinearMap.smulRightL ℝ HeatSpace BoxSpace) (EuclideanSpace.proj j)).contDiff.comp_contDiffAt p
    (boxFrameVector_smoothAt f he hp j))

theorem centerCoframeMap_smoothAt (f : Frame I M) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ closedBall 0 2) :
    ContDiffAt ℝ ∞ (centerCoframeMap f e) p := by
  apply ContDiffAt.clm_comp contDiffAt_const
  exact (ContinuousLinearMap.piEquivL ℝ BoxSpace (fun _ : Fin 3 ↦ ℝ)).contDiff.comp_contDiffAt p
    (contDiffAt_pi.2 (fun j ↦ pullOne_smoothAt (f.covec j) (he p hp).2.1))

/-- Simultaneous compact bounds on a finite collection of box coefficient
functions and their first derivatives. -/
theorem finite_box_jet_bound {ι W : Type*} [Finite ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : ι → BoxSpace → W)
    (hu : ∀ i x, x ∈ closedBall 0 2 → ContDiffAt ℝ ∞ (u i) x) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ i x, x ∈ box → ‖u i x‖ ≤ k ∧ ‖fderiv ℝ (u i) x‖ ≤ k := by
  let b i (x : BoxSpace) := ‖u i x‖ + ‖fderiv ℝ (u i) x‖
  have hc i : ContinuousOn (b i) (closedBall 0 2) := fun x hx ↦
    ((hu i x hx).continuousAt.norm.add ((hu i x hx).continuousAt_fderiv (by simp)).norm).continuousWithinAt
  choose B hB using fun i ↦ (isCompact_closedBall (0:BoxSpace) 2).exists_bound_of_continuousOn (hc i)
  obtain ⟨k,hk⟩ := Finite.bddAbove_range B
  refine ⟨max 1 k,le_max_left ..,?_⟩
  intro i x hx
  have hh := ((hB i x (box_in_double hx)).trans (hk (mem_range_self i))).trans (le_max_right 1 k)
  have hb : 0 ≤ b i x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hb] at hh
  dsimp only [b] at hh
  exact ⟨by linarith only [hh,norm_nonneg (fderiv ℝ (u i) x)],by linarith only [hh,norm_nonneg (u i x)]⟩

def chartPlace (f : Frame I M) (e : BoxSpace → M) (p : BoxSpace) (z : HeatSpace) : BoxSpace :=
  p + centerFrameMap f e p z

end
end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
