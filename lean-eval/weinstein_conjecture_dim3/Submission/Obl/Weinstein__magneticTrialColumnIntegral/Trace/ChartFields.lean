-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/ChartFields.lean.
-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/ChartFields.lean.
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates
import Submission.Lib.FramedMonopole
import Submission.Lib.ReebFlow.Contact

/-! # Coordinate bounds from frame bounds

Pulling back the three wedges of the coframe gives three fixed smooth
bilinear forms in each chart. Both the value and the first derivative of the
curvature can therefore be estimated using only the magnetic coefficients.
-/

noncomputable section

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

def chartVector (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (j : Fin 3) :
    BoxSpace → BoxSpace := VectorField.mpullback IB I (c.chart i) (f.vec j)

def chartCovector (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (j : Fin 3) :
    BoxSpace → BoxSpace →L[ℝ] ℝ := pullOne I (c.chart i) (f.covec j)

omit [FiniteDimensional ℝ E] in
theorem smooth_chartVector (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (j : Fin 3)
    {p : BoxSpace} (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (chartVector c f i j) p := by
  obtain ⟨hp', h, h'⟩ := c.smooth i p hp
  have hD := chart_inverse_derivatives hp' h h'
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (((f.vec j).contMDiff _).mpullback_vectorField_preimage h (.of_inverse hD.1 hD.2)
      (m := ∞) (by simp))

theorem smooth_chartCovector (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (j : Fin 3)
    {p : BoxSpace} (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (chartCovector c f i j) p :=
  pullOne_smoothAt (f.covec j) (c.smooth i p hp).2.1

/-- Uniform bounds on a finite family of smooth chart coefficients and their
first derivatives up to the closed unit box. -/
theorem chart_norms {ι V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : ι → BoxSpace → V) (hu : ∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ ∞ (u i) p) :
    ∃ K ≥ (1 : ℝ), ∀ i p, p ∈ closedBall 0 2 → ‖u i p‖ ≤ K ∧ ‖fderiv ℝ (u i) p‖ ≤ K := by
  let T (i : ι) (x : BoxSpace) := (u i x, fderiv ℝ (u i) x)
  have ht (i) : ContinuousOn (T i) (closedBall 0 2) := fun x hx =>
    ((hu i x hx).continuousAt.prodMk ((hu i x hx).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  choose k hk using fun i => (isCompact_closedBall 0 2).exists_bound_of_continuousOn (ht i)
  obtain ⟨K,hK⟩ := Finite.bddAbove_range k
  refine ⟨max 1 K, le_max_left .., fun i p hp => ?_⟩
  exact max_le_iff.mp (((hk i p hp).trans (hK (mem_range_self _))).trans (le_max_right _ _))

theorem chart_vector_maps (c : BoxCover I M) (f : Frame I M)
    (i : Fin c.size) (j : Fin 3) {p : BoxSpace} (hp : p ∈ box) :
    mfderiv IB I (c.chart i) p (chartVector c f i j p) = f.vec j (c.chart i p) :=
  ((chart_invertible (c.smooth i) hp).inverse_apply_eq.mp rfl).symm

theorem primitive_frame_bound (c : BoxCover I M) (f : Frame I M) :
    ∃ K ≥ (1 : ℝ), ∀ (P : OneForm I (M := M)) (L : ℝ), 0 ≤ L → PrimitiveBound I c P L →
      ∀ x j, |f.components P x j| ≤ K*L := by
  obtain ⟨K,hK,hv⟩ := chart_norms (fun q : Fin c.size × Fin 3 => chartVector c f q.1 q.2)
    (fun q _ hp => smooth_chartVector c f q.1 q.2 hp)
  refine ⟨K,hK,fun P L hL hP x j => ?_⟩
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  let v := chartVector c f i j p
  calc
    _ = ‖pullOne I (c.chart i) P p v‖ := congrArg abs
      (congrArg (P _) (chart_vector_maps c f i j hp).symm)
    _ ≤ ‖pullOne I (c.chart i) P p‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L*K := mul_le_mul (hP i p hp) (hv (i,j) p (box_in_double hp)).1 (norm_nonneg _) hL
    _ = _ := mul_comm .. 

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace
