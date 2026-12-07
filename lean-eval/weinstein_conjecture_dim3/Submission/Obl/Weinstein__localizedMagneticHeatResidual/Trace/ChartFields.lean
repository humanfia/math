-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/ChartFields.lean.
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

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace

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

abbrev BoxTwoForm := BoxSpace →L[ℝ] BoxSpace →L[ℝ] ℝ

local instance : NormedAddCommGroup BoxTwoForm := inferInstance
local instance : NormedSpace ℝ BoxTwoForm := inferInstance

def chartWedge (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (j : Fin 3) (p : BoxSpace) :
    BoxSpace →L[ℝ] BoxSpace →L[ℝ] ℝ :=
  let u := chartCovector c f i (j+1) p
  let v := chartCovector c f i (j+2) p
  u.smulRight v - v.smulRight u

set_option maxHeartbeats 650000 in
theorem smooth_chartWedge (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (j : Fin 3)
    {p : BoxSpace} (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (chartWedge c f i j) p := by
  let B := ContinuousLinearMap.smulRightL ℝ BoxSpace (BoxSpace →L[ℝ] ℝ)
  have hu := smooth_chartCovector c f i (j+1) hp
  have hv := smooth_chartCovector c f i (j+2) hp
  exact (((B.contDiff.contDiffAt.comp p hu).clm_apply hv).sub
    ((B.contDiff.contDiffAt.comp p hv).clm_apply hu))

def chartCurvature (c : BoxCover I M) (i : Fin c.size) (F : TwoForm I (M := M)) (p : BoxSpace) :
    BoxSpace →L[ℝ] BoxSpace →L[ℝ] ℝ :=
  let D : BoxSpace →L[ℝ] E := mfderiv IB I (c.chart i) p
  let T : E →L[ℝ] E →L[ℝ] ℝ := F (c.chart i p)
  T.bilinearComp D D

theorem chartCurvature_eq [T2Space M] (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F) (p : BoxSpace) :
    chartCurvature c i F p = ∑ j, f.magnetic F (c.chart i p) j • chartWedge c f i j p := by
  let x := c.chart i p
  let D := mfderiv IB I (c.chart i) p
  let V (j : Fin 3) := f.vec j x
  let l (j : Fin 3) := chartCovector c f i j p
  have he (v : BoxSpace) : D v = ∑ j, l j v • V j := (f.expand x (D v)).symm
  have hdiag (j : Fin 3) : F x (V j) (V j) = 0 :=
    Submission.Lib.ReebFlow.exteriorDerivative_apply_self hF x _
  have hsk (j k : Fin 3) : F x (V j) (V k) = - F x (V k) (V j) :=
    Submission.Lib.ReebFlow.exteriorDerivative_skew hF x _ _
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change F x (D v) (D w) = _
  rw [he v, he w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  change _ = ∑ j, f.magnetic F x j * (l (j+1) v * l (j+2) w - l (j+2) v * l (j+1) w)
  simp only [Fin.sum_univ_three, Frame.magnetic]
  change _ = F x (V 1) (V 2) * (l 1 v * l 2 w - l 2 v * l 1 w) +
    F x (V 2) (V 0) * (l 2 v * l 0 w - l 0 v * l 2 w) +
    F x (V 0) (V 1) * (l 0 v * l 1 w - l 1 v * l 0 w)
  rw [hsk 0 2, hsk 1 0, hsk 2 1]
  simp only [hdiag]
  ring

omit [FiniteDimensional ℝ E] in
theorem magnetic_smooth (f : Frame I M) (F : TwoForm I (M := M)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => f.magnetic F x j) := by
  intro x
  have h := (F.contMDiff x).clm_bundle_apply
    (E₂ := fun y : M => TangentSpace I y →L[ℝ] ℝ) ((f.vec (j+1)).contMDiff x)
  exact (Bundle.contMDiffAt_totalSpace_iff.mp
    (h.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) ((f.vec (j+2)).contMDiff x))).2

/-- The supremum bounds on the magnetic coefficients and their chart
derivatives control the full derivative of the pulled-back bilinear form. -/
theorem chartCurvature_bounds [T2Space M] (c : BoxCover I M) (f : Frame I M) :
    ∃ K ≥ (1:ℝ), ∀ {P : OneForm I (M := M)} {F : TwoForm I (M := M)},
      IsExteriorDerivative I P F → ∀ {B J : ℝ},
      (∀ x j, |f.magnetic F x j| ≤ B) →
      (∀ (i : Fin c.size) j p, p ∈ box → ‖fderiv ℝ (fun y => f.magnetic F (c.chart i y) j) p‖ ≤ J) →
      ∀ (i : Fin c.size) p, p ∈ box →
        ‖chartCurvature c i F p‖ ≤ K*B ∧ ‖fderiv ℝ (chartCurvature c i F) p‖ ≤ K*(B+J) := by
  obtain ⟨C,hC,hW⟩ := chart_norms (fun q : Fin c.size × Fin 3 => chartWedge c f q.1 q.2)
    (fun q _ hp => smooth_chartWedge c f q.1 q.2 hp)
  refine ⟨3*C, by linarith, ?_⟩
  intro P F hF B J hB hJ i p hp
  let b (j : Fin 3) (x : BoxSpace) := f.magnetic F (c.chart i x) j
  let U (j : Fin 3) := chartWedge c f i j
  have hb (j) : DifferentiableAt ℝ (b j) p :=
    ((magnetic_smooth f F j _).comp p
      (c.smooth i p (box_in_double hp)).2.1).contDiffAt.differentiableAt (by simp)
  have hu (j) := (smooth_chartWedge c f i j (box_in_double hp)).differentiableAt (by simp)
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hb j).hasFDerivAt.fun_smul (hu j).hasFDerivAt)
  have h0B : 0 ≤ B := (abs_nonneg _).trans (hB (c.chart i p) 0)
  have h0J : 0 ≤ J := (norm_nonneg _).trans (hJ i 0 p hp)
  have hval (j) : ‖b j p • U j p‖ ≤ B*C := by
    rw [norm_smul]
    exact mul_le_mul (hB _ _) (hW (i,j) p (box_in_double hp)).1 (norm_nonneg _) h0B
  have hder (j) : ‖b j p • fderiv ℝ (U j) p + (fderiv ℝ (b j) p).smulRight (U j p)‖ ≤ (B+J)*C := by
    apply (norm_add_le ..).trans
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, add_mul]
    apply add_le_add
    · exact mul_le_mul (hB _ _) (hW (i,j) p (box_in_double hp)).2 (norm_nonneg _) h0B
    · exact mul_le_mul (hJ i j p hp) (hW (i,j) p (box_in_double hp)).1 (norm_nonneg _) h0J
  rw [show chartCurvature c i F = fun x => ∑ j, b j x • U j x from funext (chartCurvature_eq c f i hF)]
  constructor
  · apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => hval j)).trans_eq _)
    simp
    ring
  · rw [hd.fderiv]
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => hder j)).trans_eq _)
    simp
    ring

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
