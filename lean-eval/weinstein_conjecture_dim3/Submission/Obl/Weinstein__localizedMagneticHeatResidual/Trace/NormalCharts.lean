-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/NormalCharts.lean.
-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/NormalCharts.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace.ChartFields

/-! # Centered coordinates with an orthonormal frame at the base point -/

noncomputable section

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Filter
open scoped Manifold ContDiff Topology

abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ

omit [FiniteDimensional ℝ E] in
/-- A single strict shrinking of the boxes still covers the compact manifold. -/
theorem shrunk_boxes_cover [CompactSpace M] (c : BoxCover I M) :
    ∃ b ∈ Ioo (0:ℝ) 1, ∀ x : M, ∃ i, x ∈ c.chart i '' ball 0 b := by
  let R := Ioo (0:ℝ) 1
  let : Nonempty R := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  let U (r : R) := ⋃ i, c.chart i '' ball 0 r.val
  have hopen (r : R) : IsOpen (U r) := by
    apply isOpen_iUnion
    intro i
    apply (c.chart i).isOpen_image_of_subset_source isOpen_ball
    intro p hp
    apply (c.smooth i p _).1
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [r.property.2]))) hp
  have hmono {r s : R} (hrs : r ≤ s) : U r ⊆ U s := iUnion_mono fun _ =>
    image_mono (ball_subset_ball hrs)
  obtain ⟨b,hb⟩ := isCompact_univ.elim_directed_cover U hopen (by
    intro x _
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    rw [box_ball, mem_ball_zero_iff] at hp
    obtain ⟨k,hpk,hk⟩ := exists_between hp
    exact mem_iUnion.mpr ⟨⟨k, (norm_nonneg p).trans_lt hpk, hk⟩,
      mem_iUnion.mpr ⟨i, p, mem_ball_zero_iff.mpr hpk, rfl⟩⟩)
    (fun r s => (le_total r s).elim (fun h => ⟨s,hmono h,Subset.rfl⟩)
      (fun h => ⟨r,Subset.rfl,hmono h⟩))
  exact ⟨b, b.2, fun x => mem_iUnion.mp (hb (mem_univ x))⟩

/-- The old chart displacement corresponding to an orthonormal displacement
at the center. -/
def toBox (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) :
    ThreeSpace →L[ℝ] BoxSpace :=
  ∑ j, (EuclideanSpace.proj j).smulRight (chartVector c f i j p)

def fromBox (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) :
    BoxSpace →L[ℝ] ThreeSpace :=
  ∑ j, (chartCovector c f i j p).smulRight (axis j)

omit [FiniteDimensional ℝ E] in
theorem toBox_axis (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) (j : Fin 3) :
    toBox c f i p (axis j) = chartVector c f i j p := by
  simp [toBox, EuclideanSpace.basisFun_apply, EuclideanSpace.proj, PiLp.single_apply,
    ite_smul]

theorem fromBox_vector (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) {p : BoxSpace}
    (hp : p ∈ box) (j : Fin 3) : fromBox c f i p (chartVector c f i j p) = axis j := by
  have he (k : Fin 3) : chartCovector c f i k p (chartVector c f i j p) =
      if k = j then 1 else 0 := by
    change f.covec k _ (mfderiv IB I (c.chart i) p _) = _
    rw [chart_vector_maps c f i j hp, f.dual]
  simp [fromBox, he, ite_smul]

def normalChange (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) {p : BoxSpace}
    (hp : p ∈ box) : ThreeSpace ≃L[ℝ] BoxSpace :=
  ContinuousLinearEquiv.equivOfInverse (toBox c f i p) (fromBox c f i p)
    (fun v => by
      simp only [toBox, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
        fromBox_vector c f i hp]
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v)
    (fun v => by
      apply (chart_invertible (c.smooth i) hp).injective
      let D : BoxSpace →L[ℝ] E := mfderiv IB I (c.chart i) p
      change D (toBox c f i p (fromBox c f i p v)) = D v
      simp only [fromBox, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
        toBox_axis]
      exact (Finset.sum_congr rfl fun j _ => congrArg (chartCovector c f i j p v • ·)
        (chart_vector_maps c f i j hp)).trans (f.expand _ _))

omit [FiniteDimensional ℝ E] in
private theorem smooth_toBox (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {p : BoxSpace} (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (toBox c f i) p := by
  apply ContDiffAt.sum
  intro j _
  let L := ContinuousLinearMap.smulRightL ℝ ThreeSpace BoxSpace (EuclideanSpace.proj j)
  exact L.contDiff.contDiffAt.comp p (smooth_chartVector c f i j hp)

private theorem smooth_fromBox (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {p : BoxSpace} (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (fromBox c f i) p := by
  apply ContDiffAt.sum
  intro j _
  let B := ContinuousLinearMap.smulRightL ℝ BoxSpace ThreeSpace
  exact (B.flip (axis j)).contDiff.contDiffAt.comp p (smooth_chartCovector c f i j hp)

def normalPoint (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) (z : ThreeSpace) :=
  p + toBox c f i p z

def normalVector (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) (j : Fin 3)
    (z : ThreeSpace) := fromBox c f i p (chartVector c f i j (normalPoint c f i p z))

omit [FiniteDimensional ℝ E] in
theorem normalPoint_deriv (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace)
    (z : ThreeSpace) : HasFDerivAt (normalPoint c f i p) (toBox c f i p) z :=
  ((toBox c f i p).hasFDerivAt.const_add p)

theorem normalVector_zero (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {p : BoxSpace} (hp : p ∈ box) (j : Fin 3) : normalVector c f i p j 0 = axis j := by
  simpa [normalVector, normalPoint] using fromBox_vector c f i hp j

/-- Every center admits a normalized chart on a ball of fixed positive radius.
The derivatives and inverses of the linear changes, and the value, derivative,
and deviation of each normalized frame vector, have uniform bounds. -/
theorem normal_charts [CompactSpace M] (c : BoxCover I M) (f : Frame I M) :
    ∃ b ∈ Ioo (0:ℝ) 1, (∀ x : M, ∃ i, x ∈ c.chart i '' ball 0 b) ∧
    ∃ ρ > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ i p, p ∈ ball 0 b →
      ‖toBox c f i p‖ ≤ K ∧ ‖fromBox c f i p‖ ≤ K ∧
      ∀ z ∈ ball (0 : ThreeSpace) ρ, normalPoint c f i p z ∈ box ∧
        ∀ j, ContDiffAt ℝ ∞ (normalVector c f i p j) z ∧
          ‖normalVector c f i p j z‖ ≤ K ∧ ‖fderiv ℝ (normalVector c f i p j) z‖ ≤ K ∧
          ‖normalVector c f i p j z - axis j‖ ≤ K*‖z‖ := by
  obtain ⟨b,hb,hcov⟩ := shrunk_boxes_cover c
  obtain ⟨L,hL,hTo⟩ := chart_norms (toBox c f) (fun i _ hp => smooth_toBox c f i hp)
  obtain ⟨T,hT,hFrom⟩ := chart_norms (fromBox c f) (fun i _ hp => smooth_fromBox c f i hp)
  obtain ⟨V,hV,hVec⟩ := chart_norms (fun q : Fin c.size × Fin 3 => chartVector c f q.1 q.2)
    (fun q _ hp => smooth_chartVector c f q.1 q.2 hp)
  let ρ := (1-b)/L
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hb.2) (lt_of_lt_of_le zero_lt_one hL)
  let K := (T*V)*L
  have hTV : 1 ≤ T*V := one_le_mul_of_one_le_of_one_le hT hV
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hTV hL
  have hLK : L ≤ K := le_mul_of_one_le_left (by linarith) hTV
  have hTVK : T*V ≤ K := le_mul_of_one_le_right (by linarith) hL
  have hTK : T ≤ K := (le_mul_of_one_le_right (by linarith) hV).trans hTVK
  refine ⟨b,hb,hcov,ρ,hρ,K,hK,fun i p hp => ?_⟩
  have hpbox : p ∈ box := box_ball ▸ ball_subset_ball hb.2.le hp
  have ht := (hTo i p (box_in_double hpbox)).1
  have hf := (hFrom i p (box_in_double hpbox)).1
  have hpoint (z : ThreeSpace) (hz : z ∈ ball 0 ρ) : normalPoint c f i p z ∈ box := by
    rw [box_ball, mem_ball_zero_iff]
    have hscale : L * ‖z‖ < 1 - b := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by linarith : 0 < L)).mp (mem_ball_zero_iff.mp hz)
    have hn := ((toBox c f i p).le_opNorm z).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg z))
    have hz' := hn.trans_lt hscale
    have hp' := mem_ball_zero_iff.mp hp
    exact (norm_add_le p _).trans_lt (by linarith)
  have hdiff (j : Fin 3) (z : ThreeSpace) (hz : z ∈ ball 0 ρ) :
      ContDiffAt ℝ ∞ (normalVector c f i p j) z ∧ ‖fderiv ℝ (normalVector c f i p j) z‖ ≤ K := by
    let q := normalPoint c f i p z
    have hq := box_in_double (hpoint z hz)
    have hd := smooth_chartVector c f i j hq
    have hinner : ContDiff ℝ ∞ (normalPoint c f i p) :=
      contDiff_const.add (toBox c f i p).contDiff
    refine ⟨((fromBox c f i p).contDiff.contDiffAt.comp z (hd.comp z hinner.contDiffAt)), ?_⟩
    have h := (fromBox c f i p).hasFDerivAt.comp z
      ((hd.differentiableAt (by simp)).hasFDerivAt.comp z (normalPoint_deriv c f i p z))
    rw [show fderiv ℝ (normalVector c f i p j) z = _ from h.fderiv]
    apply ((fromBox c f i p).opNorm_comp_le _).trans
    calc
      _ ≤ T * (V*L) := by
        apply mul_le_mul hf _ (norm_nonneg _) (by linarith)
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul (hVec (i,j) q hq).2 ht (norm_nonneg _) (by linarith))
      _ = K := by dsimp [K]; ring
  refine ⟨ht.trans hLK, hf.trans hTK, fun z hz => ⟨hpoint z hz, fun j => ?_⟩⟩
  have hx := hVec (i,j) _ (box_in_double (hpoint z hz))
  refine ⟨(hdiff j z hz).1, ((fromBox c f i p).le_opNorm _).trans
    ((mul_le_mul hf hx.1 (norm_nonneg _) (by linarith)).trans hTVK), (hdiff j z hz).2, ?_⟩
  have hh := (convex_ball (0:ThreeSpace) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hdiff j x hx).1.differentiableAt (by simp)) (fun x hx => (hdiff j x hx).2)
    (mem_ball_self hρ) hz
  simpa only [normalVector_zero c f i hpbox, sub_zero] using hh

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
