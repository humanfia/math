-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/NormalCharts.lean.
-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/NormalCharts.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.ChartFields

/-! # Centered coordinates with an orthonormal frame at the base point -/

noncomputable section

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace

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

def normalPoint (c : BoxCover I M) (f : Frame I M) (i : Fin c.size) (p : BoxSpace) (z : ThreeSpace) :=
  p + toBox c f i p z

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace
