-- Adapted from this LOT tree, o008/x0017 at 4866f50, ShrunkCover.lean.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev
import Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration

/-! # Integration on a uniformly smaller family of covering boxes -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows (chartVolume framed_volume_in_chart framed_volume_finite)
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_in_double box_open box_ball)
open Set Metric MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] (c : BoxCover I M) [CompactSpace M]

/-- A single radius smaller than one still covers the compact manifold. -/
theorem shrunk_cover : ∃ ρ ∈ Ioo (0:ℝ) 1, (⋃ i, c.chart i '' ball 0 ρ) = univ := by
  let S := Ioo (0:ℝ) 1
  let : Nonempty S := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  let U := fun r : S => ⋃ i, c.chart i '' ball 0 (r:ℝ)
  have src (r : S) (i : Fin c.size) : ball 0 (r:ℝ) ⊆ (c.chart i).source :=
    fun p hp => (c.smooth i p (ball_subset_closedBall (ball_subset_ball (r.property.2.le.trans (by norm_num)) hp))).1
  have hU (r : S) : IsOpen (U r) := isOpen_iUnion fun i =>
    (c.chart i).isOpen_image_of_subset_source isOpen_ball (src r i)
  have cover : univ ⊆ ⋃ r, U r := by
    intro x _
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    rw [box_ball,mem_ball,dist_zero_right] at hp
    let r : S := ⟨(‖p‖+1)/2,by constructor <;> linarith [norm_nonneg p]⟩
    apply mem_iUnion.mpr
    refine ⟨r,mem_iUnion.mpr ⟨i,p,?_,rfl⟩⟩
    rw [mem_ball,dist_zero_right]
    change ‖p‖ < (‖p‖+1)/2
    linarith
  have mono {r s : S} (h : r.val ≤ s.val) : U r ⊆ U s :=
    iUnion_mono fun _ => image_mono (ball_subset_ball h)
  have directed : Directed (· ⊆ ·) U := fun r s => by
    rcases le_total r.val s.val with h | h
    · exact ⟨s,mono h,Subset.rfl⟩
    · exact ⟨r,Subset.rfl,mono h⟩
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover U hU cover directed
  exact ⟨r,r.property,univ_subset_iff.mp hr⟩

variable [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The physical measure is dominated by coordinate volume on a covering
family of interior subboxes, with an integrand-independent constant. -/
theorem shrunk_integral : ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ J ≥ (0:ℝ), ∀ W : M → ℝ, Continuous W →
    (∀ x, 0 ≤ W x) → (∫ x, W x ∂g.vol) ≤ J*∑ i, ∫ p in ball 0 ρ, W (c.chart i p) := by
  obtain ⟨ρ,hρ,cover⟩ := shrunk_cover c
  let B := ball (0 : BoxSpace) ρ
  let U := fun i : Fin c.size => c.chart i '' B
  have hB : B ⊆ box := box_ball ▸ ball_subset_ball hρ.2.le
  have src (i : Fin c.size) : box ⊆ (c.chart i).source := fun p hp => (c.smooth i p (box_in_double hp)).1
  have hU (i : Fin c.size) : IsOpen (U i) := (c.chart i).isOpen_image_of_subset_source isOpen_ball (hB.trans (src i))
  choose L T hL hT using framed_volume_in_chart g
  let J := ∑ i, T i
  let ν := fun i : Fin c.size => (volume.restrict B).map (c.chart i)
  have hν (i : Fin c.size) : AEMeasurable (c.chart i) (volume.restrict B) :=
    ((c.chart i).continuousOn.mono (hB.trans (src i))).aemeasurable isOpen_ball.measurableSet
  have dominated (i : Fin c.size) : g.vol.restrict (U i) ≤ (T i : ℝ≥0∞) • ν i := by
    have h := Measure.restrict_mono_measure (hT i) (U i)
    rw [Measure.restrict_restrict_of_subset (image_mono hB),Measure.restrict_smul] at h
    have hm : AEMeasurable (c.chart i) (volume.restrict box) := ((c.chart i).continuousOn.mono (src i)).aemeasurable box_open.measurableSet
    have he : (c.chart i) ⁻¹' U i ∩ box = B := by
      ext p
      constructor
      · rintro ⟨⟨q,hq,he⟩,hp⟩
        exact (c.chart i).injOn (src i (hB hq)) (src i hp) he ▸ hq
      · exact fun hp => ⟨mem_image_of_mem _ hp,hB hp⟩
    change g.vol.restrict (U i) ≤ (T i : ℝ≥0∞) • ((volume.restrict box).map (c.chart i)).restrict (U i) at h
    rwa [Measure.restrict_map_of_aemeasurable hm (hU i).measurableSet,
      Measure.restrict_restrict' box_open.measurableSet,he] at h
  have hglob : g.vol ≤ (J : ℝ≥0∞) • ∑ i, ν i := by
    have h := Measure.restrict_iUnion_le (μ := g.vol) (s := U)
    rw [show (⋃ i, U i) = univ from cover,Measure.restrict_univ,Measure.sum_fintype] at h
    apply h.trans
    rw [Finset.smul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (dominated i).trans
    apply Measure.le_iff.mpr
    intro s _
    exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (Finset.single_le_sum (fun j _ => (show (0:ℝ≥0) ≤ T j from bot_le)) (Finset.mem_univ i))) _
  refine ⟨ρ,hρ,J,J.coe_nonneg,?_⟩
  intro W hW hpos
  have hi (i : Fin c.size) : Integrable W (ν i) :=
    (integrable_map_measure hW.aestronglyMeasurable (hν i)).mpr
      ((Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration.chart_integrable i hW).mono_set hB)
  have hint := integral_mono_measure hglob (.of_forall hpos)
    ((integrable_finsetSum_measure.mpr (fun i _ => hi i)).smul_measure ENNReal.coe_ne_top)
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,integral_finsetSum_measure (fun i _ => hi i)] at hint
  apply hint.trans_eq
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_map (hν i) hW.aestronglyMeasurable

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev
