-- Adapted from this LOT tree, o008/x0023 at cdadef8, ChartMeasure.lean.
import Submission.Obl.Weinstein__framedPrimitivePairing.ChartMeasure
import Submission.Lib.ContactMonopole

/-! # Comparing coordinate volume on a finite smooth box cover -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

set_option linter.style.nameCheck false in
export Submission.Obl.Weinstein__framedPrimitivePairing (chartVolume coverVolume coverVolume_finite)

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open MeasureTheory Set Metric
open scoped ENNReal NNReal Manifold ContDiff BigOperators

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

private abbrev doubleBox := closedBall (0 : BoxSpace) 2

private theorem box_subset_doubleBox : box ⊆ doubleBox := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨(abs_le.2 ⟨hs.1.le, hs.2.le⟩).trans (by norm_num),
    (show ‖z‖ < 1 by simpa [mem_ball] using hz).le.trans (by norm_num)⟩

private theorem measurable_box : MeasurableSet box :=
  measurableSet_Ioo.prod measurableSet_ball

private theorem finite_box_volume : IsFiniteMeasure ((volume : Measure BoxSpace).restrict box) :=
  isFiniteMeasure_restrict.mpr ((measure_mono box_subset_doubleBox).trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne

omit [T2Space M] [IsManifold I ∞ M] in
private theorem chartVolume_apply {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {U : Set M} (hU : MeasurableSet U) :
    chartVolume e U = volume (box ∩ e ⁻¹' U) := by
  have h : ContinuousOn e box :=
    e.continuousOn.mono fun p hp => (he p (box_subset_doubleBox hp)).1
  rw [chartVolume, Measure.map_apply_of_aemeasurable (h.aemeasurable measurable_box) hU,
    Measure.restrict_apply' measurable_box, inter_comm]

/-- Compact domain on which to bound the Jacobian of a chart transition. -/
private def overlap (e f : OpenPartialHomeomorph BoxSpace M) : Set BoxSpace :=
  doubleBox ∩ f ⁻¹' (e '' doubleBox)

omit [IsManifold I ∞ M] in
private theorem transition_image_le {e f : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) (hf : SmoothChart I f) :
    ∃ J : ℝ≥0, ∀ U : Set M, MeasurableSet U →
      volume ((e.symm ∘ f) '' ((box ∩ f ⁻¹' U) ∩ overlap e f)) ≤ J * chartVolume f U := by
  have : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let g : BoxSpace → BoxSpace := e.symm ∘ f
  have hec : ContinuousOn e doubleBox := e.continuousOn.mono fun x hx => (he x hx).1
  have hfc : ContinuousOn f doubleBox := f.continuousOn.mono fun x hx => (hf x hx).1
  have hclosed : IsClosed (overlap e f) :=
    hfc.preimage_isClosed_of_isClosed isClosed_closedBall
      ((isCompact_closedBall _ _).image_of_continuousOn hec).isClosed
  have hcompact : IsCompact (overlap e f) :=
    (isCompact_closedBall _ _).of_isClosed_subset hclosed inter_subset_left
  have hg (x : BoxSpace) (hx : x ∈ overlap e f) : ContDiffAt ℝ ∞ g x := by
    obtain ⟨p, hp, hpx⟩ := hx.2
    exact ((hpx ▸ (he p hp).2.2).comp x (hf x hx.1).2.1).contDiffAt
  have hdet : ContinuousOn (fun x => |(fderiv ℝ g x).det|) (overlap e f) := by
    intro x hx
    exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hg x hx).continuousAt_fderiv (by simp))).abs).continuousWithinAt
  obtain ⟨L, hL⟩ := hcompact.bddAbove_image hdet
  refine ⟨L.toNNReal, ?_⟩
  intro U hU
  let s := (box ∩ f ⁻¹' U) ∩ overlap e f
  have hm : MeasurableSet (box ∩ f ⁻¹' U) := by
    rw [← Subtype.image_preimage_val box (f ⁻¹' U)]
    exact (MeasurableEmbedding.subtype_coe measurable_box).measurableSet_image.mpr
      ((hfc.mono box_subset_doubleBox).domRestrict.measurable hU)
  have hs : MeasurableSet s := hm.inter hclosed.measurableSet
  calc
    volume (g '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ g x).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hs fun x hx =>
        ((hg x hx.2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ _ in s, (L.toNNReal : ℝ≥0∞) :=
      setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_coe.mpr
        ((hL (mem_image_of_mem _ hx.2)).trans (Real.le_coe_toNNReal L))
    _ ≤ L.toNNReal * chartVolume f U := by
      rw [lintegral_const, Measure.restrict_apply_univ, chartVolume_apply hf hU]
      exact mul_le_mul_right (measure_mono inter_subset_left) _

/-- Each smooth chart has a finite upper density bound with respect to the same
cover measure. Only its own Jacobian bound depends on the chart. -/
theorem chartVolume_le_smul_coverVolume (c : BoxCover I M)
    {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e) :
    ∃ J : ℝ≥0, chartVolume e ≤ (J : ℝ≥0∞) • coverVolume c := by
  classical
  choose J hJ using fun i => transition_image_le he (c.smooth i)
  let K : ℝ≥0 := ∑ i, J i
  refine ⟨K, Measure.le_iff.mpr ?_⟩
  intro U hU
  let part (i : Fin c.size) :=
    (e.symm ∘ c.chart i) '' ((box ∩ c.chart i ⁻¹' U) ∩ overlap e (c.chart i))
  have hcover : box ∩ e ⁻¹' U ⊆ ⋃ i, part i := by
    intro p hp
    obtain ⟨i, y, hy, hyp⟩ := c.covers (e p)
    refine mem_iUnion.mpr ⟨i, y, ⟨⟨hy, show c.chart i y ∈ U from hyp.symm ▸ hp.2⟩, box_subset_doubleBox hy, ?_⟩, ?_⟩
    · exact ⟨p, box_subset_doubleBox hp.1, hyp.symm⟩
    · exact (congrArg e.symm hyp).trans (e.left_inv (he p (box_subset_doubleBox hp.1)).1)
  calc
    chartVolume e U = volume (box ∩ e ⁻¹' U) := chartVolume_apply he hU
    _ ≤ volume (⋃ i, part i) := measure_mono hcover
    _ ≤ ∑ i, volume (part i) := measure_iUnion_fintype_le volume part
    _ ≤ ∑ i, (K : ℝ≥0∞) * chartVolume (c.chart i) U := by
      refine Finset.sum_le_sum fun i _ => (hJ i U hU).trans ?_
      exact mul_le_mul_left (ENNReal.coe_le_coe.mpr
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))) _
    _ = ((K : ℝ≥0∞) • coverVolume c) U := by
      simp only [coverVolume, smul_apply, smul_eq_mul, sum_apply, Finset.mul_sum]

omit [T2Space M] in
/-- Integration against the cover measure is a finite sum of coordinate integrals.
In particular local signed mass estimates on the fixed cover add without an
orientation or a choice of Riemannian metric. -/
theorem integral_coverVolume [CompactSpace M] (c : BoxCover I M) {v : M → ℝ}
    (hv : Continuous v) :
    ∫ x, v x ∂coverVolume c = ∑ i, ∫ p in box, v (c.chart i p) := by
  have := finite_box_volume
  unfold coverVolume chartVolume
  rw [integral_finsetSum_measure fun i _ =>
    hv.integrable_of_hasCompactSupport (μ := (volume.restrict box).map (c.chart i))
      (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun i _ => integral_map ?_ hv.aestronglyMeasurable
  exact ((c.chart i).continuousOn.mono fun p hp =>
    (c.smooth i p (box_subset_doubleBox hp)).1).aemeasurable measurable_box


end

end Submission.Obl.Weinstein__hessianSpectralWindows
