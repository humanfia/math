-- Adapted from this LOT tree, o008/x0023 at cdadef8, CoverIntegration.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.FramedVolume

namespace Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double)
open MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem framed_volume_le_cover : ∃ U : ℝ≥0, g.vol ≤ (U : ℝ≥0∞) • coverVolume c := by
  choose L U hL hU using framed_volume_in_chart g
  let B := ∑ i, U i
  have huniv : (⋃ i, c.chart i '' box) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (c.covers x)
  have h := Measure.restrict_iUnion_le (μ := g.vol) (s := fun i => c.chart i '' box)
  rw [huniv,Measure.restrict_univ,Measure.sum_fintype] at h
  refine ⟨B,h.trans ?_⟩
  change (∑ i, g.vol.restrict (c.chart i '' box)) ≤ (B:ℝ≥0∞) • ∑ i, chartVolume (c.chart i)
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun i _ => (hU i).trans ?_
  have hh : (U i : ℝ≥0∞) ≤ (B : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (Finset.single_le_sum (fun j _ => (show (0:ℝ≥0) ≤ U j from bot_le)) (Finset.mem_univ i))
  apply Measure.le_iff.mpr
  intro S _
  exact mul_le_mul_left hh _

variable [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem chart_integrable (i : Fin c.size) {W : M → ℝ} (hW : Continuous W) :
    IntegrableOn (fun p => W (c.chart i p)) box := by
  have hcont := hW.continuousOn.comp ((c.chart i).continuousOn.mono
    (fun p (hp : p ∈ Metric.closedBall (0:BoxSpace) 2) => (c.smooth i p hp).1)) (mapsTo_univ _ _)
  exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set box_in_double

omit [CompactSpace M] in
theorem integral_cover (c : BoxCover I M) {W : M → ℝ} (hW : Continuous W) :
    (∫ x, W x ∂coverVolume c) = ∑ i, ∫ p in box, W (c.chart i p) := by
  have hm (i : Fin c.size) : AEMeasurable (c.chart i) (volume.restrict box) :=
    ((c.chart i).continuousOn.mono (fun p hp => (c.smooth i p (box_in_double hp)).1)).aemeasurable box_open.measurableSet
  have hi (i : Fin c.size) : Integrable W (chartVolume (c.chart i)) :=
    (integrable_map_measure hW.aestronglyMeasurable (hm i)).mpr (chart_integrable i hW)
  rw [coverVolume,integral_finsetSum_measure (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_map (hm i) hW.aestronglyMeasurable

/-- Nonnegative continuous integrands can be estimated in the cover in both directions,
with a single constant independent of the integrand. -/
theorem cover_integral_comparison : ∃ J ≥ (1:ℝ), ∀ W : M → ℝ, Continuous W → (∀ x, 0 ≤ W x) →
    ((∫ x, W x ∂g.vol) ≤ J * ∑ i, ∫ p in box, W (c.chart i p)) ∧
    ((∑ i, ∫ p in box, W (c.chart i p)) ≤ J * ∫ x, W x ∂g.vol) := by
  obtain ⟨L,hL⟩ := coverVolume_le_framed_volume g
  obtain ⟨U,hU⟩ := framed_volume_le_cover g
  let _ := framed_volume_finite g
  let _ := coverVolume_finite c
  let J : ℝ := max 1 (max (U:ℝ) (L:ℝ))
  refine ⟨J,le_max_left ..,?_⟩
  intro W hW hpos
  have hle {μ ν : Measure M} [IsFiniteMeasure ν] {B : ℝ≥0} (h : μ ≤ (B:ℝ≥0∞) • ν) (hB : (B:ℝ) ≤ J) :
      (∫ x, W x ∂μ) ≤ J * ∫ x, W x ∂ν := by
    have hi := hW.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)
    have hc := integral_mono_measure h (Filter.Eventually.of_forall hpos) (hi.smul_measure ENNReal.coe_ne_top)
    rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hB (integral_nonneg hpos))
  rw [← integral_cover c hW]
  exact ⟨hle hU ((le_max_left ..).trans (le_max_right ..)),hle hL ((le_max_right ..).trans (le_max_right ..))⟩

end
end Submission.Obl.Weinstein__hessianSpectralWindows.CoverIntegration
