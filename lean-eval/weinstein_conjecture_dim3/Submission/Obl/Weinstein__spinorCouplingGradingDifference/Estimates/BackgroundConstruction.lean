-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/BackgroundConstruction.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.CoverIntegration
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Divergence
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.ChartCurvature

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Comparison of the physical measure and coordinate integration on each cover member. -/
def ChartBounds : Prop := ∀ i, ∃ L U : ℝ≥0,
  (volume.restrict unitBall).map (c.chart i) ≤ (L : ℝ≥0∞) • g.vol.restrict (c.chart i '' unitBall) ∧
  g.vol.restrict (c.chart i '' unitBall) ≤ (U : ℝ≥0∞) • (volume.restrict unitBall).map (c.chart i)

private theorem in_double : unitBall ⊆ closedBall (0:BoxSpace) 2 :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))

private theorem open_positive_of_charts (hcovers : ∀ x, ∃ i, x ∈ c.chart i '' unitBall)
    (hbound : ChartBounds g) : g.vol.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩ hzero
  obtain ⟨i,p,hp,rfl⟩ := hcovers x
  let e := c.chart i
  have hc : ContinuousOn e unitBall := e.continuousOn.mono fun y hy => (c.smooth i y (in_double hy)).1
  have hm := hc.aemeasurable (μ := (volume : Measure BoxSpace)) isOpen_ball.measurableSet
  obtain ⟨L,_,hL,_⟩ := hbound i
  have hle := hL.trans (_root_.smul_le_smul_left _ Measure.restrict_le_self)
  have h := hle U
  rw [smul_apply,smul_eq_mul,hzero,mul_zero,nonpos_iff_eq_zero] at h
  change (volume.restrict unitBall).map e U = 0 at h
  rw [Measure.map_apply_of_aemeasurable hm hU.measurableSet,
    Measure.restrict_apply₀ (hm.nullMeasurableSet_preimage hU.measurableSet)] at h
  have hn : e ⁻¹' U ∩ unitBall ∈ 𝓝 p := inter_mem
    ((c.smooth i p (in_double hp)).2.1.continuousAt (hU.mem_nhds hx)) (isOpen_ball.mem_nhds hp)
  exact (Measure.measure_pos_of_mem_nhds volume hn).ne' h

private theorem integral_comparison_of_charts [CompactSpace M] [IsFiniteMeasure g.vol]
    (hcovers : ∀ x, ∃ i, x ∈ c.chart i '' unitBall) (hbound : ChartBounds g) :
    ∃ J ≥ (1:ℝ), ∀ W : M → ℝ, Continuous W → (∀ x, 0 ≤ W x) →
    ((∫ x, W x ∂g.vol) ≤ J * ∑ i, ∫ p in unitBall, W (c.chart i p)) ∧
    ((∑ i, ∫ p in unitBall, W (c.chart i p)) ≤ J * ∫ x, W x ∂g.vol) := by
  choose L U hL hU using hbound
  let ν (i : Fin c.size) := (volume.restrict unitBall).map (c.chart i)
  let B := ∑ i, U i
  let A := ∑ i, L i
  let J : ℝ := max 1 (max (B:ℝ) (A:ℝ))
  have hu : (⋃ i, c.chart i '' unitBall) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (hcovers x)
  have hμ := Measure.restrict_iUnion_le (μ := g.vol) (s := fun i => c.chart i '' unitBall)
  rw [hu,Measure.restrict_univ,Measure.sum_fintype] at hμ
  have hμ' : g.vol ≤ (B:ℝ≥0∞) • ∑ i, ν i := by
    rw [Finset.smul_sum]
    apply hμ.trans (Finset.sum_le_sum fun i _ => (hU i).trans ?_)
    have h : (U i : ℝ≥0∞) ≤ (B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
      (Finset.single_le_sum (fun j _ => (show (0:ℝ≥0) ≤ U j from bot_le)) (Finset.mem_univ i))
    exact Measure.le_iff.mpr fun S _ => mul_le_mul_left h _
  have hν : (∑ i, ν i) ≤ (A:ℝ≥0∞) • g.vol := by
    change _ ≤ ((∑ i, L i : ℝ≥0) : ℝ≥0∞) • g.vol
    rw [ENNReal.ofNNReal_finsetSum,Finset.sum_smul]
    exact Finset.sum_le_sum fun i _ => (hL i).trans (_root_.smul_le_smul_left _ Measure.restrict_le_self)
  let _ := g.vol.smul_finite (c := (A:ℝ≥0∞)) ENNReal.coe_ne_top
  let _ := isFiniteMeasure_of_le ((A:ℝ≥0∞) • g.vol) hν
  refine ⟨J,le_max_left ..,?_⟩
  intro W hW hpos
  have hm (i : Fin c.size) : AEMeasurable (c.chart i) (volume.restrict unitBall) :=
    ((c.chart i).continuousOn.mono (fun p hp => (c.smooth i p (in_double hp)).1)).aemeasurable isOpen_ball.measurableSet
  have hi (i : Fin c.size) : Integrable W (ν i) :=
    (integrable_map_measure hW.aestronglyMeasurable (hm i)).mpr (CoverIntegration.chart_integrable i hW)
  have he : (∫ x, W x ∂∑ i, ν i) = ∑ i, ∫ p in unitBall, W (c.chart i p) := by
    rw [integral_finsetSum_measure (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => integral_map (hm i) hW.aestronglyMeasurable
  have hle {μ η : Measure M} [IsFiniteMeasure η] {D : ℝ≥0} (h : μ ≤ (D:ℝ≥0∞) • η) (hd : (D:ℝ) ≤ J) :
      (∫ x, W x ∂μ) ≤ J * ∫ x, W x ∂η := by
    have hi := hW.integrable_of_hasCompactSupport (μ := η) (.of_compactSpace _)
    have h := integral_mono_measure h (Eventually.of_forall hpos) (hi.smul_measure ENNReal.coe_ne_top)
    rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hd (integral_nonneg hpos))
  rw [← he]
  exact ⟨hle hμ' ((le_max_left ..).trans (le_max_right ..)), hle hν ((le_max_right ..).trans (le_max_right ..))⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Construct all spectral energy and counting inputs from finite chart measures,
Stokes' pairing identity, and differential calculus in the cover. -/
theorem backgroundData_of_stokes (hfinite : IsFiniteMeasure g.vol) (hStokes : StokesPairing g)
    (hcovers : ∀ x, ∃ i, x ∈ c.chart i '' unitBall) (hbound : ChartBounds g)
    (hs : ∀ i (P : OneForm I (M := M)) p, p ∈ closedBall 0 2 → ContDiffAt ℝ ∞ (chartForm I (c.chart i) P) p)
    (hinv : ∀ i p, p ∈ wideBox → (mfderiv 𝓘(ℝ,BoxSpace) I (c.chart i) p).IsInvertible) : BackgroundData g := by
  let _ := hfinite
  exact ⟨hfinite,open_positive_of_charts g hcovers hbound,
    fun b hb => ⟨framed_divergence_integrable g hStokes b hb,framed_integral_divergence g hStokes b hb⟩,
    integral_comparison_of_charts g hcovers hbound,hs,fun i _ _ hF p hp v w =>
      chartForm_curvature isOpen_ball (fun y hy => (c.smooth i y (ball_subset_closedBall hy)).2.1)
        (hinv i) hF (fun y hy => hs i _ y (ball_subset_closedBall hy)) hp v w⟩

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
