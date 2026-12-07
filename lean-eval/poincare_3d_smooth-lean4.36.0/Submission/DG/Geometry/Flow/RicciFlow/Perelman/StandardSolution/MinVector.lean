-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompactChartAction.lean, DifferentialGeometry/Topology/Manifold/CurveCoordinates.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CostEndpoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/MinVector.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartRamp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartLipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.LowerBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Length

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompactChartAction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem lRampAct_slab_of_compact_chart
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (p : M) {A B : ℝ}
    (hreg : ∀ s ∈ Icc A B, T - s ^ 2 ∈ D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I p).target) :
    ∃ Cg Cs : ℝ, 0 ≤ Cg ∧ 0 ≤ Cs ∧
      ∀ {a L : ℝ} {y z : E} (hL : 0 < L),
        (∀ r ∈ Icc (0 : ℝ) L, a + r ∈ Icc A B) →
        MapsTo (lChartRamp y z hL.le).toFun (Icc (0 : ℝ) L) K →
        lChartAction S T a p (lChartRamp y z hL.le) ≤
          (Cg / 2) * (‖z - y‖ ^ 2 / L) + Cs * L := by
  let τ : ℝ → ℝ := fun s => T - s ^ 2
  let J : Set ℝ := τ '' Icc A B
  have hτc : ContinuousOn τ (Icc A B) :=
    (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.regular := by
    rintro _ ⟨s, hs, rfl⟩
    exact hreg s hs
  obtain ⟨Cg, hCg⟩ :=
    chartGramOp_bound (I := I) hS.smoothMetric hJreg hJc p hKchart hKc
  let Kman : Set M := (extChartAt I p).symm '' K
  have hKman : IsCompact Kman :=
    hKc.image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono (hKchart.trans interior_subset))
  let P : ℝ → M → ℝ := fun s x => 2 * s ^ 2 * S.scalar (T - s ^ 2) x
  have hpair : ContinuousOn
      (fun q : ℝ × M => (T - q.1 ^ 2, q.2)) (Icc A B ×ˢ Kman) :=
    (continuous_const.sub (continuous_fst.pow 2)).continuousOn.prodMk
      continuous_snd.continuousOn
  have hmaps : MapsTo (fun q : ℝ × M => (T - q.1 ^ 2, q.2))
      (Icc A B ×ˢ Kman) (D.carrier ×ˢ (univ : Set M)) := by
    intro q hq
    exact ⟨D.regular_subset (hreg q.1 hq.1), mem_univ _⟩
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hscalar : ContinuousOn
      (fun q : ℝ × M => S.scalar (T - q.1 ^ 2) q.2) (Icc A B ×ˢ Kman) := by
    simpa only [Function.comp_def] using hSc.scalar_continuousOn.comp hpair hmaps
  have hP : ContinuousOn (fun q : ℝ × M => P q.1 q.2) (Icc A B ×ˢ Kman) :=
    (continuous_const.mul (continuous_fst.pow 2)).continuousOn.mul hscalar
  obtain ⟨Cs0, hCs0⟩ :=
    (isCompact_Icc.prod hKman).exists_bound_of_continuousOn hP
  let Cs : ℝ := max Cs0 0
  refine ⟨Cg, Cs, NNReal.coe_nonneg Cg, le_max_right _ _, ?_⟩
  intro a L y z hL htime hrange
  apply lRampAct_bound (I := I) S hS T a p hL
  · intro r hr
    exact hreg (a + r) (htime r hr)
  · intro r hr
    exact hKchart (hrange hr)
  · intro r hr
    exact hCg (T - (a + r) ^ 2, (lChartRamp y z hL.le).toFun r)
      ⟨⟨a + r, htime r hr, rfl⟩, hrange hr⟩
  · intro r hr
    have hpoint : (extChartAt I p).symm ((lChartRamp y z hL.le).toFun r) ∈ Kman :=
      ⟨(lChartRamp y z hL.le).toFun r, hrange hr, rfl⟩
    have hb := hCs0
      (a + r, (extChartAt I p).symm ((lChartRamp y z hL.le).toFun r))
      ⟨htime r hr, hpoint⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left Cs0 0)
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CompactChartAction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CurveCoordinates.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_endpoint_chart_displacement_bound
    (α : ℝ → M) (b : ℝ)
    (hα : ContMDiffAt 𝓘(ℝ, ℝ) I 1 α b) :
    let p := α b
    let e := extChartAt I p
    ∃ R : ℝ, 0 < R ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∃ V : ℝ, 0 ≤ V ∧
          Metric.closedBall (e p) R ⊆ interior e.target ∧
          ∀ s ∈ Icc (b - δ) b,
            α s ∈ e.source ∧
            e (α s) ∈ Metric.ball (e p) (R / 2) ∧
            ‖e (α s) - e p‖ ≤ V * |s - b| := by
  let p := α b
  let e := extChartAt I p
  let z := e p
  let F : ℝ → E := e ∘ α
  have hF : ContDiffAt ℝ 1 F b :=
    ((contMDiffAt_extChartAt (I := I) (x := p) (n := 1)).comp b hα).contDiffAt
  have hF0 : F b = z := rfl
  have htarget : interior e.target ∈ 𝓝 z :=
    interior_mem_nhds.mpr (extChartAt_target_mem_nhds (I := I) p)
  obtain ⟨R, hR, hRsub⟩ :=
    (Metric.nhds_basis_closedBall (x := z)).mem_iff.mp htarget
  obtain ⟨K, W, hW, hLip⟩ := hF.exists_lipschitzOnWith
  have hsource : α ⁻¹' e.source ∈ 𝓝 b :=
    hα.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) p)
  have hhalf : F ⁻¹' Metric.ball z (R / 2) ∈ 𝓝 b := by
    apply hF.continuousAt.preimage_mem_nhds
    simpa only [hF0] using Metric.ball_mem_nhds z (half_pos hR)
  have hneighborhood :
      ((W ∩ (α ⁻¹' e.source)) ∩
        (F ⁻¹' Metric.ball z (R / 2))) ∈ 𝓝 b :=
    inter_mem (inter_mem hW hsource) hhalf
  obtain ⟨δ, hδ, hδsub⟩ :=
    (Metric.nhds_basis_closedBall (x := b)).mem_iff.mp hneighborhood
  refine ⟨R, hR, δ, hδ, (K : ℝ), K.2, hRsub, ?_⟩
  intro s hs
  have hsball : s ∈ Metric.closedBall b δ := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    apply abs_le.mpr
    constructor
    · linarith only [hs.1]
    · linarith only [hs.2, hδ]
  have hsneighborhood := hδsub hsball
  refine ⟨hsneighborhood.1.2, hsneighborhood.2, ?_⟩
  have hdist :=
    hLip.dist_le_mul s hsneighborhood.1.1 b (mem_of_mem_nhds hW)
  change ‖F s - z‖ ≤ (K : ℝ) * |s - b|
  simpa only [dist_eq_norm, Real.norm_eq_abs, hF0] using hdist

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CurveCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CostEndpoint.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology Interval
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

omit [I.Boundaryless] in
private theorem action_interval_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T A B : ℝ) (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha)
    (hreg : ∀ s ∈ Icc A B, T - s ^ 2 ∈ D.regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc A B, ∀ b ∈ Icc A B,
      |lRegularizedAction S T alpha a b| ≤ C * |b - a| := by
  have hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc A B) := by
    have hm : MapsTo (fun s : ℝ => (T, s)) (Icc A B)
        {q : ℝ × ℝ | q.1 - q.2 ^ 2 ∈ D.regular} := by
      intro s hs
      exact hreg s hs
    have hc := (lRegularizedLag_time_cont S hS alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn hm
    exact hc
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max C0 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro a ha b hb
  have hbound : ∀ s ∈ Ι a b, ‖lRegularizedLagrangian S T alpha s‖ ≤ C := by
    intro s hs
    have hs' : s ∈ Icc A B := by
      have hl : A ≤ min a b := le_min ha.1 hb.1
      have hu : max a b ≤ B := max_le ha.2 hb.2
      exact ⟨hl.trans hs.1.le, hs.2.trans hu⟩
    exact (hC0 s hs').trans (le_max_left _ _)
  simpa only [lRegularizedAction, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private theorem lCost_le_chart_ramp_bdd
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T b c : ℝ) (hc : 0 < c) (hcb : c < b)
    (x p : M) (alpha : ℝ → M)
    (halpha : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1
      alpha (Icc 0 c))
    (hstart : alpha 0 = x)
    (hcsrc : alpha c ∈ (chartAt H p).source)
    (z : E)
    (hreg : ∀ s ∈ Icc (0 : ℝ) b, T - s ^ 2 ∈ D.regular)
    (hbdd : BddBelow {r : ℝ | ∃ gamma : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
        gamma 0 = x ∧ gamma b = (extChartAt I p).symm z ∧
          lRegularizedAction S T gamma 0 b = r})
    (htar : MapsTo
      (lChartRamp (extChartAt I p (alpha c)) z
        (sub_nonneg.mpr hcb.le)).toFun
      (Icc (0 : ℝ) (b - c)) (extChartAt I p).target) :
    lCost S T x ((extChartAt I p).symm z) (b ^ 2) ≤
      lRegularizedAction S T alpha 0 c +
        lChartAction S T c p
          (lChartRamp (extChartAt I p (alpha c)) z
            (sub_nonneg.mpr hcb.le)) := by
  let y₀ : E := extChartAt I p (alpha c)
  let u := lChartRamp y₀ z (sub_nonneg.mpr hcb.le)
  let beta : ℝ → M := fun s =>
    (extChartAt I p).symm (u.toFun (s - c))
  have hu : ContDiffOn ℝ 1 u.toFun (Icc (0 : ℝ) (b - c)) := by
    have haff : ContDiff ℝ 1
        (fun r : ℝ => y₀ + (r / (b - c)) • (z - y₀)) :=
      contDiff_const.add
        ((contDiff_id.div_const (b - c)).smul contDiff_const)
    apply haff.contDiffOn.congr
    intro r hr
    exact lRamp_apply (y := y₀) (z := z)
      (sub_nonneg.mpr hcb.le) hr
  have hshift : MapsTo (fun s : ℝ => s - c)
      (Icc c b) (Icc (0 : ℝ) (b - c)) := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 c⟩
  have hcoord : ContDiffOn ℝ 1
      (fun s : ℝ => u.toFun (s - c)) (Icc c b) :=
    hu.comp (contDiff_id.sub contDiff_const).contDiffOn hshift
  have hbeta : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1
      beta (Icc c b) := by
    change ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1
      ((extChartAt I p).symm ∘ fun s : ℝ => u.toFun (s - c))
      (Icc c b)
    apply (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).comp
      hcoord.contMDiffOn
    intro s hs
    exact htar (hshift hs)
  have hbetaStart : beta c = alpha c := by
    change (extChartAt I p).symm (u.toFun (c - c)) = alpha c
    rw [sub_self]
    have hu0 : u.toFun 0 = y₀ :=
      lRamp_start (y := y₀) (z := z) (sub_nonneg.mpr hcb.le)
    rw [hu0]
    change (extChartAt I p).symm (extChartAt I p (alpha c)) = alpha c
    exact (extChartAt I p).left_inv (by
      simpa only [extChartAt_source] using hcsrc)
  have hbetaEnd : beta b = (extChartAt I p).symm z := by
    change (extChartAt I p).symm (u.toFun (b - c)) =
      (extChartAt I p).symm z
    have hub : u.toFun (b - c) = z :=
      lRamp_end (y := y₀) (z := z) (sub_pos.mpr hcb)
    rw [hub]
  have hregTail : ∀ s ∈ Icc c b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact hreg s ⟨hc.le.trans hs.1, hs.2⟩
  have haction : lRegularizedAction S T beta c b =
      lChartAction S T c p u := by
    exact lRampAct_eq (I := I) S hS T c b p
      (y := y₀) (z := z) hcb htar hregTail
  have hjoin := lCost_le_join_bdd (I := I) S hS T b
    (hc.trans hcb) x ((extChartAt I p).symm z)
    (c := c) hc hcb hbdd hreg alpha beta
    halpha hbeta hbetaStart.symm hstart hbetaEnd
  rw [haction] at hjoin
  exact hjoin

theorem lCost_lt_event_of_bdd
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T b : ℝ) (hb : 0 < b)
    (hreg : ∀ s ∈ Icc 0 b, T - s ^ 2 ∈ D.regular)
    (x y : M) (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha)
    (hstart : alpha 0 = x) (hend : alpha b = y)
    (hbdd : ∀ z : M, BddBelow {r : ℝ | ∃ gamma : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
        gamma 0 = x ∧ gamma b = z ∧ lRegularizedAction S T gamma 0 b = r})
    (A : ℝ) (hA : lRegularizedAction S T alpha 0 b < A) :
    ∀ᶠ z in 𝓝 y, lCost S T x z (b ^ 2) < A := by
  subst y
  let p := alpha b
  let e := extChartAt I p
  let w := e p
  obtain ⟨R, hR, d0, hd0, V, hV, hKtar, hcoord⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_endpoint_chart_displacement_bound
      (I := I) alpha b halpha.contMDiffAt
  obtain ⟨Ca, hCa, htail⟩ := action_interval_bound S hS T 0 b alpha halpha hreg
  obtain ⟨Cg, Cs, hCg, hCs, hramp⟩ :=
    lRampAct_slab_of_compact_chart S hS T p hreg (isCompact_closedBall w R) hKtar
  let C : ℝ := Ca + (Cg / 2) * (V + 1) ^ 2 + Cs
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hgap : 0 < A - lRegularizedAction S T alpha 0 b := sub_pos.mpr hA
  obtain ⟨d, hd, hdsmall⟩ := exists_between
    (lt_min hb (lt_min hd0 (div_pos hgap (show 0 < C + 1 by linarith))))
  have hdb : d < b := (lt_min_iff.mp hdsmall).1
  have hdd0 : d < d0 := (lt_min_iff.mp (lt_min_iff.mp hdsmall).2).1
  have hdgap : d < (A - lRegularizedAction S T alpha 0 b) / (C + 1) :=
    (lt_min_iff.mp (lt_min_iff.mp hdsmall).2).2
  let c := b - d
  have hc : 0 < c := sub_pos.mpr hdb
  have hcb : c < b := sub_lt_self b hd
  have hlen : b - c = d := by dsimp only [c]; ring
  have hcnear : c ∈ Icc (b - d0) b :=
    ⟨by dsimp only [c]; linarith only [hdd0], hcb.le⟩
  obtain ⟨hcsrc, hcball, hcdisp⟩ := hcoord c hcnear
  have hcK : e (alpha c) ∈ Metric.closedBall w R :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hR]) hcball)
  have hcdisp' : ‖e (alpha c) - w‖ ≤ V * d := by
    have habs : |c - b| = d := by rw [abs_of_nonpos (sub_nonpos.mpr hcb.le)]; linarith only [hlen]
    simpa only [habs] using hcdisp
  have hzclose : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧
      ‖e z - w‖ < min d (R / 2) := by
    have hecont : ContinuousAt e p := continuousAt_extChartAt p
    have hball := hecont.preimage_mem_nhds
      (Metric.ball_mem_nhds w (lt_min hd (half_pos hR)))
    filter_upwards [extChartAt_source_mem_nhds (I := I) p, hball] with z hz hzball
    exact ⟨hz, by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using hzball⟩
  filter_upwards [hzclose] with z hz
  have hzK : e z ∈ Metric.closedBall w R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hz.2.trans_le (min_le_right _ _)).le.trans (by linarith only [hR])
  have hdist : ‖e z - e (alpha c)‖ ≤ (V + 1) * d := by
    calc
      ‖e z - e (alpha c)‖ ≤ ‖e z - w‖ + ‖w - e (alpha c)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖e z - w‖ + ‖e (alpha c) - w‖ := by rw [norm_sub_rev w]
      _ ≤ d + V * d := add_le_add (hz.2.trans_le (min_le_left _ _)).le hcdisp'
      _ = (V + 1) * d := by ring
  have hsquare : ‖e z - e (alpha c)‖ ^ 2 / (b - c) ≤ (V + 1) ^ 2 * d := by
    rw [hlen]
    calc
      ‖e z - e (alpha c)‖ ^ 2 / d ≤ ((V + 1) * d) ^ 2 / d :=
        div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist) hd.le
      _ = (V + 1) ^ 2 * d := by field_simp
  have hrange := lRamp_mapsTo (convex_closedBall w R)
    (sub_nonneg.mpr hcb.le) hcK hzK
  have hclock : ∀ r ∈ Icc 0 (b - c), c + r ∈ Icc 0 b := by
    intro r hr
    constructor <;> linarith only [hc, hr.1, hr.2]
  have hrampsmall : lChartAction S T c p
      (lChartRamp (e (alpha c)) (e z) (sub_nonneg.mpr hcb.le)) ≤
      ((Cg / 2) * (V + 1) ^ 2 + Cs) * d := by
    have h := hramp (sub_pos.mpr hcb) hclock hrange
    calc
      _ ≤ (Cg / 2) * (‖e z - e (alpha c)‖ ^ 2 / (b - c)) + Cs * (b - c) := h
      _ ≤ (Cg / 2) * ((V + 1) ^ 2 * d) + Cs * d := by
        rw [hlen]
        have hmul : (Cg / 2) * (‖e z - e (alpha c)‖ ^ 2 / d) ≤
            (Cg / 2) * ((V + 1) ^ 2 * d) :=
          mul_le_mul_of_nonneg_left (by simpa only [hlen] using hsquare) (by positivity)
        exact add_le_add hmul le_rfl
      _ = _ := by ring
  have hjoin := lCost_le_chart_ramp_bdd S hS T b c hc hcb x p alpha
    halpha.contMDiffOn hstart (by simpa only [extChartAt_source] using hcsrc)
    (e z) hreg (hbdd ((extChartAt I p).symm (e z)))
    (fun r hr => interior_subset (hKtar (hrange hr)))
  have heinv : (extChartAt I p).symm (e z) = z := e.left_inv hz.1
  rw [heinv] at hjoin
  have htailbound := htail c ⟨hc.le, hcb.le⟩ b ⟨hb.le, le_rfl⟩
  rw [hlen, abs_of_pos hd] at htailbound
  have hheadInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one S hS.smoothMetric ⟨hS.scalarCont⟩ T 0 c hc.le
    alpha halpha.contMDiffOn (fun s hs => hreg s ⟨hs.1, hs.2.trans hcb.le⟩)
  have htailInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one S hS.smoothMetric ⟨hS.scalarCont⟩ T c b hcb.le
    alpha halpha.contMDiffOn (fun s hs => hreg s ⟨hc.le.trans hs.1, hs.2⟩)
  have hadd := lRegularizedAction_add S T alpha 0 c b hheadInt htailInt
  have hhead : lRegularizedAction S T alpha 0 c ≤ lRegularizedAction S T alpha 0 b + Ca * d := by
    have hneg := neg_le_abs (lRegularizedAction S T alpha c b)
    linarith only [hadd, htailbound, hneg]
  have hsmall : C * d < A - lRegularizedAction S T alpha 0 b := by
    have h := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp hdgap
    nlinarith only [h, hd]
  calc
    lCost S T x z (b ^ 2) ≤ lRegularizedAction S T alpha 0 c +
        lChartAction S T c p (lChartRamp (e (alpha c)) (e z) (sub_nonneg.mpr hcb.le)) := hjoin
    _ ≤ (lRegularizedAction S T alpha 0 b + Ca * d) +
        ((Cg / 2) * (V + 1) ^ 2 + Cs) * d := add_le_add hhead hrampsmall
    _ = lRegularizedAction S T alpha 0 b + C * d := by dsimp only [C]; ring
    _ < A := by linarith only [hsmall]

theorem lCost_lt_event_of_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (K T tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K)
    (x y : M) (alpha : ℝ → M)
    (halpha : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha)
    (hstart : alpha 0 = x) (hend : alpha (Real.sqrt tau) = y)
    (A : ℝ) (hA : lRegularizedAction S T alpha 0 (Real.sqrt tau) < A) :
    ∀ᶠ z in 𝓝 y, lCost S T x z tau < A := by
  let b := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hclock : ∀ s ∈ Icc 0 b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg
    have hs2 : s ^ 2 ≤ tau := by
      calc
        s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb.le).mpr hs.2
        _ = tau := hb2
    constructor <;> linarith only [hs2, sq_nonneg s]
  have hregSq : Icc (T - b ^ 2) T ⊆ D.regular := by
    simpa only [hb2] using hreg
  have hRmSq : ∀ t ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric t) z 4 (S.base.rm04 t z) ≤ K := by
    simpa only [hb2] using hRm
  have h := lCost_lt_event_of_bdd S hS T b hb hclock x y alpha halpha hstart hend
    (fun z => lRegularizedCosts_bdd_rm S hS K T 0 b (by norm_num) hb.le hregSq hRmSq x z) A hA
  simpa only [hb2] using h

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CostEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/MinVector.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem lMinVec_lim_of_bdd
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M)
    {Z : ℕ → TangentSpace I x}
    {Z₀ : TangentSpace I x} {tau : ℝ}
    (hmin : ∀ n, (Z n, tau) ∈ lMinDomain S T x)
    (hZ : Tendsto Z atTop (𝓝 Z₀))
    (hdom : (Z₀, tau) ∈ lExpPosDom S T x)
    (hbdd : ∀ y : M,
      BddBelow {r : ℝ | ∃ alpha : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
          alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
          lRegularizedAction S T alpha 0 (Real.sqrt tau) = r}) :
    (Z₀, tau) ∈ lMinDomain S T x := by
  classical
  obtain ⟨htau, _htau0, hbDom⟩ :=
    (mem_lExpPosDom S T x Z₀ tau).1 hdom
  let b : ℝ := Real.sqrt tau
  let gamma : ℝ → M := lRegularizedCurve S T x Z₀
  let y : M := lExp S T x Z₀ tau
  let q : ℕ → M := fun n ↦ lExp S T x (Z n) tau
  have hb : 0 < b := Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  have hreg : ∀ s ∈ Icc (0 : ℝ) b,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact lExpPosDom_regularity S T x Z₀ hdom hs
  have hExpAt : ContinuousAt
      (fun p : E × ℝ ↦ lExp S T x p.1 p.2) (Z₀, tau) :=
    ((lExp_smoothOn S hS T x) (Z₀, tau) hdom).continuousWithinAt.continuousAt
      ((lExpPosDom_open S hS T x).mem_nhds hdom)
  have hq : Tendsto q atTop (𝓝 y) := by
    exact hExpAt.tendsto.comp
      (hZ.prodMk_nhds tendsto_const_nhds)
  have hactLim : Tendsto
      (fun n ↦ lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b)
      atTop (𝓝 (lRegularizedAction S T gamma 0 b)) := by
    have hpair : Tendsto (fun n ↦ (Z n, b)) atTop (𝓝 (Z₀, b)) :=
      hZ.prodMk_nhds tendsto_const_nhds
    change Tendsto
      ((fun p : E × ℝ ↦
        lRegularizedAction S T (lRegularizedCurve S T x p.1) 0 p.2) ∘
          fun n ↦ (Z n, b)) atTop
        (𝓝 (lRegularizedAction S T (lRegularizedCurve S T x Z₀) 0 b))
    exact (continuousAt_lRegularizedAction_lRegularizedCurve
      (I := I) S hS T x hb hbDom).tendsto.comp hpair
  have hactEq (n : ℕ) :
      lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b =
        lCost S T x (q n) tau := by
    have hn := ((mem_lMinDomain S T x (Z n) tau).1 (hmin n)).2
    calc
      lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b =
          lLength S T (squareRootReparametrization (lRegularizedCurve S T x (Z n))) 0 tau := by
        simpa only [b] using
          (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T
            (lRegularizedCurve S T x (Z n)) tau htau.le).symm
      _ = lCost S T x (q n) tau := by
        rw [show squareRootReparametrization (lRegularizedCurve S T x (Z n)) =
          (fun r ↦ lRegularizedCurve S T x (Z n) (Real.sqrt r)) by rfl]
        simpa only [lExp, q] using hn
  have hmin0 : ∀ delta : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 delta →
      delta 0 = x → delta b = y →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hd0 hdb
    by_contra hnot
    have hlt :
        lRegularizedAction S T delta 0 b < lRegularizedAction S T gamma 0 b :=
      lt_of_not_ge hnot
    let A : ℝ :=
      (lRegularizedAction S T delta 0 b + lRegularizedAction S T gamma 0 b) / 2
    have hdeltaA : lRegularizedAction S T delta 0 b < A := by
      dsimp only [A]
      linarith
    have hnear : ∀ᶠ z in 𝓝 y, lCost S T x z (b ^ 2) < A :=
      lCost_lt_event_of_bdd (I := I) S hS T b hb hreg
        x y delta hdelta hd0 hdb hbdd A hdeltaA
    have hcostEvent :
        ∀ᶠ n in atTop, lCost S T x (q n) tau < A := by
      simpa only [hb2] using hq.eventually hnear
    have hactEvent : ∀ᶠ n in atTop,
        lRegularizedAction S T (lRegularizedCurve S T x (Z n)) 0 b ≤ A := by
      filter_upwards [hcostEvent] with n hn
      rw [hactEq n]
      exact hn.le
    have hle : lRegularizedAction S T gamma 0 b ≤ A :=
      le_of_tendsto hactLim hactEvent
    dsimp only [A] at hle
    linarith
  have hcostsNonempty :
      {r : ℝ | ∃ alpha : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
          alpha 0 = x ∧ alpha b = y ∧
          lRegularizedAction S T alpha 0 b = r}.Nonempty := by
    obtain ⟨rho, hrho, hrhoId, _hrhoDeriv, hrhoRange⟩ :=
      exists_lRegularizedDomain_smoothClamp S T x Z₀ hb hbDom
    let z : E := Z₀
    let alpha : ℝ → M :=
      fun s ↦ lRegularizedCurve S T x Z₀ (rho s)
    have hrhoM : ContMDiff (modelWithCornersSelf ℝ ℝ)
        (modelWithCornersSelf ℝ ℝ) ∞ rho :=
      contMDiff_iff_contDiff.mpr hrho
    have hpair : ContMDiff (modelWithCornersSelf ℝ ℝ)
        ((modelWithCornersSelf ℝ E).prod
          (modelWithCornersSelf ℝ ℝ)) ∞
        (fun s : ℝ ↦ (z, rho s)) :=
      contMDiff_const.prodMk hrhoM
    have halphaInf :
        ContMDiff (modelWithCornersSelf ℝ ℝ) I ∞ alpha := by
      rw [← contMDiffOn_univ]
      change ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞
        ((fun p : E × ℝ ↦ lRegularizedCurve S T x p.1 p.2) ∘
          fun s : ℝ ↦ (z, rho s)) univ
      exact (lRegularizedCurve_smoothOn S hS T x).comp hpair.contMDiffOn
        (fun s _hs ↦ by
          change rho s ∈ lRegularizedDomain S T x Z₀
          exact hrhoRange s)
    have halpha :
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha :=
      halphaInf.of_le (by norm_num)
    have hrho0 : rho 0 = 0 := by
      simpa only [id_eq] using hrhoId ⟨le_rfl, hb.le⟩
    have hrhob : rho b = b := by
      simpa only [id_eq] using hrhoId ⟨hb.le, le_rfl⟩
    refine ⟨lRegularizedAction S T alpha 0 b, alpha, halpha, ?_, ?_, rfl⟩
    · simp only [alpha, hrho0, lRegularizedCurve_zero]
    · change lRegularizedCurve S T x Z₀ (rho b) =
        lRegularizedCurve S T x Z₀ b
      rw [hrhob]
  have hcostGe :
      lRegularizedAction S T gamma 0 b ≤ lRegularizedCostC1 S T 0 b x y := by
    unfold lRegularizedCostC1
    apply le_csInf hcostsNonempty
    rintro r ⟨delta, hdelta, hd0, hdb, rfl⟩
    exact hmin0 delta hdelta hd0 hdb
  have hcostLe :
      lCost S T x y tau ≤ lRegularizedAction S T gamma 0 b := by
    have hle :=
      lCost_le_ray_bdd (I := I) S hS T x Z₀ b hb hbDom (hbdd y)
    change lCost S T x y (b ^ 2) ≤
      lRegularizedAction S T gamma 0 b at hle
    simpa only [hb2] using hle
  have hcostEq :
      lRegularizedAction S T gamma 0 b = lCost S T x y tau := by
    apply le_antisymm
    · rw [lCost_eq_regularity (I := I) S T x y tau htau.le]
      exact hcostGe
    · exact hcostLe
  apply (mem_lMinDomain S T x Z₀ tau).2
  refine ⟨hdom, ?_⟩
  calc
    lLength S T (fun r : ℝ ↦ lExp S T x Z₀ r) 0 tau =
        lRegularizedAction S T gamma 0 b := by
      change lLength S T (squareRootReparametrization gamma) 0 tau =
        lRegularizedAction S T gamma 0 (Real.sqrt tau)
      exact lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T gamma tau htau.le
    _ = lCost S T x (lExp S T x Z₀ tau) tau := hcostEq

theorem measurableSet_lMinDomain_slice_of_bdd
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M) (tau : ℝ)
    (hbdd : ∀ y : M,
      BddBelow {r : ℝ | ∃ alpha : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 alpha ∧
          alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
          lRegularizedAction S T alpha 0 (Real.sqrt tau) = r}) :
    @MeasurableSet E (borel E)
      {Z : E | (Z, tau) ∈ lMinDomain S T x} := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let U : Set E := {Z : E | (Z, tau) ∈ lExpPosDom S T x}
  let A : Set U := {Z : U | ((Z : E), tau) ∈ lMinDomain S T x}
  have hU : IsOpen U := by
    change IsOpen
      ((fun Z : E ↦ (Z, tau)) ⁻¹' lExpPosDom S T x)
    exact (lExpPosDom_open S hS T x).preimage
      (continuous_id.prodMk continuous_const)
  have hA : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro Z Z₀ hmin hZ
    have hZval : Tendsto (fun n ↦ (Z n : E)) atTop
        (𝓝 (Z₀ : E)) :=
      (continuous_subtype_val.tendsto Z₀).comp hZ
    have hdom : ((Z₀ : E), tau) ∈ lExpPosDom S T x :=
      Z₀.property
    have hminVal :
        ∀ n, ((Z n : E), tau) ∈ lMinDomain S T x := by
      intro n
      exact hmin n
    change ((Z₀ : E), tau) ∈ lMinDomain S T x
    exact lMinVec_lim_of_bdd (I := I) S hS T x
      (Z := fun n ↦ (Z n : E)) (Z₀ := (Z₀ : E))
      hminVal hZval hdom hbdd
  have himage :
      (Subtype.val : U → E) '' A =
        {Z : E | (Z, tau) ∈ lMinDomain S T x} := by
    ext Z
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact hW
    · intro hZ
      have hZU : Z ∈ U :=
        ((mem_lMinDomain S T x Z tau).1 hZ).1
      refine ⟨⟨Z, hZU⟩, ?_, rfl⟩
      exact hZ
  rw [← himage]
  exact
    (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
      hA.measurableSet

theorem measurableSet_lMinDomain_slice_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M)
    (hRm : ∀ tau : ℝ, 0 < tau →
      Icc (T - tau) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - tau) T, ∀ z : M,
        normSq0S (I := I) (S.base.metric t) z 4
          (S.base.rm04 t z) ≤ K) :
    ∀ tau : ℝ, @MeasurableSet E (borel E)
      {Z : E | (Z, tau) ∈ lMinDomain S T x} := by
  intro tau
  classical
  by_cases hexp : ∃ Z : E, (Z, tau) ∈ lExpPosDom S T x
  · obtain ⟨Z, hdom⟩ := hexp
    have htau : 0 < tau :=
      ((mem_lExpPosDom S T x Z tau).1 hdom).1
    have hreg : Icc (T - tau) T ⊆ D.regular := by
      intro t ht
      have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
      have hle : T - t ≤ tau := by
        linarith [ht.1]
      have hsqrt : Real.sqrt (T - t) ∈
          Icc (0 : ℝ) (Real.sqrt tau) :=
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle⟩
      have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
      have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
        rw [Real.sq_sqrt hnonneg]
        ring
      simpa only [heq] using hclock
    obtain ⟨K, hK⟩ := hRm tau htau hreg
    apply measurableSet_lMinDomain_slice_of_bdd (I := I) S hS T x tau
    intro y
    exact lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt tau)
      le_rfl (Real.sqrt_nonneg tau)
      (by simpa only [Real.sq_sqrt htau.le] using hreg)
      (by simpa only [Real.sq_sqrt htau.le] using hK)
      x y
  · have hempty :
        {Z : E | (Z, tau) ∈ lMinDomain S T x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro Z hZ
      exact hexp ⟨Z, ((mem_lMinDomain S T x Z tau).1 hZ).1⟩
    rw [hempty]
    exact @MeasurableSet.empty E (borel E)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/MinVector.lean ======
