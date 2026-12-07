-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Metric/UniformUpperBound.lean, DifferentialGeometry/Geometry/Operator/Family/Gram/Convergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/GramConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.LowerAllUpperIndices
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Analysis.Integration.Measure.Riemannian.Invariance
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence
import Submission.DG.Geometry.Operator.Family.Gram.Basic
import Submission.DG.Topology.UniformConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Metric/UniformUpperBound.lean ======
section

open DifferentialGeometry.TensorMetric
  (modelInnerAt)


noncomputable section


open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [InnerProductSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
private lemma achart_eq_of_chartAt_eq {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀) :
    achart H b = achart H b₀ := by
  apply Subtype.ext
  exact h_chart

omit [Module.Finite ℝ E] [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartJinv_eq_id_of_chartAt_eq
    {b b₀ : M} (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) :
    chartTrivializationLinearMapSymm (I := I) (M := M) b₀ b = (1 : E →L[ℝ] E) := by
  unfold chartTrivializationLinearMapSymm
  rw [TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := I)
    (b₀ := b₀) (b := b) hb]
  rw [achart_eq_of_chartAt_eq (H := H) (M := M) h_chart]
  ext v
  apply (tangentBundleCore I M).coordChange_self (achart H b₀) b
  rw [tangentBundleCore_baseSet, coe_achart]
  exact hb

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma g_inner_eq_chartGramBilin_of_chartAt_eq
    (g : SmoothRiemannianMetric I M) {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) (v : E) :
    modelInnerAt (I := I) (M := M) g b v v =
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g b₀ b v v]
  rw [chartJinv_eq_id_of_chartAt_eq (I := I) (M := M) h_chart hb]
  rfl

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_continuousOn_chartSource
    (g : SmoothRiemannianMetric I M) (b₀ : M) :
    ContinuousOn (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b)
      (chartAt H b₀).source := by
  classical
  let hAdd : AddGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let hTop : IsTopologicalAddGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ContinuousAdd (E →L[ℝ] E →L[ℝ] ℝ) :=
    @IsTopologicalAddGroup.toContinuousAdd _ _ hAdd hTop
  have h_eq : ∀ b : M,
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b =
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g b₀ b j k •
              (DifferentialGeometry.Tensor.Coordinates.chartCoordCLM E j).smulRight (DifferentialGeometry.Tensor.Coordinates.chartCoordCLM E k) := by
    intro b; rfl
  refine ContinuousOn.congr ?_ (fun b _ => (h_eq b).symm)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  have h_entry : ContinuousOn (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g b₀ b j k)
      (chartAt H b₀).source := by
    have hsmooth := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g b₀ j k
    have h_set_eq : ((trivializationAt E (TangentSpace I) b₀).baseSet
        : Set M) = (chartAt H b₀).source :=
      trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M) b₀
    rw [h_set_eq] at hsmooth
    exact hsmooth.continuousOn
  exact h_entry.smul continuousOn_const

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_norm_continuousOn
    (g : SmoothRiemannianMetric I M) (b₀ : M) :
    ContinuousOn (fun b : M => ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖)
      (chartAt H b₀).source := by
  let hNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let hSemiComm : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    @NormedAddCommGroup.toSeminormedAddCommGroup _ hNorm
  let _ : SeminormedAddGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    @SeminormedAddCommGroup.toSeminormedAddGroup _ hSemiComm
  exact continuous_norm.comp_continuousOn
    (chartGramBilin_continuousOn_chartSource (I := I) (M := M) g b₀)

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma g_inner_le_chartGramBilin_norm_sq
    (g : SmoothRiemannianMetric I M) {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) (v : E) :
    modelInnerAt (I := I) (M := M) g b v v ≤
      ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ ^ 2 := by
  have h_eq : modelInnerAt (I := I) (M := M) g b v v =
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v :=
    g_inner_eq_chartGramBilin_of_chartAt_eq (I := I) (M := M) g h_chart hb v
  rw [h_eq]
  have h_abs_le :
      |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v| ≤
        ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ * ‖v‖ := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b).le_opNorm₂ v v
    simpa [Real.norm_eq_abs] using h
  calc DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v
      ≤ |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v| := le_abs_self _
    _ ≤ ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ * ‖v‖ := h_abs_le
    _ = ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ ^ 2 := by ring

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma exists_norm_bound_on_compact_subset_of_chartSource
    (g : SmoothRiemannianMetric I M) (b₀ : M)
    {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (chartAt H b₀).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ K,
      ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ ≤ C := by
  by_cases h_empty : K = ∅
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    rw [h_empty] at hb
    exact absurd hb (Set.notMem_empty _)
  have h_cont : ContinuousOn
      (fun b : M => ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖) K :=
    (chartGramBilin_norm_continuousOn (I := I) (M := M) g b₀).mono hKsub
  have h_bdd : BddAbove
      ((fun b : M => ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖) '' K) :=
    hK.bddAbove_image h_cont
  rcases h_bdd with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro b hb
  have h1 : ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ ≤ C :=
    hC ⟨b, hb, rfl⟩
  exact h1.trans (le_max_left _ _)

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_self_nonneg
    (g : SmoothRiemannianMetric I M) (α b : M) (v : E) :
    0 ≤ DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g α b v v]
  exact metric_inner_self_nonneg (I := I) (M := M) g b
    (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_self_le_norm_sq
    (g : SmoothRiemannianMetric I M) (α b : M) (v : E) :
    DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v ≤
      ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ ^ 2 := by
  have h_abs_le :
      |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v| ≤
        ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ * ‖v‖ := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b).le_opNorm₂ v v
    simpa [Real.norm_eq_abs] using h
  calc DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v
      ≤ |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v| := le_abs_self _
    _ ≤ ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ * ‖v‖ := h_abs_le
    _ = ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ ^ 2 := by ring

omit [InnerProductSpace ℝ E] [T2Space M] in
theorem g_inner_sqrt_uniform_upper_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_base : Set M} (hK_base : IsCompact K_base)
    (hK_sub : K_base ⊆ (chartAt H α).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ K_base, ∀ v : E,
      Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v) ≤ K * ‖v‖ := by
  classical
  obtain ⟨C, hC_nn, h_norm_bound⟩ :=
    exists_norm_bound_on_compact_subset_of_chartSource
      (I := I) (M := M) g α hK_base hK_sub
  refine ⟨Real.sqrt C + 1, ?_, ?_⟩
  · have h_sqrt_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    linarith
  intro b hb v
  have h_norm_le : ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ ≤ C :=
    h_norm_bound b hb
  have h_norm_sq_nn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have h_sq_bound :
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v ≤ C * ‖v‖ ^ 2 := by
    refine (chartGramBilin_self_le_norm_sq (I := I) (M := M) g α b v).trans ?_
    exact mul_le_mul_of_nonneg_right h_norm_le h_norm_sq_nn
  have h_norm_nn : 0 ≤ ‖v‖ := norm_nonneg _
  have h_sqrt_le :
      Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v) ≤
        Real.sqrt (C * ‖v‖ ^ 2) :=
    Real.sqrt_le_sqrt h_sq_bound
  have h_sqrt_prod : Real.sqrt (C * ‖v‖ ^ 2) = Real.sqrt C * ‖v‖ := by
    rw [Real.sqrt_mul hC_nn, Real.sqrt_sq h_norm_nn]
  rw [h_sqrt_prod] at h_sqrt_le
  have h_step : Real.sqrt C * ‖v‖ ≤ (Real.sqrt C + 1) * ‖v‖ := by
    have h_sqrt_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    nlinarith [h_norm_nn]
  linarith

omit [InnerProductSpace ℝ E] [T2Space M] in
theorem g_inner_chartJinv_sqrt_uniform_upper_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_base : Set M} (hK_base : IsCompact K_base)
    (hK_sub : K_base ⊆ (chartAt H α).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ K_base, ∀ v : E,
      Real.sqrt (modelInnerAt (I := I) (M := M) g b
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)) ≤ K * ‖v‖ := by
  obtain ⟨K, hK_pos, h⟩ :=
    g_inner_sqrt_uniform_upper_bound_on_compact
      (I := I) (M := M) g α hK_base hK_sub
  refine ⟨K, hK_pos, ?_⟩
  intro b hb v
  rw [← DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g α b v v]
  exact h b hb v

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Metric/UniformUpperBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Family/Gram/Convergence.lean ======
section


noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open Analysis.Parabolic.TensorSpectral CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M]

theorem exists_norm_chartGramOp_sub_le
    (R : SmoothRiemannianMetric I M) (alpha : M)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ (extChartAt I alpha).target) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ {D D' : RealTimeInterval}
        (G : MetricConnectionFamilyOn (I := I) (M := M) D)
        (G' : MetricConnectionFamilyOn (I := I) (M := M) D')
        (p : Real × E), p.2 ∈ K →
      ‖chartGramOp (I := I) G alpha p - chartGramOp (I := I) G' alpha p‖ ≤
        C * metricDerivNorm (I := I) 0 (G.metric p.1) (G'.metric p.1) R
          ((extChartAt I alpha).symm p.2) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hKtgt : K ⊆ (extChartAt I alpha).target := hKchart
  have hKbase : IsCompact ((extChartAt I alpha).symm '' K) :=
    hKc.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) alpha).mono hKtgt)
  have hKsrc : (extChartAt I alpha).symm '' K ⊆ (chartAt H alpha).source := by
    rintro x ⟨z, hz, rfl⟩
    have hx := (extChartAt I alpha).map_target (hKtgt hz)
    simpa only [extChartAt_source] using hx
  obtain ⟨A, hA, hAbound⟩ :=
    g_inner_chartJinv_sqrt_uniform_upper_bound_on_compact
      (I := I) (M := M) R alpha hKbase hKsrc
  refine ⟨A ^ 2, sq_nonneg A, ?_⟩
  intro D D' G G' p hp
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le
  · exact mul_nonneg (sq_nonneg A) (Real.sqrt_nonneg _)
  intro v w hv hw
  simp only [RCLike.re_to_real, sub_apply, inner_sub_left,
    chartGramOp_inner]
  let x := (extChartAt I alpha).symm p.2
  let J := Tensor.Tensor0SRiemannian.chartTrivializationLinearMapSymm
    (I := I) (M := M) alpha x
  have hdiff := metricDifference_abs_le (I := I)
    (G.metric p.1) (G'.metric p.1) R x (J v) (J w)
  have hx : x ∈ (extChartAt I alpha).symm '' K := ⟨p.2, hp, rfl⟩
  have hvR := hAbound x hx v
  have hwR := hAbound x hx w
  change Real.sqrt (R.inner x (J v) (J v)) ≤ A * ‖v‖ at hvR
  change Real.sqrt (R.inner x (J w) (J w)) ≤ A * ‖w‖ at hwR
  have hd0 : 0 ≤ metricDerivNorm (I := I) 0
      (G.metric p.1) (G'.metric p.1) R x := Real.sqrt_nonneg _
  have hw0 : 0 ≤ Real.sqrt (R.inner x (J w) (J w)) := Real.sqrt_nonneg _
  calc
    (G.metric p.1).inner x (J v) (J w) - (G'.metric p.1).inner x (J v) (J w)
        ≤ |(G.metric p.1).inner x (J v) (J w) -
            (G'.metric p.1).inner x (J v) (J w)| := le_abs_self _
    _ ≤ metricDerivNorm (I := I) 0 (G.metric p.1) (G'.metric p.1) R x *
          Real.sqrt (R.inner x (J v) (J v)) *
          Real.sqrt (R.inner x (J w) (J w)) := hdiff
    _ ≤ A ^ 2 * metricDerivNorm (I := I) 0
          (G.metric p.1) (G'.metric p.1) R x := by
      rw [hv, mul_one] at hvR
      rw [hw, mul_one] at hwR
      calc
        _ ≤ metricDerivNorm (I := I) 0 (G.metric p.1) (G'.metric p.1) R x * A * A :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvR hd0) hwR hw0 (mul_nonneg hd0 hA.le)
        _ = _ := by ring

theorem tendstoUniformlyOn_chartGramOp
    {ι : Type*} {l : Filter ι} {D D' : RealTimeInterval}
    (G : ι → MetricConnectionFamilyOn (I := I) (M := M) D)
    (G' : MetricConnectionFamilyOn (I := I) (M := M) D')
    (R : SmoothRiemannianMetric I M) (alpha : M)
    {T : Set ℝ} {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ (extChartAt I alpha).target)
    (hconv : TendstoUniformlyOn
      (fun i (p : ℝ × E) => metricDerivNorm (I := I) 0
        ((G i).metric p.1) (G'.metric p.1) R ((extChartAt I alpha).symm p.2))
      (fun _ => 0) l (T ×ˢ K)) :
    TendstoUniformlyOn (fun i => chartGramOp (I := I) (G i) alpha)
      (chartGramOp (I := I) G' alpha) l (T ×ˢ K) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_chartGramOp_sub_le R alpha hKc hKchart
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  have hden : 0 < C + 1 := by linarith
  have hδ : 0 < ε / (C + 1) := div_pos hε hden
  filter_upwards [hconv (ε / (C + 1)) hδ] with i hi
  intro p hp
  have hnorm : 0 ≤ metricDerivNorm (I := I) 0
      ((G i).metric p.1) (G'.metric p.1) R ((extChartAt I alpha).symm p.2) :=
    Real.sqrt_nonneg _
  have hsmall : metricDerivNorm (I := I) 0
      ((G i).metric p.1) (G'.metric p.1) R ((extChartAt I alpha).symm p.2) <
      ε / (C + 1) := by
    simpa only [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnorm]
      using hi p hp
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ C * metricDerivNorm (I := I) 0
        ((G i).metric p.1) (G'.metric p.1) R ((extChartAt I alpha).symm p.2) :=
      hbound (G i) G' p hp.2
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsmall.le hC
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) hδ
    _ = ε := mul_div_cancel₀ ε hden.ne'

theorem tendstoUniformly_chartGramOp
    {ι Q : Type*} {l : Filter ι} {D D' : RealTimeInterval}
    (G : ι → MetricConnectionFamilyOn (I := I) (M := M) D)
    (G' : MetricConnectionFamilyOn (I := I) (M := M) D')
    (R : SmoothRiemannianMetric I M) (alpha : M)
    {T : Set ℝ} {K : Set E} (hTc : IsCompact T) (hKc : IsCompact K)
    (hKchart : K ⊆ (extChartAt I alpha).target)
    (hG' : ContinuousOn (chartGramOp (I := I) G' alpha) (T ×ˢ K))
    (hconv : TendstoUniformlyOn
      (fun i (p : ℝ × E) => metricDerivNorm (I := I) 0
        ((G i).metric p.1) (G'.metric p.1) R ((extChartAt I alpha).symm p.2))
      (fun _ => 0) l (T ×ˢ K))
    {tau : Q → ℝ} {u : ι → Q → E} {v : Q → E}
    (htau : ∀ q, tau q ∈ T) (huK : ∀ᶠ i in l, ∀ q, u i q ∈ K)
    (hvK : ∀ q, v q ∈ K) (hu : TendstoUniformly u v l) :
    TendstoUniformly
      (fun i q => chartGramOp (I := I) (G i) alpha (tau q, u i q))
      (fun q => chartGramOp (I := I) G' alpha (tau q, v q)) l := by
  have htauSelf : TendstoUniformly (fun _ : ι => tau) tau l := by
    rw [tendstoUniformly_iff_tendsto]
    exact tendsto_diag_uniformity (tau ∘ Prod.snd) (l ×ˢ ⊤)
  have hpair : TendstoUniformly
      (fun i q => (tau q, u i q)) (fun q => (tau q, v q)) l :=
    fun U hU => ((htauSelf.prodMk hu) U hU).diag_of_prod
  apply (tendstoUniformlyOn_chartGramOp G G' R alpha hKc hKchart hconv).comp_tendstoUniformly
    ((hTc.prod hKc).uniformContinuousOn_of_continuous hG') hpair
  · filter_upwards [huK] with i hi
    exact fun q => ⟨htau q, hi q⟩
  · exact fun q => ⟨htau q, hvK q⟩

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Family/Gram/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/GramConvergence.lean ======
section


noncomputable section

open Set Filter Bundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

open Geometry.Curvature Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
variable {P : PointedRiemannianManifold.{u, uE, uH} (I := I)}
variable {subseq : ℕ → ℕ}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

theorem continuousOn_chartGramOp_gSeqExt [I.Boundaryless]
    (R : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      let : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (k : ℕ) (alpha : P.M) {K : Set E}
    (hKchart : let : TopologicalSpace P.M := P.topology
      let : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) :
    let : TopologicalSpace P.M := P.topology
    let : ChartedSpace H P.M := P.charted
    let : T2Space P.M := P.t2
    let : IsManifold I ∞ P.M := P.smooth
    let : SigmaCompactSpace P.M := P.sigmaCompact
    ContinuousOn
      (chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M)
          (fun t ↦ gSeqExt (I := I) Φ R bf hsrc htgt k t)).restrict X.D)
        alpha)
      (X.D.carrier ×ˢ K) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let G : MetricConnectionFamilyOn (I := I) (M := P.M) X.D :=
    (lcMetricFamily (I := I) (M := P.M)
      (fun t ↦ gSeqExt (I := I) Φ R bf hsrc htgt k t)).restrict X.D
  have hKtgt : K ⊆ (extChartAt I alpha).target := hKchart
  have hpair : ContinuousOn
      (fun p : ℝ × E ↦ (p.1, (extChartAt I alpha).symm p.2))
      (X.D.carrier ×ˢ K) := by
    exact continuousOn_fst.prodMk
      (((continuousOn_extChartAt_symm (I := I) alpha).mono hKtgt).comp
        continuousOn_snd (fun p hp ↦ hp.2))
  have hpairMem : MapsTo
      (fun p : ℝ × E ↦ (p.1, (extChartAt I alpha).symm p.2))
      (X.D.carrier ×ˢ K)
      (X.D.carrier ×ˢ
        (trivializationAt E (TangentSpace I) alpha).baseSet) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have hsrc' := (extChartAt I alpha).map_target (hKtgt hp.2)
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hsrc'
  have hentry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E ↦
          chartGramOnE (I := I) (G.metric p.1) alpha i j p.2)
        (X.D.carrier ×ˢ K) := by
    intro i j
    simpa only [G, MetricConnectionFamily.restrict_metric, lcMetricFamily,
      chartGramOnE_def, Function.comp_def] using
      (gSeqExt_gram_cont (I := I) Φ R bf hsrc htgt k alpha i j).comp
        hpair hpairMem
  exact continuousOn_chartGramOp G alpha hentry

theorem FlowMetricConvergenceData.tendstoUniformlyOn_chartGramOp
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt beta psi)
    (alpha : P.M) {K : Set E}
    (hKchart : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) (hKc : IsCompact K) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformlyOn (fun k => chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M)
          (fun t => gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t)).restrict X.D) alpha)
      (chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D) alpha) atTop (Icc beta psi ×ˢ K) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let GSeq : ℕ → MetricConnectionFamilyOn (I := I) (M := P.M) X.D := fun k =>
    (lcMetricFamily (I := I) (M := P.M)
      (fun t => gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t)).restrict X.D
  let GInf : MetricConnectionFamilyOn (I := I) (M := P.M) X.D :=
    (lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D
  apply Geometry.Curvature.tendstoUniformlyOn_chartGramOp GSeq GInf R alpha hKc hKchart
  have hKbase : IsCompact ((extChartAt I alpha).symm '' K) :=
    hKc.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) alpha).mono hKchart)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := co.convergencePt _ hKbase 0 ε hε
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro p hp
  have h := hk₀ k hk p.1 hp.1 0 le_rfl ((extChartAt I alpha).symm p.2) ⟨p.2, hp.2, rfl⟩
  have hn : 0 ≤ metricDerivNorm 0
      (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) p.1)
      (co.gInf p.1) R ((extChartAt I alpha).symm p.2) := Real.sqrt_nonneg _
  simpa only [GSeq, GInf, MetricConnectionFamily.restrict_metric, lcMetricFamily,
    Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using h

theorem FlowMetricConvergenceData.continuousOn_chartGramOp [I.Boundaryless]
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt beta psi)
    (alpha : P.M) {K : Set E}
    (hKchart : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) (hKc : IsCompact K) (hcarrier : Icc beta psi ⊆ X.D.carrier) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ContinuousOn (chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D) alpha) (Icc beta psi ×ˢ K) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  apply (co.tendstoUniformlyOn_chartGramOp Φ R bf hsrc htgt beta psi alpha hKchart hKc).continuousOn
  apply (Eventually.of_forall fun k => ?_).frequently
  exact (continuousOn_chartGramOp_gSeqExt Φ R bf hsrc htgt (co.φ k) alpha hKchart).mono
    (prod_mono_left hcarrier)

theorem FlowMetricConvergenceData.tendstoUniformly_chartGramOp
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt beta psi)
    (alpha : P.M) {K : Set E}
    (hKchart : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      K ⊆ (extChartAt I alpha).target) (hKc : IsCompact K)
    (hcont : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : T2Space P.M := P.t2
      letI : IsManifold I ∞ P.M := P.smooth
      letI : SigmaCompactSpace P.M := P.sigmaCompact
      ContinuousOn (chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D) alpha) (Icc beta psi ×ˢ K))
    {Q : Type*} {tau : Q → ℝ} {u : ℕ → Q → E} {uLim : Q → E}
    (htau : ∀ q, tau q ∈ Icc beta psi)
    (huK : ∀ᶠ k in atTop, ∀ q, u k q ∈ K)
    (hlimK : ∀ q, uLim q ∈ K) (hu : TendstoUniformly u uLim atTop) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformly (fun k q => chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M)
          (fun t => gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t)).restrict X.D) alpha (tau q, u k q))
      (fun q => chartGramOp (I := I)
        ((lcMetricFamily (I := I) (M := P.M) co.gInf).restrict X.D) alpha (tau q, uLim q)) atTop := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have hfixed := co.tendstoUniformlyOn_chartGramOp Φ R bf hsrc htgt beta psi alpha hKchart hKc
  have htauSelf : TendstoUniformly (fun _ : ℕ => tau) tau atTop := by
    rw [tendstoUniformly_iff_tendsto]
    exact tendsto_diag_uniformity (tau ∘ Prod.snd) (atTop ×ˢ ⊤)
  have hpair : TendstoUniformly
      (fun k q => (tau q, u k q)) (fun q => (tau q, uLim q)) atTop :=
    fun U hU => ((htauSelf.prodMk hu) U hU).diag_of_prod
  apply hfixed.comp_tendstoUniformly
    ((isCompact_Icc.prod hKc).uniformContinuousOn_of_continuous hcont) hpair
  · filter_upwards [huK] with k hk
    exact fun q => ⟨htau q, hk q⟩
  · exact fun q => ⟨htau q, hlimK q⟩

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/GramConvergence.lean ======
