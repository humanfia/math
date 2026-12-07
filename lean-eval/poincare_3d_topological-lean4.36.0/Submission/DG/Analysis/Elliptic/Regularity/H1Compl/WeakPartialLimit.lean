-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientChartBridge.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientLipschitz.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientLipschitzBound.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/WeakPartialLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.H1ComplFromDom
import Submission.DG.Analysis.Elliptic.Regularity.H1Compl.ToLpChartBridge
import Submission.DG.Analysis.Sobolev.Chart.Defs
import Submission.DG.Geometry.Operator.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.Basic
import Submission.DG.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Normed.Operator.Extend
import Submission.DG.Analysis.Elliptic.Regularity.LaplacianDomain.L2

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientChartBridge.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace H1ComplGradientChartBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def chartPushedPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) (v : SmoothScalar g) : EuclN → ℝ :=
  fun y =>
    (fderiv ℝ (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α v.toFun) y)
      (EuclideanSpace.single j 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma chartPushedPartial_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) (v : SmoothScalar g) (y : EuclN) :
    chartPushedPartial (I := I) (M := M) g α j v y =
      (fderiv ℝ (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α v.toFun) y)
        (EuclideanSpace.single j 1) := rfl

noncomputable def chartPushedPartialLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) (v : SmoothScalar g)
    (h : MemLp (chartPushedPartial (I := I) (M := M) g α j v) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :=
  h.toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma norm_chartPushedPartialLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) (v : SmoothScalar g)
    (h : MemLp (chartPushedPartial (I := I) (M := M) g α j v) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) :
    ‖chartPushedPartialLp (I := I) (M := M) g α j v h‖ =
      ENNReal.toReal (eLpNorm (chartPushedPartial (I := I) (M := M) g α j v) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M)
            α))) := by
  unfold chartPushedPartialLp
  exact MeasureTheory.Lp.norm_toLp _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma eLpNorm_chartPushedPartial_eq_ofReal_norm
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) (v : SmoothScalar g)
    (h : MemLp (chartPushedPartial (I := I) (M := M) g α j v) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) :
    eLpNorm (chartPushedPartial (I := I) (M := M) g α j v) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) =
      ENNReal.ofReal ‖chartPushedPartialLp (I := I) (M := M) g α j v h‖ := by
  rw [norm_chartPushedPartialLp (I := I) (M := M) g α j v h]
  rw [ENNReal.ofReal_toReal]
  exact h.ne

omit [NeZero (Module.finrank ℝ E)] in
theorem cauchy_in_Lp_of_h1Compl_cauchy_with_extension
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : SmoothScalar g →L[ℝ] Lp ℝ 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
    {v : ℕ → SmoothScalar g}
    (h_cauchy_h1 : Cauchy (atTop.map fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n))) :
    Cauchy (atTop.map fun n => T (v n)) := by
  classical
  have h_inducing : IsUniformInducing (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g) := by
    rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
        ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
        UniformSpace.Completion.coe_toComplL]
    exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalar g)
  have h_cauchy_smooth : Cauchy (atTop.map v) := by
    rw [(h_inducing.cauchy_map_iff).symm]
    exact h_cauchy_h1
  have hT_uc : UniformContinuous T := T.uniformContinuous
  exact h_cauchy_smooth.map hT_uc

omit [NeZero (Module.finrank ℝ E)] in
theorem cauchy_in_Lp_of_chartPushed_partial_smoothApprox_with_extension
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : SmoothScalar g →L[ℝ] Lp ℝ 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
    {u_h : H1Compl g}
    {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n)) atTop (𝓝 u_h)) :
    ∃ g_j_α : Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)),
      Tendsto (fun n => ‖T (v n) - g_j_α‖) atTop (𝓝 0) := by
  classical
  have h_cauchy_h1 : Cauchy (atTop.map fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n)) := h_tendsto.cauchy_map
  have h_lp_cauchy : Cauchy (atTop.map fun n => T (v n)) :=
    cauchy_in_Lp_of_h1Compl_cauchy_with_extension (I := I) (M := M) g α T h_cauchy_h1
  have h_seq_cauchy : CauchySeq (fun n => T (v n)) := h_lp_cauchy
  obtain ⟨g_j_α, h_tendsto_lim⟩ := cauchySeq_tendsto_of_complete h_seq_cauchy
  refine ⟨g_j_α, ?_⟩
  have h_dist : Tendsto (fun n => dist (T (v n)) g_j_α) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h_tendsto_lim
  have h_funext : (fun n => dist (T (v n)) g_j_α) =
      (fun n => ‖T (v n) - g_j_α‖) := by
    funext n; exact dist_eq_norm _ _
  rw [h_funext] at h_dist
  exact h_dist

omit [NeZero (Module.finrank ℝ E)] in
theorem cauchy_eLpNorm_diff_chartPushedPartial_with_extension
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (T : SmoothScalar g →L[ℝ] Lp ℝ 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
    (h_T_partial_normEq : ∀ v w : SmoothScalar g,
      ‖T v - T w‖ = ENNReal.toReal (eLpNorm
        (fun y => chartPushedPartial (I := I) (M := M) g α j v y -
          chartPushedPartial (I := I) (M := M) g α j w y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))))
    (h_partial_diff_memLp : ∀ v w : SmoothScalar g,
      MemLp (fun y => chartPushedPartial (I := I) (M := M) g α j v y -
          chartPushedPartial (I := I) (M := M) g α j w y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)))
    {v : ℕ → SmoothScalar g}
    (h_cauchy_h1 : Cauchy (atTop.map fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n))) :
    ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
          chartPushedPartial (I := I) (M := M) g α j (v m) y) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        < ε := by
  classical
  intro ε hε_pos hε_top
  have h_lp_cauchy : Cauchy (atTop.map fun n => T (v n)) :=
    cauchy_in_Lp_of_h1Compl_cauchy_with_extension (I := I) (M := M) g α T h_cauchy_h1
  have h_seq_cauchy : CauchySeq (fun n => T (v n)) := h_lp_cauchy
  have hε_real_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε_pos) hε_top
  rw [Metric.cauchySeq_iff] at h_seq_cauchy
  obtain ⟨N, hN⟩ := h_seq_cauchy ε.toReal hε_real_pos
  refine ⟨N, fun n m hn hm => ?_⟩
  have h_dist : dist (T (v n)) (T (v m)) < ε.toReal := hN n hn m hm
  have h_norm : ‖T (v n) - T (v m)‖ < ε.toReal := by
    rw [← dist_eq_norm]; exact h_dist
  rw [h_T_partial_normEq] at h_norm
  have hLeR : eLpNorm
      (fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
        chartPushedPartial (I := I) (M := M) g α j (v m) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) =
    ENNReal.ofReal (ENNReal.toReal (eLpNorm
      (fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
        chartPushedPartial (I := I) (M := M) g α j (v m) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)))) :=
    (ENNReal.ofReal_toReal (h_partial_diff_memLp (v n) (v m)).ne).symm
  rw [hLeR]
  have hε_eq : ε = ENNReal.ofReal ε.toReal := (ENNReal.ofReal_toReal hε_top).symm
  rw [hε_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hε_real_pos).mpr h_norm

end H1ComplGradientChartBridge
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientChartBridge.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientLipschitz.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace H1ComplGradientLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def smoothChartExt (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) : EuclN → ℝ := by
  classical
  exact fun y =>
    if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma smoothChartExt_apply_of_mem_target
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target) :
    smoothChartExt (I := I) (M := M) g α v y =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = _
  rw [ite_eq_left hy]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma smoothChartExt_apply_of_notMem_target
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target) :
    smoothChartExt (I := I) (M := M) g α v y = 0 := by
  classical
  change (if (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target then
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0) = 0
  rw [ite_eq_right hy]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_eq_chartPushed_on_target
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    smoothChartExt (I := I) (M := M) g α v y =
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α v.toFun y := by
  classical
  have h_toE_symm_in : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rcases hy with ⟨z, hz_target, hzy⟩
    have h_eq : (toEuclidean (E := E)).symm y = z := by
      rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [h_eq]; exact hz_target
  rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v h_toE_symm_in]
  unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_smooth
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x :=
  ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff).mul v.smooth

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_support_in_chartSource
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    tsupport (fun x : M =>
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x) ⊆
      (chartAt H α).source := by
  have h1 : tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x) ⊆
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
    apply tsupport_mul_subset_left
  exact h1.trans
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma contDiffOn_extFormula
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    ContDiffOn ℝ ∞
        (fun y : EuclN =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set f : M → ℝ := fun x : M =>
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x with hf_def
  have hf_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
    smoothChartExt_smooth (I := I) (M := M) g α v
  have hscalar : ContDiffOn ℝ ∞
      (fun y : E => f ((extChartAt I α).symm y))
      (extChartAt I α).target := scalarOnE_contDiffOn (I := I) α hf_smooth
  have htoEuc_symm_smooth : ContDiff ℝ ∞ ((toEuclidean (E := E)).symm) :=
    ContinuousLinearEquiv.contDiff _
  have hmaps : Set.MapsTo ((toEuclidean (E := E)).symm)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
      (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hzy⟩
    have h_eq : (toEuclidean (E := E)).symm y = z := by
      rw [← hzy]; exact (toEuclidean (E := E)).symm_apply_apply z
    rw [h_eq]; exact hz_target
  exact hscalar.comp htoEuc_symm_smooth.contDiffOn hmaps

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothChartExt_contDiffAt_of_mem_target
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    ContDiffAt ℝ ∞ (smoothChartExt (I := I) (M := M) g α v) y := by
  classical
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hContDiffOn := contDiffOn_extFormula (I := I) (M := M) g α v
  have hContDiffAt_formula : ContDiffAt ℝ ∞
      (fun y : EuclN =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) y := by
    have hwithin : ContDiffWithinAt ℝ ∞
        (fun y : EuclN =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
        y := hContDiffOn y hy
    exact hwithin.contDiffAt (hOpen.mem_nhds hy)
  apply hContDiffAt_formula.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hy] with z hz
  have h_toE_symm_in : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    rcases hz with ⟨w, hw_target, hwz⟩
    have h_eq : (toEuclidean (E := E)).symm z = w := by
      rw [← hwz]; exact (toEuclidean (E := E)).symm_apply_apply w
    rw [h_eq]; exact hw_target
  rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v h_toE_symm_in]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma image_toE_chart_support_isCompact
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    IsCompact ((toEuclidean (E := E)) ''
      ((extChartAt I α) '' (tsupport
        (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x)))) := by
  set f : M → ℝ := fun x : M =>
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x with hf_def
  have hf_support : tsupport f ⊆ (chartAt H α).source :=
    smoothChartExt_support_in_chartSource (I := I) (M := M) g α v
  have hf_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
  have hsub : tsupport f ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source (I := I)]
    exact hf_support hx
  have hcont : ContinuousOn (extChartAt I α) (tsupport f) :=
    (continuousOn_extChartAt α).mono hsub
  have h1 : IsCompact ((extChartAt I α) '' (tsupport f)) :=
    hf_compact.image_of_continuousOn hcont
  exact h1.image (toEuclidean (E := E)).continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma image_toE_chart_support_subset_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport
          (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x))) ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
  intro y hy
  rcases hy with ⟨z, ⟨x, hx_support, hxz⟩, hzy⟩
  have hf_support : tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x) ⊆
        (chartAt H α).source :=
    smoothChartExt_support_in_chartSource (I := I) (M := M) g α v
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source (I := I)]
    exact hf_support hx_support
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hxz]; exact (extChartAt I α).map_source hx_source
  exact ⟨z, hz_target, hzy⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_contDiffAt_of_notMem
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy_off : y ∉ (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport
          (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x)))) :
    ContDiffAt ℝ ∞ (smoothChartExt (I := I) (M := M) g α v) y := by
  classical
  set K : Set EuclN := (toEuclidean (E := E)) ''
      ((extChartAt I α) '' (tsupport
        (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x)))
    with hK_def
  have hK_compact : IsCompact K := image_toE_chart_support_isCompact (I := I) (M := M) g α v
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hy_compl : y ∈ Kᶜ := hy_off
  apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : EuclN => (0 : ℝ)) contDiffAt_const
  filter_upwards [hK_compl_open.mem_nhds hy_compl] with z hz
  by_cases hz_target : z ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α
  · obtain ⟨w, hw_target, hwz⟩ := hz_target
    have h_eq : (toEuclidean (E := E)).symm z = w := by
      rw [← hwz]; exact (toEuclidean (E := E)).symm_apply_apply w
    have hsmooth_eq := smoothChartExt_apply_of_mem_target
      (I := I) (M := M) g α v (h_eq ▸ hw_target)
    by_contra hne
    apply hne
    rw [hsmooth_eq]
    by_contra hne_f
    apply hz
    have hne_f' : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm w) *
        v.toFun ((extChartAt I α).symm w) ≠ 0 := by
      intro hzero
      apply hne_f
      rw [h_eq]; exact hzero
    have h_in_tsupp : (extChartAt I α).symm w ∈ tsupport
        (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x) := by
      apply subset_tsupport
      exact hne_f'
    have hext_right : (extChartAt I α) ((extChartAt I α).symm w) = w :=
      (extChartAt I α).right_inv hw_target
    exact ⟨w, ⟨(extChartAt I α).symm w, h_in_tsupp, hext_right⟩, hwz⟩
  · have h_notMem : (toEuclidean (E := E)).symm z ∉ (extChartAt I α).target := by
      intro h_in
      apply hz_target
      refine ⟨(toEuclidean (E := E)).symm z, h_in, ?_⟩
      simp
    exact smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v h_notMem

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExt_contDiff
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    ContDiff ℝ ∞ (smoothChartExt (I := I) (M := M) g α v) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy_target : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α
  · exact smoothChartExt_contDiffAt_of_mem_target (I := I) (M := M) g α v hy_target
  · have hy_off : y ∉ (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport
          (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x))) := fun h_in =>
      hy_target (image_toE_chart_support_subset_chartTarget (I := I) (M := M) g α v h_in)
    exact smoothChartExt_contDiffAt_of_notMem (I := I) (M := M) g α v hy_off

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothChartExt_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    HasCompactSupport (smoothChartExt (I := I) (M := M) g α v) := by
  classical
  have hK_compact : IsCompact ((toEuclidean (E := E)) ''
      ((extChartAt I α) '' (tsupport
        (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x)))) :=
    image_toE_chart_support_isCompact (I := I) (M := M) g α v
  apply HasCompactSupport.of_support_subset_isCompact hK_compact
  intro y hy_support
  by_contra hyK
  apply hy_support
  by_cases hy_target : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α
  · obtain ⟨w, hw_target, hwy⟩ := hy_target
    have h_eq : (toEuclidean (E := E)).symm y = w := by
      rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
    have hsmooth_eq := smoothChartExt_apply_of_mem_target
      (I := I) (M := M) g α v (h_eq ▸ hw_target)
    by_contra hne
    apply hne
    rw [hsmooth_eq]
    by_contra hne_f
    apply hyK
    have hne_f' : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm w) *
        v.toFun ((extChartAt I α).symm w) ≠ 0 := by
      intro hzero
      apply hne_f
      rw [h_eq]; exact hzero
    have h_in_tsupp : (extChartAt I α).symm w ∈ tsupport
        (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x) := by
      apply subset_tsupport
      exact hne_f'
    have hext_right : (extChartAt I α) ((extChartAt I α).symm w) = w :=
      (extChartAt I α).right_inv hw_target
    exact ⟨w, ⟨(extChartAt I α).symm w, h_in_tsupp, hext_right⟩, hwy⟩
  · have h_notMem : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target := by
      intro h_in
      apply hy_target
      refine ⟨(toEuclidean (E := E)).symm y, h_in, ?_⟩
      simp
    exact smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v h_notMem

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_zero_apply
    (g : SmoothRiemannianMetric I M) (α : M) (y : EuclN) :
    smoothChartExt (I := I) (M := M) g α (0 : SmoothScalar g) y = 0 := by
  classical
  by_cases hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target
  · rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α 0 hy]
    rw [SmoothScalar.toFun_zero_apply]
    ring
  · exact smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α 0 hy

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_add_apply
    (g : SmoothRiemannianMetric I M) (α : M) (v w : SmoothScalar g) (y : EuclN) :
    smoothChartExt (I := I) (M := M) g α (v + w) y =
      smoothChartExt (I := I) (M := M) g α v y +
        smoothChartExt (I := I) (M := M) g α w y := by
  classical
  by_cases hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target
  · rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α (v + w) hy]
    rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v hy]
    rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α w hy]
    rw [SmoothScalar.toFun_add_apply]
    ring
  · rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α (v + w) hy]
    rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v hy]
    rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α w hy]
    ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_smul_apply
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ) (v : SmoothScalar g) (y : EuclN) :
    smoothChartExt (I := I) (M := M) g α (c • v) y =
      c * smoothChartExt (I := I) (M := M) g α v y := by
  classical
  by_cases hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target
  · rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α (c • v) hy]
    rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v hy]
    rw [SmoothScalar.toFun_smul_apply]
    ring
  · rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α (c • v) hy]
    rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v hy]
    ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_sub_apply
    (g : SmoothRiemannianMetric I M) (α : M) (v w : SmoothScalar g) (y : EuclN) :
    smoothChartExt (I := I) (M := M) g α (v - w) y =
      smoothChartExt (I := I) (M := M) g α v y -
        smoothChartExt (I := I) (M := M) g α w y := by
  classical
  by_cases hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target
  · rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α (v - w) hy]
    rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v hy]
    rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α w hy]
    rw [SmoothScalar.toFun_sub_apply]
    ring
  · rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α (v - w) hy]
    rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v hy]
    rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α w hy]
    ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_add
    (g : SmoothRiemannianMetric I M) (α : M) (v w : SmoothScalar g) :
    smoothChartExt (I := I) (M := M) g α (v + w) =
      smoothChartExt (I := I) (M := M) g α v + smoothChartExt (I := I) (M := M) g α w := by
  funext y
  exact smoothChartExt_add_apply (I := I) (M := M) g α v w y

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ) (v : SmoothScalar g) :
    smoothChartExt (I := I) (M := M) g α (c • v) =
      c • smoothChartExt (I := I) (M := M) g α v := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  exact smoothChartExt_smul_apply (I := I) (M := M) g α c v y

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma smoothChartExt_sub
    (g : SmoothRiemannianMetric I M) (α : M) (v w : SmoothScalar g) :
    smoothChartExt (I := I) (M := M) g α (v - w) =
      smoothChartExt (I := I) (M := M) g α v - smoothChartExt (I := I) (M := M) g α w := by
  funext y
  exact smoothChartExt_sub_apply (I := I) (M := M) g α v w y

noncomputable def smoothChartExtPartial
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) : EuclN → ℝ := fun y =>
  (fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y) (EuclideanSpace.single j 1)

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExtPartial_contDiff
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    ContDiff ℝ ∞ (smoothChartExtPartial (I := I) (M := M) g α j v) := by
  unfold smoothChartExtPartial
  exact ((smoothChartExt_contDiff (I := I) (M := M) g α v).fderiv_right
    (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothChartExtPartial_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    HasCompactSupport (smoothChartExtPartial (I := I) (M := M) g α j v) := by
  unfold smoothChartExtPartial
  exact (smoothChartExt_hasCompactSupport (I := I) (M := M) g α v).fderiv_apply (𝕜 := ℝ) _

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExtPartial_continuous
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    Continuous (smoothChartExtPartial (I := I) (M := M) g α j v) :=
  (smoothChartExtPartial_contDiff (I := I) (M := M) g α j v).continuous

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExtPartial_add
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v w : SmoothScalar g) :
    smoothChartExtPartial (I := I) (M := M) g α j (v + w) =
      smoothChartExtPartial (I := I) (M := M) g α j v +
        smoothChartExtPartial (I := I) (M := M) g α j w := by
  funext y
  change (fderiv ℝ (smoothChartExt (I := I) (M := M) g α (v + w)) y) (EuclideanSpace.single j 1) =
    (fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y) (EuclideanSpace.single j 1) +
      (fderiv ℝ (smoothChartExt (I := I) (M := M) g α w) y) (EuclideanSpace.single j 1)
  have h1 : DifferentiableAt ℝ (smoothChartExt (I := I) (M := M) g α v) y :=
    (smoothChartExt_contDiff (I := I) (M := M) g α v).differentiable (by norm_cast) y
  have h2 : DifferentiableAt ℝ (smoothChartExt (I := I) (M := M) g α w) y :=
    (smoothChartExt_contDiff (I := I) (M := M) g α w).differentiable (by norm_cast) y
  have h_fderiv_eq : fderiv ℝ (smoothChartExt (I := I) (M := M) g α (v + w)) y =
      fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y +
        fderiv ℝ (smoothChartExt (I := I) (M := M) g α w) y := by
    rw [smoothChartExt_add (I := I) (M := M) g α v w]
    exact fderiv_fun_add h1 h2
  rw [h_fderiv_eq, add_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExtPartial_smul
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (c : ℝ) (v : SmoothScalar g) :
    smoothChartExtPartial (I := I) (M := M) g α j (c • v) =
      c • smoothChartExtPartial (I := I) (M := M) g α j v := by
  funext y
  change (fderiv ℝ (smoothChartExt (I := I) (M := M) g α (c • v)) y) (EuclideanSpace.single j 1) =
    c • (fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y) (EuclideanSpace.single j 1)
  have h : DifferentiableAt ℝ (smoothChartExt (I := I) (M := M) g α v) y :=
    (smoothChartExt_contDiff (I := I) (M := M) g α v).differentiable (by norm_cast) y
  have h_fderiv_eq : fderiv ℝ (smoothChartExt (I := I) (M := M) g α (c • v)) y =
      c • fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y := by
    rw [smoothChartExt_smul (I := I) (M := M) g α c v]
    exact fderiv_const_smul h c
  rw [h_fderiv_eq, smul_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExtPartial_sub
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v w : SmoothScalar g) :
    smoothChartExtPartial (I := I) (M := M) g α j (v - w) =
      smoothChartExtPartial (I := I) (M := M) g α j v -
        smoothChartExtPartial (I := I) (M := M) g α j w := by
  funext y
  change (fderiv ℝ (smoothChartExt (I := I) (M := M) g α (v - w)) y) (EuclideanSpace.single j 1) =
    (fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y) (EuclideanSpace.single j 1) -
      (fderiv ℝ (smoothChartExt (I := I) (M := M) g α w) y) (EuclideanSpace.single j 1)
  have h1 : DifferentiableAt ℝ (smoothChartExt (I := I) (M := M) g α v) y :=
    (smoothChartExt_contDiff (I := I) (M := M) g α v).differentiable (by norm_cast) y
  have h2 : DifferentiableAt ℝ (smoothChartExt (I := I) (M := M) g α w) y :=
    (smoothChartExt_contDiff (I := I) (M := M) g α w).differentiable (by norm_cast) y
  have h_fderiv_eq : fderiv ℝ (smoothChartExt (I := I) (M := M) g α (v - w)) y =
      fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y -
        fderiv ℝ (smoothChartExt (I := I) (M := M) g α w) y := by
    rw [smoothChartExt_sub (I := I) (M := M) g α v w]
    exact fderiv_fun_sub h1 h2
  rw [h_fderiv_eq, sub_apply]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_eventuallyEq_smoothChartExt
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α v.toFun =ᶠ[𝓝 y]
      smoothChartExt (I := I) (M := M) g α v := by
  classical
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  filter_upwards [hOpen.mem_nhds hy] with z hz
  exact (smoothChartExt_eq_chartPushed_on_target (I := I) (M := M) g α v hz).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedPartial_eq_smoothChartExtPartial_on_target
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :
    DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
        (I := I) (M := M) g α j v y =
      smoothChartExtPartial (I := I) (M := M) g α j v y := by
  unfold DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
  unfold smoothChartExtPartial
  congr 1
  exact Filter.EventuallyEq.fderiv_eq
    (chartPushed_eventuallyEq_smoothChartExt (I := I) (M := M) g α v hy)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedPartial_aeEq_smoothChartExtPartial
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
        (I := I) (M := M) g α j v =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      smoothChartExtPartial (I := I) (M := M) g α j v := by
  refine (MeasureTheory.ae_restrict_iff'
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α)).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  exact chartPushedPartial_eq_smoothChartExtPartial_on_target
    (I := I) (M := M) g α j v hy

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothChartExtPartial_memLp_chartWeighted_restrict
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    MemLp (smoothChartExtPartial (I := I) (M := M) g α j v) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_cont : Continuous (smoothChartExtPartial (I := I) (M := M) g α j v) :=
    smoothChartExtPartial_continuous (I := I) (M := M) g α j v
  have h_cs : HasCompactSupport (smoothChartExtPartial (I := I) (M := M) g α j v) :=
    smoothChartExtPartial_hasCompactSupport (I := I) (M := M) g α j v
  obtain ⟨M_partial, hM_partial_nn, hM_partial_bd⟩ : ∃ N : ℝ, 0 ≤ N ∧
      ∀ y : EuclN, |smoothChartExtPartial (I := I) (M := M) g α j v y| ≤ N := by
    rcases h_cont.bounded_above_of_compact_support h_cs with ⟨N, hN⟩
    refine ⟨max N 0, le_max_right _ _, fun y => ?_⟩
    exact (hN y).trans (le_max_left _ _)
  set K_partial := tsupport (smoothChartExtPartial (I := I) (M := M) g α j v)
  have hK_compact : IsCompact K_partial := h_cs
  have h_zero_off : ∀ y, y ∉ K_partial →
      smoothChartExtPartial (I := I) (M := M) g α j v y = 0 := by
    intro y hy
    by_contra hne
    exact hy (subset_tsupport _ hne)
  have hK_partial_in_chartTarget : K_partial ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
    have h_fderiv_support : tsupport (smoothChartExtPartial (I := I) (M := M) g α j v) ⊆
        tsupport (smoothChartExt (I := I) (M := M) g α v) :=
      tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single j 1)
    set K_image : Set EuclN := (toEuclidean (E := E)) ''
        ((extChartAt I α) '' (tsupport
          (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x)))
      with hK_image_def
    have hK_image_compact : IsCompact K_image :=
      image_toE_chart_support_isCompact (I := I) (M := M) g α v
    have hK_image_in : K_image ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α :=
      image_toE_chart_support_subset_chartTarget (I := I) (M := M) g α v
    have h_support_in_K_image : Function.support (smoothChartExt (I := I) (M := M) g α v) ⊆
        K_image := by
      intro y hy_support
      by_contra hyK
      apply hy_support
      by_cases hy_target : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α
      · obtain ⟨w, hw_target, hwy⟩ := hy_target
        have h_eq : (toEuclidean (E := E)).symm y = w := by
          rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
        have hsmooth_eq := smoothChartExt_apply_of_mem_target
          (I := I) (M := M) g α v (h_eq ▸ hw_target)
        by_contra hne
        apply hne
        rw [hsmooth_eq]
        by_contra hne_f
        apply hyK
        have hne_f' : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm w) *
            v.toFun ((extChartAt I α).symm w) ≠ 0 := by
          intro hzero
          apply hne_f
          rw [h_eq]
          exact hzero
        have h_in_tsupp : (extChartAt I α).symm w ∈ tsupport
            (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x) := by
          apply subset_tsupport
          exact hne_f'
        have hext_right : (extChartAt I α) ((extChartAt I α).symm w) = w :=
          (extChartAt I α).right_inv hw_target
        exact ⟨w, ⟨(extChartAt I α).symm w, h_in_tsupp, hext_right⟩, hwy⟩
      · have h_notMem : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target := by
          intro h_in
          apply hy_target
          refine ⟨(toEuclidean (E := E)).symm y, h_in, ?_⟩
          simp
        exact smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v h_notMem
    have h_smoothExt_support_in_chartTarget :
        tsupport (smoothChartExt (I := I) (M := M) g α v) ⊆
          DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
      have h_tsupp_in_K : tsupport (smoothChartExt (I := I) (M := M) g α v) ⊆ K_image :=
        closure_minimal h_support_in_K_image hK_image_compact.isClosed
      exact h_tsupp_in_K.trans hK_image_in
    exact h_fderiv_support.trans h_smoothExt_support_in_chartTarget
  have h_dens_contOn :
      ContinuousOn (densityOnEuclid (I := I) g α) K_partial :=
    (densityOnEuclid_continuousOn (I := I) g α).mono hK_partial_in_chartTarget
  obtain ⟨M_density, hM_density_pos, hM_density_bd⟩ : ∃ M_d : ℝ, 0 < M_d ∧
      ∀ y ∈ K_partial, densityOnEuclid (I := I) g α y ≤ M_d := by
    by_cases hKne : K_partial.Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
        hK_compact.exists_isMaxOn hKne h_dens_contOn
      have h_pos : 0 < densityOnEuclid (I := I) g α y₀ :=
        densityOnEuclid_pos (I := I) g α (hK_partial_in_chartTarget hy₀_mem)
      refine ⟨densityOnEuclid (I := I) g α y₀, h_pos, fun y hy => hy₀_max hy⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro y hy
      rw [Set.not_nonempty_iff_eq_empty] at hKne
      rw [hKne] at hy
      exact absurd hy (Set.notMem_empty y)
  have h_vol_K_lt_top : (volume : Measure EuclN) K_partial < ⊤ :=
    hK_compact.measure_lt_top
  have h_cpw_K_lt_top : (chartPulledWeightedMeasure (I := I) g α) K_partial < ⊤ := by
    unfold chartPulledWeightedMeasure
    rw [withDensity_apply _ hK_compact.measurableSet]
    have h_int_bd : (∫⁻ y in K_partial, ENNReal.ofReal (densityOnEuclid (I := I) g α y)
        ∂(volume : Measure EuclN)) ≤
        ENNReal.ofReal M_density * (volume : Measure EuclN) K_partial := by
      calc (∫⁻ y in K_partial, ENNReal.ofReal (densityOnEuclid (I := I) g α y)
          ∂(volume : Measure EuclN))
          ≤ ∫⁻ _y in K_partial, ENNReal.ofReal M_density ∂(volume : Measure EuclN) := by
            refine MeasureTheory.setLIntegral_mono_ae' hK_compact.measurableSet ?_
            refine Filter.Eventually.of_forall (fun y hy => ?_)
            exact ENNReal.ofReal_le_ofReal (hM_density_bd y hy)
        _ = ENNReal.ofReal M_density * (volume : Measure EuclN) K_partial := by
            rw [MeasureTheory.setLIntegral_const]
    exact lt_of_le_of_lt h_int_bd
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_vol_K_lt_top)
  change eLpNorm _ 2 _ < ⊤
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h_cont.aestronglyMeasurable]
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have h_lint_bd : ∫⁻ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
      ∂((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal (M_partial^2) *
          (chartPulledWeightedMeasure (I := I) g α) K_partial := by
    have h_ptbd : ∀ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (M_partial^2) * Set.indicator K_partial (fun _ => (1 : ℝ≥0∞)) y := by
      intro y
      by_cases hy : y ∈ K_partial
      · rw [Set.indicator_of_mem hy, mul_one]
        have h1 : ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ≤
            ENNReal.ofReal M_partial := by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hM_partial_bd y)
        calc ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
            ≤ (ENNReal.ofReal M_partial) ^ (2 : ℝ) := by
              exact ENNReal.rpow_le_rpow h1 (by norm_num)
          _ = ENNReal.ofReal (M_partial^2) := by
              rw [show (M_partial^2 : ℝ) = M_partial * M_partial from sq M_partial]
              rw [ENNReal.ofReal_mul hM_partial_nn]
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
                  ENNReal.rpow_natCast, sq]
      · have h_f_zero : smoothChartExtPartial (I := I) (M := M) g α j v y = 0 := h_zero_off y hy
        rw [h_f_zero, enorm_zero]
        rw [Set.indicator_of_notMem hy, mul_zero]
        rw [ENNReal.zero_rpow_of_pos (by norm_num)]
    calc ∫⁻ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
            ∂((chartPulledWeightedMeasure (I := I) g α).restrict
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
          ≤ ∫⁻ y, ENNReal.ofReal (M_partial^2) * Set.indicator K_partial (fun _ => (1 : ℝ≥0∞)) y
              ∂((chartPulledWeightedMeasure (I := I) g α).restrict
                  (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                    (I := I) (M := M) α)) := by
            refine MeasureTheory.lintegral_mono_ae ?_
            exact Filter.Eventually.of_forall h_ptbd
        _ = ENNReal.ofReal (M_partial^2) *
              ∫⁻ y, Set.indicator K_partial (fun _ => (1 : ℝ≥0∞)) y
                ∂((chartPulledWeightedMeasure (I := I) g α).restrict
                    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                      (I := I) (M := M) α)) := by
            rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (M_partial^2) *
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                  (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                    (I := I) (M := M) α)) K_partial := by
            congr 1
            rw [MeasureTheory.lintegral_indicator_const hK_compact.measurableSet]
            rw [one_mul]
        _ ≤ ENNReal.ofReal (M_partial^2) *
              (chartPulledWeightedMeasure (I := I) g α) K_partial := by
            have h_restrict_le : ((chartPulledWeightedMeasure (I := I) g α).restrict
                  (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                    (I := I) (M := M) α)) K_partial ≤
                (chartPulledWeightedMeasure (I := I) g α) K_partial :=
              MeasureTheory.Measure.restrict_apply_le _ _
            gcongr
  have h_lint_lt_top : ∫⁻ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
      ∂((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
      < ⊤ :=
    lt_of_le_of_lt h_lint_bd
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_cpw_K_lt_top)
  exact h_lint_lt_top.ne

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedPartial_memLp
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    MemLp (DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
        (I := I) (M := M) g α j v) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  have h_aeEq := chartPushedPartial_aeEq_smoothChartExtPartial
    (I := I) (M := M) g α j v
  have h_smoothMemLp := smoothChartExtPartial_memLp_chartWeighted_restrict
    (I := I) (M := M) g α j v
  exact h_smoothMemLp.ae_eq h_aeEq.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedPartial_diff_memLp
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v w : SmoothScalar g) :
    MemLp (fun y =>
        DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
          (I := I) (M := M) g α j v y -
        DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
          (I := I) (M := M) g α j w y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  have h_smooth_memLp := smoothChartExtPartial_memLp_chartWeighted_restrict
    (I := I) (M := M) g α j (v - w)
  have h_aeEq : (fun y =>
        DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
          (I := I) (M := M) g α j v y -
        DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge.chartPushedPartial
          (I := I) (M := M) g α j w y) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      smoothChartExtPartial (I := I) (M := M) g α j (v - w) := by
    rw [smoothChartExtPartial_sub (I := I) (M := M) g α j v w]
    have h_v := chartPushedPartial_aeEq_smoothChartExtPartial (I := I) (M := M) g α j v
    have h_w := chartPushedPartial_aeEq_smoothChartExtPartial (I := I) (M := M) g α j w
    filter_upwards [h_v, h_w] with y hy_v hy_w
    rw [Pi.sub_apply, hy_v, hy_w]
  exact h_smooth_memLp.ae_eq h_aeEq.symm

end H1ComplGradientLipschitz
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientLipschitz.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientLipschitzBound.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace H1ComplGradientLipschitzBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitz
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def kPouCompact (α : M) : Set EuclN :=
  (toEuclidean : E ≃L[ℝ] EuclN) ''
    ((extChartAt I α) '' (tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x)))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem kPouCompact_isCompact (α : M) :
    IsCompact (kPouCompact (I := I) (M := M) α) := by
  classical
  unfold kPouCompact
  have h_tsupp_compact : IsCompact (tsupport
      fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) :=
    isClosed_tsupport _ |>.isCompact
  have h_tsupp_sub_source : tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) ⊆
      (chartAt H α).source :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α
  have h_ext_cont : ContinuousOn (extChartAt I α)
      (tsupport fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) := by
    have h_source_eq : (chartAt H α).source = (extChartAt I α).source :=
      (DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M) α).symm
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    rw [← h_source_eq]; exact h_tsupp_sub_source
  have h_ext_image_compact : IsCompact ((extChartAt I α) '' (tsupport
      fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x)) :=
    h_tsupp_compact.image_of_continuousOn h_ext_cont
  exact h_ext_image_compact.image (toEuclidean (E := E)).continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem kPouCompact_subset_chartTargetEuclid (α : M) :
    kPouCompact (I := I) (M := M) α ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
  classical
  intro y hy
  rcases hy with ⟨z, hz, hzy⟩
  rcases hz with ⟨x, hx, hxz⟩
  have h_tsupp_sub_source : tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) ⊆
      (chartAt H α).source :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I) (M := M)]
    exact h_tsupp_sub_source hx
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hxz]; exact (extChartAt I α).map_source hxsrc
  refine ⟨z, hz_target, hzy⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothChartExt_support_subset_kPouCompact
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    Function.support (smoothChartExt (I := I) (M := M) g α v) ⊆
      kPouCompact (I := I) (M := M) α := by
  classical
  intro y hy
  have hy_ne : smoothChartExt (I := I) (M := M) g α v y ≠ 0 := hy
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · obtain ⟨w, hw_target, hwy⟩ := hy_target
    have h_eq : (toEuclidean (E := E)).symm y = w := by
      rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
    have h_apply : smoothChartExt (I := I) (M := M) g α v y =
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            ((extChartAt I α).symm w)) *
          v.toFun ((extChartAt I α).symm w) := by
      rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v
        (h_eq ▸ hw_target)]
      rw [h_eq]
    rw [h_apply] at hy_ne
    by_contra h_notin
    apply hy_ne
    have h_pou_zero : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm w) = 0 := by
      by_contra h_pou_ne
      apply h_notin
      have h_pou_in_support : (extChartAt I α).symm w ∈ Function.support
          fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x := h_pou_ne
      have h_pou_in_tsupp : (extChartAt I α).symm w ∈ tsupport
          fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x :=
        subset_tsupport _ h_pou_in_support
      have h_ext_right : (extChartAt I α) ((extChartAt I α).symm w) = w :=
        (extChartAt I α).right_inv hw_target
      exact ⟨w, ⟨(extChartAt I α).symm w, h_pou_in_tsupp, h_ext_right⟩, hwy⟩
    rw [h_pou_zero]; ring
  · exfalso
    apply hy_ne
    have h_notMem : (toEuclidean (E := E)).symm y ∉ (extChartAt I α).target := by
      intro h_in
      apply hy_target
      refine ⟨(toEuclidean (E := E)).symm y, h_in, ?_⟩
      simp
    exact smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v h_notMem

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothChartExt_tsupport_subset_kPouCompact
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    tsupport (smoothChartExt (I := I) (M := M) g α v) ⊆
      kPouCompact (I := I) (M := M) α := by
  refine closure_minimal (smoothChartExt_support_subset_kPouCompact
    (I := I) (M := M) g α v) ?_
  exact (kPouCompact_isCompact (I := I) (M := M) α).isClosed

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothChartExtPartial_tsupport_subset_kPouCompact
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    tsupport (smoothChartExtPartial (I := I) (M := M) g α j v) ⊆
      kPouCompact (I := I) (M := M) α := by
  have h_fderiv_support : tsupport (smoothChartExtPartial (I := I) (M := M) g α j v) ⊆
      tsupport (smoothChartExt (I := I) (M := M) g α v) :=
    tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single j 1)
  exact h_fderiv_support.trans
    (smoothChartExt_tsupport_subset_kPouCompact (I := I) (M := M) g α v)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_density_sup_on_kPouCompact
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ M_d : ℝ, 0 < M_d ∧
      ∀ y ∈ kPouCompact (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y ≤ M_d := by
  classical
  by_cases hKne : (kPouCompact (I := I) (M := M) α).Nonempty
  · have hK_compact : IsCompact (kPouCompact (I := I) (M := M) α) :=
      kPouCompact_isCompact (I := I) (M := M) α
    have hK_in : kPouCompact (I := I) (M := M) α ⊆
        chartTargetEuclid (I := I) (M := M) α :=
      kPouCompact_subset_chartTargetEuclid (I := I) (M := M) α
    have h_dens_contOn : ContinuousOn (densityOnEuclid (I := I) g α)
        (kPouCompact (I := I) (M := M) α) :=
      (densityOnEuclid_continuousOn (I := I) g α).mono hK_in
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      hK_compact.exists_isMaxOn hKne h_dens_contOn
    have h_pos : 0 < densityOnEuclid (I := I) g α y₀ :=
      densityOnEuclid_pos (I := I) g α (hK_in hy₀_mem)
    refine ⟨densityOnEuclid (I := I) g α y₀, h_pos, fun y hy => hy₀_max hy⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    rw [Set.not_nonempty_iff_eq_empty] at hKne
    rw [hKne] at hy
    exact absurd hy (Set.notMem_empty y)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledWeightedMeasure_kPouCompact_lt_top
    (g : SmoothRiemannianMetric I M) (α : M) :
    (chartPulledWeightedMeasure (I := I) g α) (kPouCompact (I := I) (M := M) α)
      < ⊤ := by
  classical
  have hK_compact : IsCompact (kPouCompact (I := I) (M := M) α) :=
    kPouCompact_isCompact (I := I) (M := M) α
  obtain ⟨M_d, _hM_d_pos, hM_d_bd⟩ :=
    exists_density_sup_on_kPouCompact (I := I) (M := M) g α
  unfold chartPulledWeightedMeasure
  rw [withDensity_apply _ hK_compact.measurableSet]
  have h_int_bd : (∫⁻ y in kPouCompact (I := I) (M := M) α,
      ENNReal.ofReal (densityOnEuclid (I := I) g α y) ∂(volume : Measure EuclN)) ≤
      ENNReal.ofReal M_d *
        (volume : Measure EuclN) (kPouCompact (I := I) (M := M) α) := by
    calc (∫⁻ y in kPouCompact (I := I) (M := M) α,
        ENNReal.ofReal (densityOnEuclid (I := I) g α y) ∂(volume : Measure EuclN))
        ≤ ∫⁻ _y in kPouCompact (I := I) (M := M) α,
            ENNReal.ofReal M_d ∂(volume : Measure EuclN) := by
          refine MeasureTheory.setLIntegral_mono_ae' hK_compact.measurableSet ?_
          refine Filter.Eventually.of_forall (fun y hy => ?_)
          exact ENNReal.ofReal_le_ofReal (hM_d_bd y hy)
      _ = ENNReal.ofReal M_d *
            (volume : Measure EuclN) (kPouCompact (I := I) (M := M) α) := by
          rw [MeasureTheory.setLIntegral_const]
  exact lt_of_le_of_lt h_int_bd
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_compact.measure_lt_top)

noncomputable def chartPushedPartialLpLin
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E)) :
    SmoothScalar g →ₗ[ℝ]
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) where
  toFun v := chartPushedPartialLp (I := I) (M := M) g α j v
    (chartPushedPartial_memLp (I := I) (M := M) g α j v)
  map_add' v w := by
    classical
    apply MeasureTheory.Lp.ext
    have h1 := MeasureTheory.MemLp.coeFn_toLp
      (chartPushedPartial_memLp (I := I) (M := M) g α j (v + w))
    have h2 := MeasureTheory.MemLp.coeFn_toLp
      (chartPushedPartial_memLp (I := I) (M := M) g α j v)
    have h3 := MeasureTheory.MemLp.coeFn_toLp
      (chartPushedPartial_memLp (I := I) (M := M) g α j w)
    have h_aeEq_vw := chartPushedPartial_aeEq_smoothChartExtPartial
      (I := I) (M := M) g α j (v + w)
    have h_aeEq_v := chartPushedPartial_aeEq_smoothChartExtPartial
      (I := I) (M := M) g α j v
    have h_aeEq_w := chartPushedPartial_aeEq_smoothChartExtPartial
      (I := I) (M := M) g α j w
    have h_smooth_add := smoothChartExtPartial_add (I := I) (M := M) g α j v w
    have h_aeEq_combined :
        chartPushedPartial (I := I) (M := M) g α j (v + w) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        fun y => chartPushedPartial (I := I) (M := M) g α j v y +
            chartPushedPartial (I := I) (M := M) g α j w y := by
      filter_upwards [h_aeEq_vw, h_aeEq_v, h_aeEq_w] with y hy_vw hy_v hy_w
      rw [hy_vw, hy_v, hy_w]
      rw [h_smooth_add]
      rfl
    have h_lhs : (chartPushedPartialLp (I := I) (M := M) g α j (v + w)
        (chartPushedPartial_memLp (I := I) (M := M) g α j (v + w)) :
          EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
        chartPushedPartial (I := I) (M := M) g α j (v + w) := by
      unfold chartPushedPartialLp
      exact h1
    have h_coeAdd := MeasureTheory.Lp.coeFn_add
      (chartPushedPartialLp (I := I) (M := M) g α j v
        (chartPushedPartial_memLp (I := I) (M := M) g α j v))
      (chartPushedPartialLp (I := I) (M := M) g α j w
        (chartPushedPartial_memLp (I := I) (M := M) g α j w))
    refine h_lhs.trans (h_aeEq_combined.trans ?_)
    refine EventuallyEq.symm ?_
    filter_upwards [h_coeAdd, h2, h3] with y hy_add hy_v hy_w
    have h_v_eq : (chartPushedPartialLp (I := I) (M := M) g α j v
          (chartPushedPartial_memLp (I := I) (M := M) g α j v) :
            EuclN → ℝ) y =
          chartPushedPartial (I := I) (M := M) g α j v y := hy_v
    have h_w_eq : (chartPushedPartialLp (I := I) (M := M) g α j w
          (chartPushedPartial_memLp (I := I) (M := M) g α j w) :
            EuclN → ℝ) y =
          chartPushedPartial (I := I) (M := M) g α j w y := hy_w
    rw [hy_add, Pi.add_apply, h_v_eq, h_w_eq]
  map_smul' c v := by
    classical
    apply MeasureTheory.Lp.ext
    have h1 := MeasureTheory.MemLp.coeFn_toLp
      (chartPushedPartial_memLp (I := I) (M := M) g α j (c • v))
    have h2 := MeasureTheory.MemLp.coeFn_toLp
      (chartPushedPartial_memLp (I := I) (M := M) g α j v)
    have h_aeEq_cv := chartPushedPartial_aeEq_smoothChartExtPartial
      (I := I) (M := M) g α j (c • v)
    have h_aeEq_v := chartPushedPartial_aeEq_smoothChartExtPartial
      (I := I) (M := M) g α j v
    have h_smooth_smul := smoothChartExtPartial_smul (I := I) (M := M) g α j c v
    have h_aeEq_combined :
        chartPushedPartial (I := I) (M := M) g α j (c • v) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        fun y => c * chartPushedPartial (I := I) (M := M) g α j v y := by
      filter_upwards [h_aeEq_cv, h_aeEq_v] with y hy_cv hy_v
      rw [hy_cv, hy_v]
      rw [h_smooth_smul]
      rw [Pi.smul_apply, smul_eq_mul]
    have h_lhs : (chartPushedPartialLp (I := I) (M := M) g α j (c • v)
        (chartPushedPartial_memLp (I := I) (M := M) g α j (c • v)) :
          EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
        chartPushedPartial (I := I) (M := M) g α j (c • v) := by
      unfold chartPushedPartialLp
      exact h1
    have h_coeSmul := MeasureTheory.Lp.coeFn_smul c
      (chartPushedPartialLp (I := I) (M := M) g α j v
        (chartPushedPartial_memLp (I := I) (M := M) g α j v))
    refine h_lhs.trans (h_aeEq_combined.trans ?_)
    refine EventuallyEq.symm ?_
    filter_upwards [h_coeSmul, h2] with y hy_smul hy_v
    have h_v_eq : (chartPushedPartialLp (I := I) (M := M) g α j v
          (chartPushedPartial_memLp (I := I) (M := M) g α j v) :
            EuclN → ℝ) y =
          chartPushedPartial (I := I) (M := M) g α j v y := hy_v
    change ((c • (chartPushedPartialLp (I := I) (M := M) g α j v
        (chartPushedPartial_memLp (I := I) (M := M) g α j v))) : Lp ℝ 2 _) y =
        c * chartPushedPartial (I := I) (M := M) g α j v y
    rw [hy_smul, Pi.smul_apply, h_v_eq, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedPartialLpLin_apply
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    chartPushedPartialLpLin (I := I) (M := M) g α j v =
      chartPushedPartialLp (I := I) (M := M) g α j v
        (chartPushedPartial_memLp (I := I) (M := M) g α j v) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_chartPushedPartialLpLin
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    ‖chartPushedPartialLpLin (I := I) (M := M) g α j v‖ =
      (eLpNorm (chartPushedPartial (I := I) (M := M) g α j v) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))).toReal := by
  rw [chartPushedPartialLpLin_apply]
  exact norm_chartPushedPartialLp (I := I) (M := M) g α j v
    (chartPushedPartial_memLp (I := I) (M := M) g α j v)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedPartial_lipschitz_uniform_support
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ y : EuclN, |smoothChartExtPartial (I := I) (M := M) g α j v y| ≤ N) ∧
    eLpNorm (chartPushedPartial (I := I) (M := M) g α j v) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) ≤
      ENNReal.ofReal N *
        ((chartPulledWeightedMeasure (I := I) g α)
          (kPouCompact (I := I) (M := M) α)) ^ ((1 : ℝ) / 2) := by
  classical
  have h_cont : Continuous (smoothChartExtPartial (I := I) (M := M) g α j v) :=
    smoothChartExtPartial_continuous (I := I) (M := M) g α j v
  have h_cs : HasCompactSupport (smoothChartExtPartial (I := I) (M := M) g α j v) :=
    smoothChartExtPartial_hasCompactSupport (I := I) (M := M) g α j v
  obtain ⟨N₀, hN₀⟩ := h_cont.bounded_above_of_compact_support h_cs
  set N : ℝ := max N₀ 0 with hN_def
  refine ⟨N, le_max_right _ _, fun y => ?_, ?_⟩
  · exact (hN₀ y).trans (le_max_left _ _)
  have h_aeEq := chartPushedPartial_aeEq_smoothChartExtPartial
    (I := I) (M := M) g α j v
  rw [eLpNorm_congr_ae h_aeEq]
  have hK_compact : IsCompact (kPouCompact (I := I) (M := M) α) :=
    kPouCompact_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet (kPouCompact (I := I) (M := M) α) :=
    hK_compact.measurableSet
  set μ_w := (chartPulledWeightedMeasure (I := I) g α).restrict
    (chartTargetEuclid (I := I) (M := M) α) with hμ_w_def
  have hN_nn : 0 ≤ N := le_max_right _ _
  have hN_bd : ∀ y, |smoothChartExtPartial (I := I) (M := M) g α j v y| ≤ N := fun y =>
    (hN₀ y).trans (le_max_left _ _)
  have h_ptbd_sq : ∀ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (N^2) *
        Set.indicator (kPouCompact (I := I) (M := M) α) (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ kPouCompact (I := I) (M := M) α
    · rw [Set.indicator_of_mem hy, mul_one]
      have h_enorm_le : ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ≤
          ENNReal.ofReal N := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hN_bd y)
      calc ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
          ≤ (ENNReal.ofReal N) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h_enorm_le (by norm_num)
        _ = ENNReal.ofReal (N^2) := by
            rw [show (N^2 : ℝ) = N * N from sq N]
            rw [ENNReal.ofReal_mul hN_nn]
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
                ENNReal.rpow_natCast, sq]
    · have h_f_zero : smoothChartExtPartial (I := I) (M := M) g α j v y = 0 := by
        by_contra hne
        exact hy (smoothChartExtPartial_tsupport_subset_kPouCompact
          (I := I) (M := M) g α j v (subset_tsupport _ hne))
      rw [h_f_zero, enorm_zero]
      rw [Set.indicator_of_notMem hy, mul_zero]
      rw [ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    h_cont.aestronglyMeasurable]
  rw [show ((2 : ℝ≥0∞).toReal : ℝ) = 2 from by norm_num]
  have h_lint_bd : ∫⁻ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ)
      ∂μ_w ≤
      ENNReal.ofReal (N^2) *
        (chartPulledWeightedMeasure (I := I) g α)
          (kPouCompact (I := I) (M := M) α) := by
    calc ∫⁻ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ) ∂μ_w
          ≤ ∫⁻ y, ENNReal.ofReal (N^2) *
              Set.indicator (kPouCompact (I := I) (M := M) α) (fun _ => (1 : ℝ≥0∞)) y
              ∂μ_w := MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall h_ptbd_sq)
        _ = ENNReal.ofReal (N^2) *
              ∫⁻ y, Set.indicator (kPouCompact (I := I) (M := M) α)
                  (fun _ => (1 : ℝ≥0∞)) y ∂μ_w := by
            rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (N^2) * (μ_w (kPouCompact (I := I) (M := M) α)) := by
            congr 1
            rw [MeasureTheory.lintegral_indicator_const hK_meas]
            rw [one_mul]
        _ ≤ ENNReal.ofReal (N^2) *
              (chartPulledWeightedMeasure (I := I) g α)
                (kPouCompact (I := I) (M := M) α) := by
            have h_restrict_le : μ_w (kPouCompact (I := I) (M := M) α) ≤
                (chartPulledWeightedMeasure (I := I) g α)
                  (kPouCompact (I := I) (M := M) α) := by
              rw [hμ_w_def]
              exact MeasureTheory.Measure.restrict_apply_le _ _
            gcongr
  calc (∫⁻ y, ‖smoothChartExtPartial (I := I) (M := M) g α j v y‖ₑ ^ (2 : ℝ) ∂μ_w) ^
        ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal (N^2) *
          (chartPulledWeightedMeasure (I := I) g α)
            (kPouCompact (I := I) (M := M) α)) ^ ((1 : ℝ) / 2) := by
        apply ENNReal.rpow_le_rpow h_lint_bd
        positivity
    _ = ENNReal.ofReal (N^2) ^ ((1 : ℝ) / 2) *
          ((chartPulledWeightedMeasure (I := I) g α)
            (kPouCompact (I := I) (M := M) α)) ^ ((1 : ℝ) / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)
    _ = ENNReal.ofReal N *
          ((chartPulledWeightedMeasure (I := I) g α)
            (kPouCompact (I := I) (M := M) α)) ^ ((1 : ℝ) / 2) := by
        congr 1
        rw [show (N^2 : ℝ) = N * N from sq N]
        rw [ENNReal.ofReal_mul hN_nn]
        rw [show (ENNReal.ofReal N * ENNReal.ofReal N : ℝ≥0∞) =
            (ENNReal.ofReal N)^(2 : ℝ) from by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]
          rw [ENNReal.rpow_natCast, sq]]
        rw [← ENNReal.rpow_mul]
        rw [show (2 : ℝ) * (1 / 2) = 1 from by ring]
        rw [ENNReal.rpow_one]

end H1ComplGradientLipschitzBound
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientLipschitzBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/WeakPartialLimit.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace H1ComplWeakPartialLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitz
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

structure ChartPushedPartialLipschitz
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) where
  C : ℝ
  C_nonneg : 0 ≤ C
  bound : ∀ v : SmoothScalar g,
    ‖chartPushedPartialLpLin (I := I) (M := M) g α j v‖ ≤ C * ‖v‖

noncomputable def chartPushedPartialCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j) :
    SmoothScalar g →L[ℝ]
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
  (chartPushedPartialLpLin (I := I) (M := M) g α j).mkContinuous hLip.C
    hLip.bound

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartPushedPartialCLM_apply
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j)
    (v : SmoothScalar g) :
    chartPushedPartialCLM (I := I) (M := M) g α j hLip v =
      chartPushedPartialLpLin (I := I) (M := M) g α j v := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_smoothToH1Compl_local
    (g : SmoothRiemannianMetric I M) :
    DenseRange (smoothToH1Compl (I := I) (M := M) g) := by
  unfold smoothToH1Compl
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [NeZero (Module.finrank ℝ E)] in
private lemma isUniformInducing_smoothToH1Compl_local
    (g : SmoothRiemannianMetric I M) :
    IsUniformInducing (smoothToH1Compl (I := I) (M := M) g) := by
  unfold smoothToH1Compl
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalar g)

noncomputable def H1ComplPartialCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j) :
    H1Compl g →L[ℝ]
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
  ContinuousLinearMap.extend
    (chartPushedPartialCLM (I := I) (M := M) g α j hLip)
    (smoothToH1Compl (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] in
lemma H1ComplPartialCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j)
    (v : SmoothScalar g) :
    H1ComplPartialCLM (I := I) (M := M) g α j hLip
        (smoothToH1Compl (I := I) (M := M) g v) =
      chartPushedPartialCLM (I := I) (M := M) g α j hLip v := by
  unfold H1ComplPartialCLM
  exact ContinuousLinearMap.extend_eq
    (chartPushedPartialCLM (I := I) (M := M) g α j hLip)
    (e := smoothToH1Compl (I := I) (M := M) g)
    (denseRange_smoothToH1Compl_local (I := I) (M := M) g)
    (isUniformInducing_smoothToH1Compl_local (I := I) (M := M) g) v

noncomputable def chartPushedWeakPartialLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j)
    (u_h : H1Compl g) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  H1ComplPartialCLM (I := I) (M := M) g α j hLip u_h

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedWeakPartialLp_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j)
    (v : SmoothScalar g) :
    chartPushedWeakPartialLp (I := I) (M := M) g α j hLip
        (smoothToH1Compl (I := I) (M := M) g v) =
      chartPushedPartialLp (I := I) (M := M) g α j v
        (chartPushedPartial_memLp (I := I) (M := M) g α j v) := by
  unfold chartPushedWeakPartialLp
  rw [H1ComplPartialCLM_smoothToH1Compl]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedWeakPartialLp_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (hLip : ChartPushedPartialLipschitz (I := I) (M := M) g α j) :
    Continuous (chartPushedWeakPartialLp (I := I) (M := M) g α j hLip) := by
  unfold chartPushedWeakPartialLp
  exact (H1ComplPartialCLM (I := I) (M := M) g α j hLip).continuous

end H1ComplWeakPartialLimit
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/WeakPartialLimit.lean ======
