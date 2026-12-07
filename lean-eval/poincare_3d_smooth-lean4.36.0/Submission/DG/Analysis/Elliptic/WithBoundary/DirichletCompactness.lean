-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/WithBoundary/Chart/Banach.lean, DifferentialGeometry/Geometry/Operator/WithBoundary/GradientGlobalSection.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Intrinsic/EquivalenceReverse.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/HigherOrder.lean, DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/Rellich.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.NullSubmodule
import Mathlib.Analysis.Normed.Group.Uniform
import Submission.DG.Analysis.Sobolev.WithBoundary.Chart.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Geometry.Operator.WithBoundary.Gradient
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
import Submission.DG.Geometry.Boundary.Model.EuclideanHalfSpace
import Submission.DG.Geometry.Operator.Gradient.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Submission.DG.Analysis.Sobolev.WithBoundary.Intrinsic.Algebra
import Submission.DG.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import Submission.DG.Geometry.Operator.WithBoundary.GradientContinuity
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Submission.DG.External.DeGiorgi.SobolevSpace
import Submission.DG.Analysis.Sobolev.Tools.Mollification.Kernel
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global
import Submission.DG.External.DeGiorgi.BallExtensionEstimates
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletH1Compl

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Chart/Banach.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

def wkpNormChartReal
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (u : M → ℝ) : ℝ :=
  (wkpNormChart (n := n) (M := M) k p u).toReal

@[simp]
lemma wkpNormChartReal_def
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (u : M → ℝ) :
    wkpNormChartReal (n := n) (M := M) k p u =
      (wkpNormChart (n := n) (M := M) k p u).toReal := rfl

lemma wkpNormChartReal_nonneg
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (u : M → ℝ) :
    0 ≤ wkpNormChartReal (n := n) (M := M) k p u :=
  ENNReal.toReal_nonneg

lemma wkpNormChartReal_zero
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    wkpNormChartReal (n := n) (M := M) k p (fun _ : M => (0 : ℝ)) = 0 := by
  unfold wkpNormChartReal
  rw [wkpNormChart_zero_fun (n := n) (M := M) hp]
  simp

lemma wkpNormChartReal_add_le
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u v : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) k p u)
    (hv : MemWkpChart (n := n) (M := M) k p v) :
    wkpNormChartReal (n := n) (M := M) k p (fun x => u x + v x) ≤
      wkpNormChartReal (n := n) (M := M) k p u +
        wkpNormChartReal (n := n) (M := M) k p v := by
  unfold wkpNormChartReal
  have hu_lt : wkpNormChart (n := n) (M := M) k p u < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp hu
  have hv_lt : wkpNormChart (n := n) (M := M) k p v < ⊤ :=
    wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp hv
  have hu_ne : wkpNormChart (n := n) (M := M) k p u ≠ ⊤ := hu_lt.ne
  have hv_ne : wkpNormChart (n := n) (M := M) k p v ≠ ⊤ := hv_lt.ne
  have hSum_le := wkpNormChart_add_le (n := n) (M := M) hp hu hv
  have hRHS_ne : wkpNormChart (n := n) (M := M) k p u +
      wkpNormChart (n := n) (M := M) k p v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hu_ne, hv_ne⟩
  have hToReal := ENNReal.toReal_mono hRHS_ne hSum_le
  rw [ENNReal.toReal_add hu_ne hv_ne] at hToReal
  exact hToReal

lemma wkpNormChartReal_const_smul
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ) {u : M → ℝ} (hu : MemWkpChart (n := n) (M := M) k p u) :
    wkpNormChartReal (n := n) (M := M) k p (fun x => c * u x) =
      ‖c‖ * wkpNormChartReal (n := n) (M := M) k p u := by
  unfold wkpNormChartReal
  rw [wkpNormChart_const_smul (n := n) (M := M) hp c hu]
  rw [ENNReal.toReal_mul, toReal_enorm]

def wkpChartFun
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (u : WkpChart (n := n) (M := M) k p hp) : M → ℝ :=
  Subtype.val (α := (M → ℝ))
    (p := fun u => u ∈ wkpChartSubmodule (n := n) (M := M) k p hp) u

lemma wkpChartFun_memWkpChart
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (u : WkpChart (n := n) (M := M) k p hp) :
    MemWkpChart (n := n) (M := M) k p (wkpChartFun u) :=
  Subtype.property
    (α := (M → ℝ))
    (p := fun u => u ∈ wkpChartSubmodule (n := n) (M := M) k p hp) u

@[simp]
lemma wkpChartFun_add
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (u v : WkpChart (n := n) (M := M) k p hp) :
    wkpChartFun (u + v) = fun x => wkpChartFun u x + wkpChartFun v x := by
  ext x
  rfl

@[simp]
lemma wkpChartFun_smul
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (c : ℝ) (u : WkpChart (n := n) (M := M) k p hp) :
    wkpChartFun (c • u) = fun x => c * wkpChartFun u x := by
  ext x
  rfl

instance instNormWkpChart
    [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Norm (WkpChart (n := n) (M := M) k p hp) where
  norm u := (wkpNormChart (n := n) (M := M) k p (wkpChartFun u)).toReal

@[simp]
lemma norm_wkpChart_def
    [T2Space M] [SigmaCompactSpace M]
    {k : ℕ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (u : WkpChart (n := n) (M := M) k p hp) :
    ‖u‖ = (wkpNormChart (n := n) (M := M) k p (wkpChartFun u)).toReal := rfl

private lemma wkpChart_seminormedSpace_core
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    SeminormedSpace.Core ℝ (WkpChart (n := n) (M := M) k p hp) where
  norm_nonneg u := ENNReal.toReal_nonneg
  norm_smul c u := by
    have hu_mem := wkpChartFun_memWkpChart u
    change (wkpNormChart (n := n) (M := M) k p (wkpChartFun (c • u))).toReal =
      ‖c‖ * (wkpNormChart (n := n) (M := M) k p (wkpChartFun u)).toReal
    rw [wkpChartFun_smul]
    rw [wkpNormChart_const_smul (n := n) (M := M) hp c hu_mem]
    rw [ENNReal.toReal_mul, toReal_enorm]
  norm_triangle u v := by
    have hu_mem := wkpChartFun_memWkpChart u
    have hv_mem := wkpChartFun_memWkpChart v
    change (wkpNormChart (n := n) (M := M) k p (wkpChartFun (u + v))).toReal ≤
      (wkpNormChart (n := n) (M := M) k p (wkpChartFun u)).toReal +
        (wkpNormChart (n := n) (M := M) k p (wkpChartFun v)).toReal
    rw [wkpChartFun_add]
    have h_add_le := wkpNormChart_add_le (n := n) (M := M) hp hu_mem hv_mem
    have hu_lt : wkpNormChart (n := n) (M := M) k p (wkpChartFun u) < ⊤ :=
      wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp hu_mem
    have hv_lt : wkpNormChart (n := n) (M := M) k p (wkpChartFun v) < ⊤ :=
      wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp hv_mem
    have hu_ne : wkpNormChart (n := n) (M := M) k p (wkpChartFun u) ≠ ⊤ := hu_lt.ne
    have hv_ne : wkpNormChart (n := n) (M := M) k p (wkpChartFun v) ≠ ⊤ := hv_lt.ne
    have hRHS_ne : wkpNormChart (n := n) (M := M) k p (wkpChartFun u) +
        wkpNormChart (n := n) (M := M) k p (wkpChartFun v) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hu_ne, hv_ne⟩
    have hToReal := ENNReal.toReal_mono hRHS_ne h_add_le
    rw [ENNReal.toReal_add hu_ne hv_ne] at hToReal
    exact hToReal

instance instSeminormedAddCommGroupWkpChart
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    SeminormedAddCommGroup (WkpChart (n := n) (M := M) k p hp) :=
  SeminormedAddCommGroup.ofCore (wkpChart_seminormedSpace_core (n := n) (M := M) k p hp)

instance instNormedSpaceRealWkpChart
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    NormedSpace ℝ (WkpChart (n := n) (M := M) k p hp) where
  norm_smul_le c u := by
    have hu_mem := wkpChartFun_memWkpChart u
    change (wkpNormChart (n := n) (M := M) k p (wkpChartFun (c • u))).toReal ≤
      ‖c‖ * (wkpNormChart (n := n) (M := M) k p (wkpChartFun u)).toReal
    rw [wkpChartFun_smul]
    rw [wkpNormChart_const_smul (n := n) (M := M) hp c hu_mem]
    rw [ENNReal.toReal_mul, toReal_enorm]

def WkpChartQuot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) : Type _ :=
  SeparationQuotient (WkpChart (n := n) (M := M) k p hp)

instance instAddCommGroupWkpChartQuot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    AddCommGroup (WkpChartQuot (n := n) (M := M) k p hp) :=
  inferInstanceAs (AddCommGroup
    (SeparationQuotient (WkpChart (n := n) (M := M) k p hp)))

instance instNormedAddCommGroupWkpChartQuot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    NormedAddCommGroup (WkpChartQuot (n := n) (M := M) k p hp) :=
  inferInstanceAs (NormedAddCommGroup
    (SeparationQuotient (WkpChart (n := n) (M := M) k p hp)))

instance instModuleWkpChartQuot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Module ℝ (WkpChartQuot (n := n) (M := M) k p hp) :=
  inferInstanceAs (Module ℝ
    (SeparationQuotient (WkpChart (n := n) (M := M) k p hp)))

instance instNormedSpaceRealWkpChartQuot
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    NormedSpace ℝ (WkpChartQuot (n := n) (M := M) k p hp) :=
  inferInstanceAs (NormedSpace ℝ
    (SeparationQuotient (WkpChart (n := n) (M := M) k p hp)))

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Chart/Banach.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/WithBoundary/GradientGlobalSection.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
namespace Geometry
namespace Operator
namespace WithBoundary

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private lemma partialDerivWithin_scalarOnE_contMDiffOn_target
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (partialDerivWithin (E := E) (extChartAt I α).target j
        (scalarOnE (I := I) α f))
      (extChartAt I α).target := by
  have hUD : UniqueDiffOn ℝ (extChartAt I α).target :=
    uniqueDiffOn_extChartAt_target (I := I) α
  have hbase : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf
  have hpartial : ContDiffOn ℝ ∞
      (partialDerivWithin (E := E) (extChartAt I α).target j
        (scalarOnE (I := I) α f))
      (extChartAt I α).target :=
    partialDerivWithin_contDiffOn_top_of_uniqueDiffOn (i := j) hbase hUD
  exact hpartial.contMDiffOn

omit [Module.Finite ℝ E] in
private lemma extChartAt_contMDiffOn_chart_source (α : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E) (chartAt H α).source :=
  contMDiffOn_extChartAt

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chart_source_subset_preimage_target (α : M) :
    (chartAt H α).source ⊆
      (extChartAt I α : M → E) ⁻¹' (extChartAt I α).target := by
  intro x hx
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  exact (extChartAt I α).map_source hxsrc

lemma gradChartCoeffWithin_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (gradChartCoeffWithin (I := I) g α f i)
      (chartAt H α).source := by
  classical
  refine contMDiffOn_finsetSum (fun j _ => ?_)
  refine ContMDiffOn.mul ?_ ?_
  · have h1 : ContMDiffOn I 𝓘(ℝ) ∞
        (fun x => chartInvGramMatrix (I := I) g α x i j)
        (trivializationAt E (TangentSpace I) α).baseSet :=
      chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j
    refine h1.mono ?_
    intro x hx
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hx
  · have hpartialM : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (partialDerivWithin (E := E) (extChartAt I α).target j
          (scalarOnE (I := I) α f))
        (extChartAt I α).target :=
      partialDerivWithin_scalarOnE_contMDiffOn_target (I := I) α hf j
    have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E)
        (chartAt H α).source :=
      extChartAt_contMDiffOn_chart_source (I := I) α
    have hsubset : (chartAt H α).source ⊆
        (extChartAt I α : M → E) ⁻¹' (extChartAt I α).target :=
      chart_source_subset_preimage_target (I := I) α
    exact hpartialM.comp hchart hsubset

lemma gradChartLocalWithin_contMDiffOn_total
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (gradChartLocalWithin (I := I) g α f x))
      (chartAt H α).source := by
  classical
  have hcoeff : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞
      (gradChartCoeffWithin (I := I) g α f i)
      (chartAt H α).source :=
    fun i => gradChartCoeffWithin_contMDiffOn (I := I) g α hf i
  have hbasis : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))
      (chartAt H α).source := by
    intro i
    refine (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α i).mono ?_
    intro x hx
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hx
  have hsmul : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (gradChartCoeffWithin (I := I) g α f i x •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))
      (chartAt H α).source := by
    intro i
    exact (hcoeff i).smul_section (hbasis i)
  exact ContMDiffOn.sum_section (fun i _ => hsmul i)

private lemma gradFun_eq_gradChartLocalWithin_on_chart_source
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∀ y ∈ (chartAt H α).source,
      gradFun (I := I) g f y = gradChartLocalWithin (I := I) g α f y := by
  intro y hy
  exact (gradChartLocalWithin_eq_gradFun (I := I) g α hf hy).symm

lemma gradFun_contMDiffOn_chart_source
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (gradFun (I := I) g f x))
      (chartAt H α).source := by
  have hsmooth :=
    gradChartLocalWithin_contMDiffOn_total (I := I) g α hf
  have hcongr := gradFun_eq_gradChartLocalWithin_on_chart_source
    (I := I) g α hf
  refine hsmooth.congr ?_
  intro y hy
  have h := hcongr y hy
  change TotalSpace.mk' E y (gradFun (I := I) g f y) =
    TotalSpace.mk' E y (gradChartLocalWithin (I := I) g α f y)
  rw [h]

theorem gradFun_contMDiff_total
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (gradFun (I := I) g f x)) := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_of_locally_contMDiffOn ?_
  intro x _
  refine ⟨(chartAt H x).source, (chartAt H x).open_source,
    mem_chart_source H x, ?_⟩
  have hsm := gradFun_contMDiffOn_chart_source
    (I := I) g x hf
  have hset_eq : univ ∩ (chartAt H x).source = (chartAt H x).source :=
    Set.univ_inter _
  rw [hset_eq]
  exact hsm

end WithBoundary
end Operator
end Geometry
end DifferentialGeometry

namespace DifferentialGeometry
namespace Geometry
namespace Operator
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

open DifferentialGeometry.Integral.Measure

theorem gradFun_contMDiffSection
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {f : M → ℝ} (hf : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (modelWithCornersEuclideanHalfSpace n)
      (modelWithCornersEuclideanHalfSpace n).tangent ∞
      (fun x : M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x
        (gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x)) :=
  gradFun_contMDiff_total
    (I := modelWithCornersEuclideanHalfSpace n) (M := M) g hf

def gradFunSection
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {f : M → ℝ} (hf : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ f) :
    Cₛ^∞⟮(modelWithCornersEuclideanHalfSpace n);
      EuclideanSpace ℝ (Fin n),
      (TangentSpace (modelWithCornersEuclideanHalfSpace n) : M → Type _)⟯ :=
  ⟨fun x : M => gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x,
    gradFun_contMDiffSection (M := M) (n := n) g hf⟩

@[simp] lemma gradFunSection_apply
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {f : M → ℝ} (hf : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) :
    (gradFunSection (M := M) (n := n) g hf :
      Cₛ^∞⟮(modelWithCornersEuclideanHalfSpace n);
        EuclideanSpace ℝ (Fin n),
        (TangentSpace (modelWithCornersEuclideanHalfSpace n) : M → Type _)⟯) x =
      gradFun (I := modelWithCornersEuclideanHalfSpace n) g f x := rfl

@[simp] lemma gradFunSection_eq_gradGWithBoundary
    (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
    {f : M → ℝ} (hf : ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) :
    (gradFunSection (M := M) (n := n) g hf :
      Cₛ^∞⟮(modelWithCornersEuclideanHalfSpace n);
        EuclideanSpace ℝ (Fin n),
        (TangentSpace (modelWithCornersEuclideanHalfSpace n) : M → Type _)⟯) x =
      gradGWithBoundary (I := modelWithCornersEuclideanHalfSpace n) g f x := rfl

end WithBoundary
end Operator
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Operator/WithBoundary/GradientGlobalSection.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Intrinsic/EquivalenceReverse.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary
namespace EquivalenceReverse

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN'" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuN :=
  WithLp.measurableSpace 2 (Fin n → ℝ)
private local instance : MeasurableSpace EuN' :=
  WithLp.measurableSpace 2 (Fin (Module.finrank ℝ EuN) → ℝ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartPushedRaw_eq_chartSmoothExt_comp_toEuclidean_symm
    (α : M) (f : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
        (I := I_hs) (M := M) α f =
      fun y => chartSmoothExt (n := n) (M := M) α f
        ((toEuclidean (E := EuN)).symm y) := by
  classical
  funext y
  have hy_iff : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I_hs) (M := M) α ↔
      (toEuclidean (E := EuN)).symm y ∈ (extChartAt I_hs α).target := by
    unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨(toEuclidean (E := EuN)).symm y, hy,
        (toEuclidean (E := EuN)).apply_symm_apply y⟩
  by_cases hy : (toEuclidean (E := EuN)).symm y ∈ (extChartAt I_hs α).target
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I_hs) (M := M) α f (hy_iff.mpr hy)]
    unfold chartSmoothExt
    rw [ite_eq_left hy]
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I_hs) (M := M) α f (hy_iff.not.mpr hy)]
    unfold chartSmoothExt
    rw [ite_eq_right hy]

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_eLpNorm_chartSmoothExt_le_const_mul_chartPushedRaw
    (α : M) (p : ℝ≥0∞) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : M → ℝ), Measurable f →
      eLpNorm (chartSmoothExt (n := n) (M := M) α f) p
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
        ENNReal.ofReal A *
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
              (I := I_hs) (M := M) α f)
            p
            ((volume : Measure EuN').restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I_hs) (M := M) α)) := by
  classical
  let e : EuN ≃L[ℝ] EuN' := toEuclidean (E := EuN)
  let μe : Measure EuN := Measure.map (e.symm : EuN' → EuN) (volume : Measure EuN')
  let c : ℝ≥0 := Measure.addHaarScalarFactor μe (volume : Measure EuN)
  let a : ℝ≥0 := c ^ p.toReal⁻¹
  have hc : c ≠ 0 :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      μe (volume : Measure EuN) |>.ne'
  have ha_pos : 0 < a := by
    simp only [a]
    positivity
  refine ⟨((a : ℝ)⁻¹), inv_pos.mpr (by exact_mod_cast ha_pos), ?_⟩
  intro f hf
  let raw : EuN' → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
      (I := I_hs) (M := M) α f
  let ext : EuN → ℝ := chartSmoothExt (n := n) (M := M) α f
  have hraw : raw = fun y => ext (e.symm y) :=
    chartPushedRaw_eq_chartSmoothExt_comp_toEuclidean_symm
      (n := n) (M := M) α f
  have he : MeasurableEmbedding (e.symm : EuN' → EuN) :=
    e.symm.toHomeomorph.measurableEmbedding
  have hfull : eLpNorm raw p (volume : Measure EuN') = eLpNorm ext p μe := by
    rw [hraw]
    change eLpNorm (ext ∘ (e.symm : EuN' → EuN)) p (volume : Measure EuN') =
      eLpNorm ext p (Measure.map (e.symm : EuN' → EuN) (volume : Measure EuN'))
    exact (MeasurableEmbedding.eLpNorm_map_measure
      (μ := (volume : Measure EuN')) (f := (e.symm : EuN' → EuN))
      (g := ext) (p := p) he).symm
  have hμe : μe = c • (volume : Measure EuN) :=
    Measure.isAddLeftInvariant_eq_smul μe (volume : Measure EuN)
  have hraw_support : Function.support raw ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I_hs) (M := M) α := by
    intro y hy
    by_contra hyt
    apply hy
    exact DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I_hs) (M := M) α f hyt
  have hraw_restrict : eLpNorm raw p (volume : Measure EuN') =
      eLpNorm raw p
        ((volume : Measure EuN').restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I_hs) (M := M) α)) := by
    exact (eLpNorm_restrict_eq_of_support_subset
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_measurable
        (I := I_hs) (M := M) α hf).aestronglyMeasurable hraw_support).symm
  have hext_le : eLpNorm ext p
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) ≤
      eLpNorm ext p (volume : Measure EuN) :=
    eLpNorm_mono_measure ext Measure.restrict_le_self
  have ha_ne_zero : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have ha_ne_top : (a : ℝ≥0∞) ≠ ⊤ := by simp
  have hscale : eLpNorm raw p (volume : Measure EuN') =
      (a : ℝ≥0∞) * eLpNorm ext p (volume : Measure EuN) := by
    rw [hfull, hμe, eLpNorm_smul_measure_of_ne_zero' hc]
    rfl
  refine hext_le.trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast ha_pos), ENNReal.ofReal_coe_nnreal]
  calc
    eLpNorm ext p volume =
        (a : ℝ≥0∞)⁻¹ * ((a : ℝ≥0∞) * eLpNorm ext p volume) :=
      (ENNReal.inv_mul_cancel_left ha_ne_zero ha_ne_top).symm
    _ = (a : ℝ≥0∞)⁻¹ * eLpNorm raw p volume := by rw [hscale]
    _ = (a : ℝ≥0∞)⁻¹ * eLpNorm raw p
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I_hs) (M := M) α)) := by rw [hraw_restrict]

private noncomputable def chartTargetUnitFiber
    (α : M) (i : Fin n) (x : M) : TangentSpace I_hs x :=
  (trivializationAt EuN (TangentSpace I_hs) α).symm x
    (EuclideanSpace.single i (1 : ℝ))

omit [T2Space M] [CompactSpace M] in
private lemma chartTargetUnitFiber_smoothOn
    (α : M) (i : Fin n) :
    ContMDiffOn I_hs ((modelWithCornersEuclideanHalfSpace n).prod 𝓘(ℝ, EuN)) ∞
      (fun x : M => TotalSpace.mk' EuN x
        (chartTargetUnitFiber (n := n) (M := M) α i x))
      (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
  set v : EuN := EuclideanSpace.single i (1 : ℝ) with hv_def
  have hiff :=
    (trivializationAt EuN (TangentSpace I_hs) α).contMDiffOn_section_baseSet_iff
      (IB := I_hs) (n := ∞)
      (s := fun x : M => (trivializationAt EuN (TangentSpace I_hs) α).symm x v)
  refine hiff.mpr ?_
  have hc : ContMDiffOn I_hs 𝓘(ℝ, EuN) ∞ (fun _ : M => v)
      (trivializationAt EuN (TangentSpace I_hs) α).baseSet :=
    contMDiffOn_const
  refine hc.congr ?_
  intro x hx
  exact congrArg Prod.snd
    ((trivializationAt EuN (TangentSpace I_hs) α).apply_mk_symm hx v)

omit [T2Space M] [CompactSpace M] in
private lemma g_inner_chartTargetUnitFiber_continuousOn
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    (α : M) (i : Fin n) :
    ContinuousOn
      (fun x : M => g.inner x
        (chartTargetUnitFiber (n := n) (M := M) α i x)
        (chartTargetUnitFiber (n := n) (M := M) α i x))
      (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
  have hg : ContMDiffOn I_hs
      ((modelWithCornersEuclideanHalfSpace n).prod 𝓘(ℝ, EuN →L[ℝ] EuN →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (EuN →L[ℝ] EuN →L[ℝ] ℝ)
        (E := fun y => TangentSpace I_hs y →L[ℝ] TangentSpace I_hs y →L[ℝ] ℝ)
        b (g.inner b))
      (trivializationAt EuN (TangentSpace I_hs) α).baseSet :=
    g.contMDiff.contMDiffOn
  have hv := chartTargetUnitFiber_smoothOn (n := n) (M := M) α i
  have happ : ContMDiffOn I_hs
      ((modelWithCornersEuclideanHalfSpace n).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M =>
        (⟨x, g.inner x
          (chartTargetUnitFiber (n := n) (M := M) α i x)
          (chartTargetUnitFiber (n := n) (M := M) α i x)⟩ :
          TotalSpace ℝ (Bundle.Trivial M ℝ)))
      (trivializationAt EuN (TangentSpace I_hs) α).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := EuN) (F₂ := EuN) (F₃ := ℝ)
      (b := fun x : M => x) hg hv hv
  intro x hx
  have hpx := happ x hx
  rw [Bundle.contMDiffWithinAt_totalSpace] at hpx
  exact hpx.2.continuousWithinAt

private lemma exists_chartTargetUnitFiber_sq_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ tsupport
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ),
      ∀ i : Fin n,
        g.inner x
          (chartTargetUnitFiber (n := n) (M := M) α i x)
          (chartTargetUnitFiber (n := n) (M := M) α i x) ≤ B := by
  classical
  set K : Set M := tsupport
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hK_def
  let F : M → ℝ := fun x => ∑ i : Fin n,
    g.inner x
      (chartTargetUnitFiber (n := n) (M := M) α i x)
      (chartTargetUnitFiber (n := n) (M := M) α i x)
  have hK_compact : IsCompact K := (isClosed_tsupport _).isCompact
  have hK_base : K ⊆ (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
    intro x hx
    rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source]
    exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α hx
  have hF_cont : ContinuousOn F K := by
    apply continuousOn_finsetSum
    intro i _
    exact (g_inner_chartTargetUnitFiber_continuousOn
      (n := n) (M := M) g α i).mono hK_base
  by_cases hK_ne : K.Nonempty
  · obtain ⟨B, hB⟩ := (hK_compact.image_of_continuousOn hF_cont).bddAbove
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hF_nonneg : ∀ x : M, 0 ≤ F x := by
      intro x
      exact Finset.sum_nonneg (fun i _ => by
        by_cases hi : chartTargetUnitFiber (n := n) (M := M) α i x = 0
        · rw [hi, (g.inner x).map_zero]
          change (0 : ℝ) ≤ (0 : TangentSpace I_hs x →L[ℝ] ℝ) 0
          simp
        · exact (g.pos x _ hi).le)
    have hB_nonneg : 0 ≤ B := (hF_nonneg x₀).trans (hB ⟨x₀, hx₀, rfl⟩)
    refine ⟨B, hB_nonneg, ?_⟩
    intro x hx i
    have hterm_nonneg : ∀ j : Fin n, 0 ≤ g.inner x
        (chartTargetUnitFiber (n := n) (M := M) α j x)
        (chartTargetUnitFiber (n := n) (M := M) α j x) := by
      intro j
      by_cases hj : chartTargetUnitFiber (n := n) (M := M) α j x = 0
      · rw [hj, (g.inner x).map_zero]
        change (0 : ℝ) ≤ (0 : TangentSpace I_hs x →L[ℝ] ℝ) 0
        simp
      · exact (g.pos x _ hj).le
    refine (Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin n => g.inner x
        (chartTargetUnitFiber (n := n) (M := M) α j x)
        (chartTargetUnitFiber (n := n) (M := M) α j x))
      (fun j _ => hterm_nonneg j) (Finset.mem_univ i)).trans ?_
    exact hB ⟨x, hx, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨0, le_rfl, ?_⟩
    intro x hx
    rw [hK_ne] at hx
    exact (Set.notMem_empty x hx).elim

private lemma exists_sqrt_g_inner_gradFun_pou_mul_le_uniform
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
      ∀ x : M,
        Real.sqrt
            (g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
                (fun y : M =>
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                    : C^∞⟮I_hs, M; ℝ⟯) y * u y) x)
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
                (fun y : M =>
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                    : C^∞⟮I_hs, M; ℝ⟯) y * u y) x)) ≤
          K *
            (|u x| + Real.sqrt
              (g.inner x
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x))) := by
  classical
  set ρ : C^∞⟮I_hs, M; ℝ⟯ :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α with hρ_def
  have hρ_norm_cont : Continuous (fun x : M => Real.sqrt
      (g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
          ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
          ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x))) :=
    Real.continuous_sqrt.comp
      (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
        (M := M) g ρ.contMDiff ρ.contMDiff)
  obtain ⟨Kρ, hKρ_nonneg, hKρ_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.exists_continuous_sup_of_compactSpace
      (M := M) hρ_norm_cont (fun _ => Real.sqrt_nonneg _)
  set K : ℝ := max 1 Kρ with hK_def
  have hK_nonneg : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  refine ⟨K, hK_nonneg, ?_⟩
  intro u hu x
  have hρ_diff : MDifferentiableAt I_hs 𝓘(ℝ, ℝ)
      ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x :=
    ρ.contMDiff.mdifferentiableAt (by simp)
  have hu_diff : MDifferentiableAt I_hs 𝓘(ℝ, ℝ) u x :=
    hu.mdifferentiableAt (by simp)
  have hgrad :=
    DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.gradFun_mul_pointwise
      (I := I_hs) g (ρ := (ρ : M → ℝ)) (u := u) hρ_diff hu_diff
  rw [hgrad]
  set gu : TangentSpace I_hs x :=
    DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x
  set gρ : TangentSpace I_hs x :=
    DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
      ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x
  have hρ_abs : |((ρ : M → ℝ) x)| ≤ 1 :=
    DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.abs_chartAtlasPOU_le_one
      (I := I_hs) (M := M) α x
  have hgu_nonneg : 0 ≤ Real.sqrt (g.inner x gu gu) := Real.sqrt_nonneg _
  have hu_abs_nonneg : 0 ≤ |u x| := abs_nonneg _
  have hterm_u : |((ρ : M → ℝ) x)| * Real.sqrt (g.inner x gu gu) ≤
      Real.sqrt (g.inner x gu gu) := by
    calc
      |((ρ : M → ℝ) x)| * Real.sqrt (g.inner x gu gu) ≤
          1 * Real.sqrt (g.inner x gu gu) :=
        mul_le_mul_of_nonneg_right hρ_abs hgu_nonneg
      _ = Real.sqrt (g.inner x gu gu) := one_mul _
  have hterm_ρ : |u x| * Real.sqrt (g.inner x gρ gρ) ≤ |u x| * Kρ :=
    mul_le_mul_of_nonneg_left (hKρ_bound x) hu_abs_nonneg
  have hgu_scale : Real.sqrt (g.inner x gu gu) ≤
      K * Real.sqrt (g.inner x gu gu) := by
    simpa [K] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Kρ) hgu_nonneg
  have hu_scale : Kρ * |u x| ≤ K * |u x| :=
    mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Kρ) hu_abs_nonneg
  calc
    Real.sqrt
        (g.inner x
          (((ρ : M → ℝ) x) • gu + u x • gρ)
          (((ρ : M → ℝ) x) • gu + u x • gρ)) ≤
      Real.sqrt (g.inner x (((ρ : M → ℝ) x) • gu) (((ρ : M → ℝ) x) • gu)) +
        Real.sqrt (g.inner x (u x • gρ) (u x • gρ)) :=
      DifferentialGeometry.Geometry.Riemannian.sqrt_inner_add_le
        (I := I_hs) g x _ _
    _ = |((ρ : M → ℝ) x)| * Real.sqrt (g.inner x gu gu) +
        |u x| * Real.sqrt (g.inner x gρ gρ) := by
      rw [DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul,
        DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul]
    _ ≤ Real.sqrt (g.inner x gu gu) + |u x| * Kρ :=
      add_le_add hterm_u hterm_ρ
    _ = Real.sqrt (g.inner x gu gu) + Kρ * |u x| := by ring
    _ ≤ K * Real.sqrt (g.inner x gu gu) + K * |u x| :=
      add_le_add hgu_scale hu_scale
    _ = K * (|u x| + Real.sqrt (g.inner x gu gu)) := by ring

omit [T2Space M] [CompactSpace M] in
private lemma mfderiv_extChartAt_apply_triv_symm
    (α : M) {x : M} (hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source)
    (v : EuN) :
    mfderiv I_hs 𝓘(ℝ, EuN) (extChartAt I_hs α) x
      ((trivializationAt EuN (TangentSpace I_hs) α).symm x v) = v := by
  have hbase : x ∈ (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
    rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source]
    exact hx
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt
    (𝕜 := ℝ) (I := I_hs) (x₀ := α) (x := x) hx]
  have hsymm : (trivializationAt EuN (TangentSpace I_hs) α).symm x v =
      ((trivializationAt EuN (TangentSpace I_hs) α).symmL ℝ x :
        EuN →L[ℝ] TangentSpace I_hs x) v :=
    (Trivialization.symmL_apply
      (trivializationAt EuN (TangentSpace I_hs) α) hbase v).symm
  rw [hsymm]
  exact Trivialization.continuousLinearMapAt_symmL
    (R := ℝ) (trivializationAt EuN (TangentSpace I_hs) α) hbase v

omit [T2Space M] [CompactSpace M] in
private lemma mfderiv_triv_symm_const_eq_fderiv_scalarOnE
    (α : M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I_hs 𝓘(ℝ, ℝ) f x)
    (hx_chart : x ∈ (chartAt (EuclideanHalfSpace n) α).source)
    (hx_int : extChartAt I_hs α x ∈ interior (extChartAt I_hs α).target)
    (v : EuN) :
    mfderiv I_hs 𝓘(ℝ, ℝ) f x
        ((trivializationAt EuN (TangentSpace I_hs) α).symm x v) =
      fderiv ℝ
        (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
          (I := I_hs) α f) (extChartAt I_hs α x) v := by
  classical
  set φ := extChartAt I_hs α
  have hx_source : x ∈ φ.source := by
    rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs)]
    exact hx_chart
  have hcomp_eq : ∀ᶠ y in 𝓝 x, f y =
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f) (φ y) := by
    have hsource_nhd : φ.source ∈ 𝓝 x :=
      (isOpen_extChartAt_source (I := I_hs) α).mem_nhds hx_source
    filter_upwards [hsource_nhd] with y hy
    rw [DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_def,
      φ.left_inv hy]
  have hcongr : f =ᶠ[𝓝 x]
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f) ∘ φ := hcomp_eq
  have hmfderiv_congr : mfderiv I_hs 𝓘(ℝ, ℝ) f x =
      mfderiv I_hs 𝓘(ℝ, ℝ)
        ((DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
          (I := I_hs) α f) ∘ φ) x :=
    Filter.EventuallyEq.mfderiv_eq hcongr
  rw [hmfderiv_congr]
  have hφ_mdiff : MDifferentiableAt I_hs 𝓘(ℝ, EuN) φ x :=
    mdifferentiableAt_extChartAt (I := I_hs) (x := α) hx_chart
  have hφ_symm_mdiff : MDifferentiableAt 𝓘(ℝ, EuN) I_hs φ.symm (φ x) := by
    have hsmooth : ContMDiffOn 𝓘(ℝ, EuN) I_hs ∞ φ.symm φ.target :=
      contMDiffOn_extChartAt_symm (I := I_hs) α
    have htarget_nhd : φ.target ∈ 𝓝 (φ x) :=
      mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset
    exact (hsmooth (φ x) (interior_subset hx_int)).contMDiffAt htarget_nhd
      |>.mdifferentiableAt (by simp)
  have hsymm : φ.symm (φ x) = x := φ.left_inv hx_source
  have hf_symm : MDifferentiableAt I_hs 𝓘(ℝ, ℝ) f (φ.symm (φ x)) := by
    rw [hsymm]
    exact hf
  have hf_comp_symm : MDifferentiableAt 𝓘(ℝ, EuN) 𝓘(ℝ, ℝ)
      (f ∘ φ.symm) (φ x) :=
    hf_symm.comp (φ x) hφ_symm_mdiff
  have hscalar_eq :
      DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f = f ∘ φ.symm := by
    funext y
    rfl
  have hscalar_mdiff : MDifferentiableAt 𝓘(ℝ, EuN) 𝓘(ℝ, ℝ)
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f) (φ x) := by
    rw [hscalar_eq]
    exact hf_comp_symm
  have hchain :
      mfderiv I_hs 𝓘(ℝ, ℝ)
          ((DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
            (I := I_hs) α f) ∘ φ) x =
        (mfderiv 𝓘(ℝ, EuN) 𝓘(ℝ, ℝ)
          (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
            (I := I_hs) α f) (φ x)).comp
          (mfderiv I_hs 𝓘(ℝ, EuN) φ x) :=
    mfderiv_comp x hscalar_mdiff hφ_mdiff
  rw [hchain]
  rw [show mfderiv 𝓘(ℝ, EuN) 𝓘(ℝ, ℝ)
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f) (φ x) =
      fderiv ℝ
        (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
          (I := I_hs) α f) (φ x) from
    mfderiv_eq_fderiv (𝕜 := ℝ)
      (f := DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f)]
  change (fderiv ℝ
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f) (φ x))
      ((mfderiv I_hs 𝓘(ℝ, EuN) φ x)
        ((trivializationAt EuN (TangentSpace I_hs) α).symm x v)) =
    (fderiv ℝ
      (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f) (φ x)) v
  rw [mfderiv_extChartAt_apply_triv_symm
    (n := n) (M := M) α hx_chart v]

omit [T2Space M] [CompactSpace M] in
private lemma fderiv_chartSmoothExt_apply_eq_inner_gradFun
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f)
    {y : EuN} (hy : y ∈ interior (extChartAt I_hs α).target) (i : Fin n) :
    let x := (extChartAt I_hs α).symm y
    (fderiv ℝ (chartSmoothExt (n := n) (M := M) α f) y)
        (EuclideanSpace.single i 1) =
      g.inner x (DifferentialGeometry.Geometry.Operator.gradFun
        (I := I_hs) g f x)
        (chartTargetUnitFiber (n := n) (M := M) α i x) := by
  classical
  intro x
  have hy_target : y ∈ (extChartAt I_hs α).target := interior_subset hy
  have hx_source : x ∈ (extChartAt I_hs α).source :=
    (extChartAt I_hs α).map_target hy_target
  have hx_chart : x ∈ (chartAt (EuclideanHalfSpace n) α).source := by
    rw [← DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hx_source
  have hxy : extChartAt I_hs α x = y :=
    (extChartAt I_hs α).right_inv hy_target
  have heq : chartSmoothExt (n := n) (M := M) α f =ᶠ[𝓝 y]
      DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
        (I := I_hs) α f := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    unfold chartSmoothExt DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE
    rw [ite_eq_left (interior_subset hz)]
  rw [heq.fderiv_eq]
  rw [DifferentialGeometry.Geometry.Operator.inner_gradFun
    (I := I_hs) g f x
      (chartTargetUnitFiber (n := n) (M := M) α i x)]
  have hfactor := mfderiv_triv_symm_const_eq_fderiv_scalarOnE
    (n := n) (M := M) α (hf.mdifferentiableAt (by simp)) hx_chart
      (by rw [hxy]; exact hy) (EuclideanSpace.single i 1)
  rw [hxy] at hfactor
  exact hfactor.symm

private lemma exists_abs_fderiv_chartSmoothExt_pou_mul_le_indicator
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
      ∀ (i : Fin n) {y : EuN}, y ∈ interior (extChartAt I_hs α).target →
        |(fderiv ℝ
          (chartSmoothExt (n := n) (M := M) α
            (fun z : M =>
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) z * u z)) y)
          (EuclideanSpace.single i 1)| ≤
        K * chartSmoothExt (n := n) (M := M) α
          (Set.indicator
            (tsupport
              ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ))
            (fun x : M => |u x| + Real.sqrt
              (g.inner x
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))) y := by
  classical
  obtain ⟨B, hB_nonneg, hB_bound⟩ :=
    exists_chartTargetUnitFiber_sq_bound (n := n) (M := M) g α
  obtain ⟨Kgrad, hKgrad_nonneg, hKgrad_bound⟩ :=
    exists_sqrt_g_inner_gradFun_pou_mul_le_uniform (n := n) (M := M) g α
  refine ⟨Kgrad * Real.sqrt B,
    mul_nonneg hKgrad_nonneg (Real.sqrt_nonneg _), ?_⟩
  intro u hu i y hy
  set ρ : C^∞⟮I_hs, M; ℝ⟯ :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α with hρ_def
  set Kα : Set M := tsupport ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hKα_def
  set v : M → ℝ := fun x : M => |u x| + Real.sqrt
    (g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)) with hv_def
  set f : M → ℝ := fun z : M => (ρ : M → ℝ) z * u z with hf_def
  set x : M := (extChartAt I_hs α).symm y with hx_def
  have hf_smooth : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f := ρ.contMDiff.mul hu
  have hderiv := fderiv_chartSmoothExt_apply_eq_inner_gradFun
    (n := n) (M := M) g α hf_smooth hy i
  dsimp only at hderiv
  change |(fderiv ℝ (chartSmoothExt (n := n) (M := M) α f) y)
      (EuclideanSpace.single i 1)| ≤
    Kgrad * Real.sqrt B * chartSmoothExt (n := n) (M := M) α
      (Set.indicator Kα v) y
  rw [hderiv]
  by_cases hxK : x ∈ Kα
  · have hCS :=
      DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt
        (I := I_hs) g x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g f x)
          (chartTargetUnitFiber (n := n) (M := M) α i x)
    have hgrad : Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g f x)
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g f x)) ≤
        Kgrad * v x := by
      simpa [f, v, ρ] using hKgrad_bound hu x
    have hframe : Real.sqrt
        (g.inner x
          (chartTargetUnitFiber (n := n) (M := M) α i x)
          (chartTargetUnitFiber (n := n) (M := M) α i x)) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt (hB_bound x hxK i)
    have hv_nonneg : 0 ≤ v x := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    calc
      |g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g f x)
          (chartTargetUnitFiber (n := n) (M := M) α i x)| ≤
          Real.sqrt
              (g.inner x
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g f x)
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g f x)) *
            Real.sqrt
              (g.inner x
                (chartTargetUnitFiber (n := n) (M := M) α i x)
                (chartTargetUnitFiber (n := n) (M := M) α i x)) := hCS
      _ ≤ (Kgrad * v x) *
            Real.sqrt
              (g.inner x
                (chartTargetUnitFiber (n := n) (M := M) α i x)
                (chartTargetUnitFiber (n := n) (M := M) α i x)) :=
        mul_le_mul_of_nonneg_right hgrad (Real.sqrt_nonneg _)
      _ ≤ (Kgrad * v x) * Real.sqrt B :=
        mul_le_mul_of_nonneg_left hframe (mul_nonneg hKgrad_nonneg hv_nonneg)
      _ = Kgrad * Real.sqrt B *
          chartSmoothExt (n := n) (M := M) α (Set.indicator Kα v) y := by
        simp only [chartSmoothExt, ite_eq_left (interior_subset hy),
          Set.indicator_of_mem hxK, x]
        ring
  · have hf_supp : tsupport f ⊆ Kα := by
      have heq : f = fun z : M => (ρ : M → ℝ) z • u z := by
        funext z
        simp [f, smul_eq_mul]
      rw [heq]
      exact tsupport_smul_subset_left
        (f := fun z : M => (ρ : M → ℝ) z) (g := u)
    have hx_off : x ∉ tsupport f := fun hx => hxK (hf_supp hx)
    have heqz : f =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx_off] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hmfd : mfderiv I_hs 𝓘(ℝ, ℝ) f x = 0 := by
      rw [heqz.mfderiv_eq]
      exact mfderiv_const (I := I_hs) (I' := 𝓘(ℝ, ℝ)) (x := x) (c := (0 : ℝ))
    have hgrad_zero : DifferentialGeometry.Geometry.Operator.gradFun
        (I := I_hs) g f x = 0 :=
      DifferentialGeometry.Geometry.Operator.gradFun_eq_zero_of_mfderiv_eq_zero
        g f hmfd
    rw [hgrad_zero, (g.inner x).map_zero]
    rw [zero_apply, abs_zero]
    refine mul_nonneg (mul_nonneg hKgrad_nonneg (Real.sqrt_nonneg _)) ?_
    rw [chartSmoothExt, ite_eq_left (interior_subset hy), Set.indicator_of_notMem hxK]

private lemma exists_eLpNorm_fderiv_chartSmoothExt_apply_le_const_mul
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
      ∀ i : Fin n,
        eLpNorm
            (fun y : EuN =>
              (fderiv ℝ
                (chartSmoothExt (n := n) (M := M) α
                  (fun z : M =>
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                      : C^∞⟮I_hs, M; ℝ⟯) z * u z)) y)
                (EuclideanSpace.single i 1))
            2
            (volume.restrict
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
                (chartTargetEuclid (n := n) (M := M) α))) ≤
          ENNReal.ofReal C *
            (eLpNorm u 2
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
              eLpNorm
                (fun x : M => Real.sqrt
                  (g.inner x
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
                2
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  I_hs M g)) := by
  classical
  set ρ : C^∞⟮I_hs, M; ℝ⟯ :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α with hρ_def
  set Kα : Set M := tsupport ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hKα_def
  have hKα_compact : IsCompact Kα := (isClosed_tsupport _).isCompact
  have hKα_sub : Kα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  obtain ⟨K, hK_nonneg, hK_bound⟩ :=
    exists_abs_fderiv_chartSmoothExt_pou_mul_le_indicator
      (n := n) (M := M) g α
  obtain ⟨A, hA_pos, hA_bound⟩ :=
    exists_eLpNorm_chartSmoothExt_le_const_mul_chartPushedRaw
      (n := n) (M := M) α 2
  obtain ⟨D, hD_pos, hD_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform_of_subset
        (I := I_hs) (M := M) g α hKα_compact hKα_sub (p := (2 : ℝ≥0∞))
          (by norm_num) (by norm_num)
  refine ⟨K * A * D,
    mul_nonneg (mul_nonneg hK_nonneg hA_pos.le) hD_pos.le, ?_⟩
  intro u hu i
  set v : M → ℝ := fun x : M => |u x| + Real.sqrt
    (g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)) with hv_def
  set vα : M → ℝ := Set.indicator Kα v with hvα_def
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_sub : IntΩ ⊆ interior (extChartAt I_hs α).target := by
    apply interior_maximal _ hIntΩ_open
    intro y hy
    rw [hIntΩ_def, interiorHalfSpace_chartTargetEuclid_eq
      (n := n) (M := M)] at hy
    exact hy.1
  have hv_meas : Measurable v := by
    have hu_abs : Measurable (fun x : M => |u x|) := hu.continuous.measurable.abs
    have hgrad_cont : Continuous (fun x : M => Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x))) :=
      Real.continuous_sqrt.comp
        (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
          (M := M) g hu hu)
    exact hu_abs.add hgrad_cont.measurable
  have hvα_meas : Measurable vα :=
    Measurable.indicator hv_meas (isClosed_tsupport _).measurableSet
  have hvα_supp : tsupport vα ⊆ Kα := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hxK
    apply hx
    change (Set.indicator Kα v) x = 0
    rw [Set.indicator_of_notMem hxK]
  have hpoint : ∀ᵐ y ∂(volume.restrict IntΩ),
      ‖(fderiv ℝ
          (chartSmoothExt (n := n) (M := M) α
            (fun z : M => (ρ : M → ℝ) z * u z)) y)
          (EuclideanSpace.single i 1)‖ ≤
        K * chartSmoothExt (n := n) (M := M) α vα y := by
    filter_upwards [ae_restrict_mem hIntΩ_open.measurableSet] with y hy
    have hraw := hK_bound hu i (hIntΩ_sub hy)
    rw [Real.norm_eq_abs]
    simpa [ρ, Kα, v, vα, IntΩ] using hraw
  have hmono :
      eLpNorm
          (fun y : EuN =>
            (fderiv ℝ
              (chartSmoothExt (n := n) (M := M) α
                (fun z : M => (ρ : M → ℝ) z * u z)) y)
              (EuclideanSpace.single i 1))
          2 (volume.restrict IntΩ) ≤
        eLpNorm
          (fun y : EuN => K * chartSmoothExt (n := n) (M := M) α vα y)
          2 (volume.restrict IntΩ) :=
    eLpNorm_mono_ae_real (by
      have hf_smooth : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞
          (fun z : M => (ρ : M → ℝ) z * u z) := ρ.contMDiff.mul hu
      have hgrad_section : ContMDiffOn I_hs
          ((modelWithCornersEuclideanHalfSpace n).prod 𝓘(ℝ, EuN)) ∞
          (fun x : M => TotalSpace.mk' EuN x
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
              (fun z : M => (ρ : M → ℝ) z * u z) x))
          (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
        rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source]
        exact DifferentialGeometry.Geometry.Operator.WithBoundary.gradFun_contMDiffOn_chart_source
          (I := I_hs) (M := M) g α hf_smooth
      have hg : ContMDiffOn I_hs
          ((modelWithCornersEuclideanHalfSpace n).prod
            𝓘(ℝ, EuN →L[ℝ] EuN →L[ℝ] ℝ)) ∞
          (fun b : M => TotalSpace.mk' (EuN →L[ℝ] EuN →L[ℝ] ℝ)
            (E := fun y => TangentSpace I_hs y →L[ℝ] TangentSpace I_hs y →L[ℝ] ℝ)
            b (g.inner b))
          (trivializationAt EuN (TangentSpace I_hs) α).baseSet :=
        g.contMDiff.contMDiffOn
      have hv := chartTargetUnitFiber_smoothOn (n := n) (M := M) α i
      have happ : ContMDiffOn I_hs
          ((modelWithCornersEuclideanHalfSpace n).prod 𝓘(ℝ, ℝ)) ∞
          (fun x : M =>
            (⟨x, g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
                (fun z : M => (ρ : M → ℝ) z * u z) x)
              (chartTargetUnitFiber (n := n) (M := M) α i x)⟩ :
              TotalSpace ℝ (Bundle.Trivial M ℝ)))
          (trivializationAt EuN (TangentSpace I_hs) α).baseSet :=
        ContMDiffOn.clm_bundle_apply₂ (F₁ := EuN) (F₂ := EuN) (F₃ := ℝ)
          (b := fun x : M => x) hg hgrad_section hv
      have hinner : ContinuousOn
          (fun x : M => g.inner x
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g
              (fun z : M => (ρ : M → ℝ) z * u z) x)
            (chartTargetUnitFiber (n := n) (M := M) α i x))
          (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
        intro x hx
        have hpx := happ x hx
        rw [Bundle.contMDiffWithinAt_totalSpace] at hpx
        exact hpx.2.continuousWithinAt
      have hxy : ContinuousOn
          (fun y : EuN => (extChartAt I_hs α).symm y) IntΩ := by
        exact (continuousOn_extChartAt_symm (I := I_hs) α).mono (fun y hy =>
          interior_subset (hIntΩ_sub hy))
      have hmap : ∀ y ∈ IntΩ,
          (extChartAt I_hs α).symm y ∈
            (trivializationAt EuN (TangentSpace I_hs) α).baseSet := by
        intro y hy
        rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source]
        have hy' := hIntΩ_sub hy
        rw [← DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
          (I := I_hs) (M := M)]
        exact (extChartAt I_hs α).map_target (interior_subset hy')
      have hcomp := hinner.comp hxy hmap
      have hleft_cont : ContinuousOn
          (fun y : EuN =>
            (fderiv ℝ
              (chartSmoothExt (n := n) (M := M) α
                (fun z : M => (ρ : M → ℝ) z * u z)) y)
              (EuclideanSpace.single i 1)) IntΩ := by
        refine hcomp.congr ?_
        intro y hy
        have hform := fderiv_chartSmoothExt_apply_eq_inner_gradFun
          (n := n) (M := M) g α hf_smooth (hIntΩ_sub hy) i
        dsimp only at hform
        exact hform
      exact (hleft_cont.aemeasurable hIntΩ_open.measurableSet).aestronglyMeasurable)
      hpoint
  refine hmono.trans ?_
  have hpull :
      eLpNorm
          (fun y : EuN => K * chartSmoothExt (n := n) (M := M) α vα y)
          2 (volume.restrict IntΩ) =
        ENNReal.ofReal K *
          eLpNorm (chartSmoothExt (n := n) (M := M) α vα)
            2 (volume.restrict IntΩ) := by
    have heq : (fun y : EuN => K * chartSmoothExt (n := n) (M := M) α vα y) =
        K • chartSmoothExt (n := n) (M := M) α vα := by
      funext y
      change K * _ = K • chartSmoothExt (n := n) (M := M) α vα y
      rw [smul_eq_mul]
    rw [heq, eLpNorm_const_smul]
    rw [Real.enorm_eq_ofReal hK_nonneg]
  rw [hpull]
  have hext := hA_bound vα hvα_meas
  have hraw := hD_bound hvα_meas hvα_supp
  rw [← DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_def
    (I := I_hs) (M := M) g] at hraw
  have hvα_point : ∀ x : M, ‖vα x‖ ≤ |u x| + Real.sqrt
      (g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)) := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hxK : x ∈ Kα
    · rw [hvα_def, Set.indicator_of_mem hxK, hv_def, abs_of_nonneg
        (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    · rw [hvα_def, Set.indicator_of_notMem hxK, abs_zero]
      exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hvα_Lp : eLpNorm vα 2
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) ≤
      eLpNorm u 2
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
        eLpNorm
          (fun x : M => Real.sqrt
            (g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
          2
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) := by
    refine (eLpNorm_mono_real hvα_meas.aestronglyMeasurable hvα_point).trans ?_
    have hu_abs_aesm : AEStronglyMeasurable (fun x : M => |u x|)
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) :=
      hu.continuous.measurable.abs.aestronglyMeasurable
    have hgrad_aesm : AEStronglyMeasurable
        (fun x : M => Real.sqrt
          (g.inner x
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) :=
      (Real.continuous_sqrt.comp
        (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
          (M := M) g hu hu)).aestronglyMeasurable
    refine (eLpNorm_add_le (f := fun x : M => |u x|) (by norm_num)).trans ?_
    have habs : eLpNorm (fun x : M => |u x|) 2
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) =
        eLpNorm u 2
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) := by
      rw [show (fun x : M => |u x|) = fun x : M => ‖u x‖ from by
        funext x
        exact (Real.norm_eq_abs _).symm]
      exact eLpNorm_norm u hu.continuous.measurable.aestronglyMeasurable
    rw [habs]
  calc
    ENNReal.ofReal K *
        eLpNorm (chartSmoothExt (n := n) (M := M) α vα)
          2 (volume.restrict IntΩ) ≤
      ENNReal.ofReal K *
        (ENNReal.ofReal A *
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
              (I := I_hs) (M := M) α vα)
            2
            ((volume : Measure EuN').restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I_hs) (M := M) α))) := by
      gcongr
    _ ≤ ENNReal.ofReal K *
        (ENNReal.ofReal A *
          (ENNReal.ofReal D * eLpNorm vα 2
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
              I_hs M g))) := by
      gcongr
    _ ≤ ENNReal.ofReal K *
        (ENNReal.ofReal A *
          (ENNReal.ofReal D *
            (eLpNorm u 2
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
              eLpNorm
                (fun x : M => Real.sqrt
                  (g.inner x
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
                2
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
                  I_hs M g)))) := by
      gcongr
    _ = ENNReal.ofReal (K * A * D) *
        (eLpNorm u 2
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
          eLpNorm
            (fun x : M => Real.sqrt
              (g.inner x
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
            2
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hK_nonneg hA_pos.le),
        ENNReal.ofReal_mul hK_nonneg]
      ring

theorem exists_eLpNorm_chartPushed_le_const_mul
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : M → ℝ}, Measurable u →
      eLpNorm
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
          p
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
        ENNReal.ofReal C *
          eLpNorm u p
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) := by
  classical
  set ρ : C^∞⟮I_hs, M; ℝ⟯ :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α with hρ_def
  set Kα : Set M := tsupport ((ρ : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hKα_def
  have hKα_compact : IsCompact Kα := (isClosed_tsupport _).isCompact
  have hKα_sub : Kα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α
  obtain ⟨A, hA_pos, hA_bound⟩ :=
    exists_eLpNorm_chartSmoothExt_le_const_mul_chartPushedRaw
      (n := n) (M := M) α p
  obtain ⟨D, hD_pos, hD_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform_of_subset
      (I := I_hs) (M := M) g α hKα_compact hKα_sub (p := p)
        hp_one hp_top
  refine ⟨A * D, mul_nonneg hA_pos.le hD_pos.le, ?_⟩
  intro u hu
  set f : M → ℝ := fun z : M => (ρ : M → ℝ) z * u z with hf_def
  have hf_meas : Measurable f := ρ.contMDiff.continuous.measurable.mul hu
  have hf_supp : tsupport f ⊆ Kα := by
    have heq : f = fun z : M => (ρ : M → ℝ) z • u z := by
      funext z
      simp [f, smul_eq_mul]
    rw [heq]
    exact tsupport_smul_subset_left
      (f := fun z : M => (ρ : M → ℝ) z) (g := u)
  have hext := hA_bound f hf_meas
  have hraw := hD_bound hf_meas hf_supp
  rw [← DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_def
    (I := I_hs) (M := M) g] at hraw
  have hf_Lp : eLpNorm f p
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) ≤
      eLpNorm u p
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) := by
    apply eLpNorm_mono hf_meas.aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hf_def, abs_mul]
    calc
      |(ρ : M → ℝ) x| * |u x| ≤ 1 * |u x| := by
        gcongr
        exact DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.abs_chartAtlasPOU_le_one
          (I := I_hs) (M := M) α x
      _ = |u x| := one_mul _
  have hnorm : eLpNorm
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) p
      (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α))) =
      eLpNorm (chartSmoothExt (n := n) (M := M) α f) p
      (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α))) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
        (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)).measurableSet] with y hy
    have hyt : y ∈ (extChartAt I_hs α).target := hy.1
    simp only [chartSmoothExt, ite_eq_left hyt, chartPushed, f, ρ]
  rw [hnorm]
  calc
    eLpNorm (chartSmoothExt (n := n) (M := M) α f) p
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal A *
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
            (I := I_hs) (M := M) α f)
          p
          ((volume : Measure EuN').restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I_hs) (M := M) α)) := hext
    _ ≤ ENNReal.ofReal A *
        (ENNReal.ofReal D * eLpNorm f p
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)) := by
      gcongr
    _ ≤ ENNReal.ofReal A *
        (ENNReal.ofReal D * eLpNorm u p
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)) := by
      gcongr
    _ = ENNReal.ofReal (A * D) *
        eLpNorm u p
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) := by
      rw [ENNReal.ofReal_mul hA_pos.le]
      ring

theorem tendstoInMeasure_chartPushed_of_tendsto_eLpNorm
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {ι : Type*} {l : Filter ι} {f : ι → M → ℝ} {u : M → ℝ}
    (hf : ∀ i, Measurable (f i)) (hu : Measurable u)
    (hlim : Tendsto
      (fun i => eLpNorm (f i - u) p
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g))
      l (𝓝 0)) :
    TendstoInMeasure
      (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)))
      (fun i => chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α (f i))
      l (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) := by
  have hmeas : ∀ {v : M → ℝ}, Measurable v → AEStronglyMeasurable
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α v)
      (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α))) := by
    intro v hv
    have hsymm : AEMeasurable ((extChartAt I_hs α).symm)
        (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) :=
      ((continuousOn_extChartAt_symm α).mono
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_subset _)).aemeasurable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
          (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)).measurableSet
    exact (((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α).contMDiff.continuous.measurable.mul hv).comp_aemeasurable hsymm).aestronglyMeasurable
  apply tendstoInMeasure_of_tendsto_eLpNorm
    (p := p) (ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one))
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_chartPushed_le_const_mul
    (n := n) (M := M) g α hp_one hp_top
  have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hmul
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => zero_le)
  intro i
  have heq : (chartPushed (n := n) (M := M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α (f i) -
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) =
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α (f i - u) := by
    funext y
    simp only [Pi.sub_apply, chartPushed, mul_sub]
  simpa only [← heq] using hbound ((hf i).sub hu)

private lemma exists_eLpNorm_chartSmoothExt_pou_mul_le_const_mul
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
      eLpNorm
          (chartSmoothExt (n := n) (M := M) α
            (fun z : M =>
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) z * u z))
          2
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
        ENNReal.ofReal C *
          eLpNorm u 2
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_chartPushed_le_const_mul
    (n := n) (M := M) g α (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u hu
  have heq : eLpNorm
      (chartSmoothExt (n := n) (M := M) α
        (fun z : M =>
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) z * u z)) 2
      (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α))) =
      eLpNorm (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u) 2
      (volume.restrict (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α))) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
        (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)).measurableSet] with y hy
    have hyt : y ∈ (extChartAt I_hs α).target := hy.1
    simp only [chartSmoothExt, ite_eq_left hyt, chartPushed]
  rw [heq]
  exact hbound hu.continuous.measurable

private lemma exists_wkpNormHalfSpace_chartPushed_le_const_mul_intrinsic
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
      AllChartsInteriorSupport (n := n) (M := M) u →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 2
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
          (chartTargetEuclid (n := n) (M := M) α) ≤
        ENNReal.ofReal C *
          (eLpNorm u 2
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
            eLpNorm
              (fun x : M => Real.sqrt
                (g.inner x
                  (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                  (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
              2
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)) := by
  classical
  obtain ⟨C₀, hC₀_nonneg, hC₀_bound⟩ :=
    exists_eLpNorm_chartSmoothExt_pou_mul_le_const_mul
      (n := n) (M := M) g α
  obtain ⟨C₁, hC₁_nonneg, hC₁_bound⟩ :=
    exists_eLpNorm_fderiv_chartSmoothExt_apply_le_const_mul
      (n := n) (M := M) g α
  refine ⟨C₀ + (n : ℝ) * C₁,
    add_nonneg hC₀_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁_nonneg), ?_⟩
  intro u hu h_int
  rw [wkpNormHalfSpace_chartPushed_eq_smooth_extension
    (n := n) (M := M) (by norm_num) hu h_int α]
  set S : ℝ≥0∞ :=
    eLpNorm u 2
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
      eLpNorm
        (fun x : M => Real.sqrt
          (g.inner x
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
        2
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)
      with hS_def
  have hzero : eLpNorm
      (chartSmoothExt (n := n) (M := M) α
        (fun x : M =>
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x))
      2
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal C₀ * S := by
    rw [hS_def]
    refine (hC₀_bound hu).trans ?_
    gcongr
    exact le_self_add
  have hone : ∀ i : Fin n,
      eLpNorm
          (fun z : EuN =>
            (fderiv ℝ
              (chartSmoothExt (n := n) (M := M) α
                (fun x : M =>
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                    : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z)
              (EuclideanSpace.single i 1))
          2
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
        ENNReal.ofReal C₁ * S := by
    intro i
    rw [hS_def]
    exact hC₁_bound hu i
  have hsum := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hone i)
  have hconst :
      (∑ _ : Fin n, ENNReal.ofReal C₁ * S) =
        ENNReal.ofReal ((n : ℝ) * C₁) * S := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [show ((n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by
      rw [ENNReal.ofReal_natCast]]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hderiv :
      (∑ i : Fin n,
        eLpNorm
          (fun z : EuN =>
            (fderiv ℝ
              (chartSmoothExt (n := n) (M := M) α
                (fun x : M =>
                  (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                    : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z)
              (EuclideanSpace.single i 1))
          2
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α)))) ≤
        ENNReal.ofReal ((n : ℝ) * C₁) * S :=
    hsum.trans_eq hconst
  refine (add_le_add hzero hderiv).trans ?_
  rw [← add_mul]
  rw [ENNReal.ofReal_add hC₀_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁_nonneg)]

theorem wkpNormChart_le_const_mul_intrinsicLpComponents_smooth_uniform
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        wkpNormChart (n := n) (M := M) 1 2 u ≤
          ENNReal.ofReal C *
            (eLpNorm u 2
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
              eLpNorm
                (fun x : M => Real.sqrt
                  (g.inner x
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
                2
                (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)) := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I_hs) (M := M)
  set Cα : M → ℝ := fun α => Classical.choose
    (exists_wkpNormHalfSpace_chartPushed_le_const_mul_intrinsic
      (n := n) (M := M) g α)
  have hCα_nonneg : ∀ α : M, 0 ≤ Cα α := fun α =>
    (Classical.choose_spec
      (exists_wkpNormHalfSpace_chartPushed_le_const_mul_intrinsic
        (n := n) (M := M) g α)).1
  refine ⟨∑ α ∈ S, Cα α, Finset.sum_nonneg (fun α _ => hCα_nonneg α), ?_⟩
  intro u hu h_int
  rw [DifferentialGeometry.Analysis.Sobolev.WithBoundary.wkpNormChart_eq_finset_sum_withBoundary
    (n := n) (M := M) 1 (by norm_num) u]
  have h_per_chart : ∀ α ∈ S,
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 2
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M) α u)
          (chartTargetEuclid (n := n) (M := M) α) ≤
        ENNReal.ofReal (Cα α) *
          (eLpNorm u 2
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g) +
            eLpNorm
              (fun x : M => Real.sqrt
                (g.inner x
                  (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)
                  (DifferentialGeometry.Geometry.Operator.gradFun (I := I_hs) g u x)))
              2
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I_hs M g)) :=
    fun α _ => (Classical.choose_spec
      (exists_wkpNormHalfSpace_chartPushed_le_const_mul_intrinsic
        (n := n) (M := M) g α)).2 hu h_int
  refine (Finset.sum_le_sum h_per_chart).trans ?_
  rw [← Finset.sum_mul]
  gcongr
  rw [show (∑ α ∈ S, ENNReal.ofReal (Cα α)) = ENNReal.ofReal (∑ α ∈ S, Cα α) from
    (ENNReal.ofReal_sum_of_nonneg (fun α _ => hCα_nonneg α)).symm]

end EquivalenceReverse
end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Intrinsic/EquivalenceReverse.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/HigherOrder.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma chosenWeakPartialOrZero_ae_eq_fderiv_of_smooth
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) u)
    (hu_support : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) (i : Fin d) :
    chosenWeakPartialOrZero 2 i u Ω =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) := by
  classical
  have hu_inner : ContDiff ℝ (⊤ : ℕ∞) u :=
    hu_smooth.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞))
  have hu_mem : DeGiorgi.MemW1p 2 u Ω :=
    (DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset hΩ hu_inner hu_support hu_sub).memW1p
  have hw : DeGiorgi.HasWeakPartialDeriv i (chosenWeakPartialOrZero 2 i u Ω) u Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu_mem i
  have hf : DeGiorgi.HasWeakPartialDeriv i
      (fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) u Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hu_smooth.of_le (by norm_num))
  have hg₁ : LocallyIntegrable (chosenWeakPartialOrZero 2 i u Ω) (volume.restrict Ω) :=
    (chosenWeakPartialOrZero_memLp_of_mem hu_mem i).locallyIntegrable
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  have hg₂ : LocallyIntegrable (fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ)))
      (volume.restrict Ω) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) :=
      (hu_inner.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hsupp : HasCompactSupport
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single i (1 : ℝ))) :=
      hu_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
    exact ((hs.continuous.memLp_of_hasCompactSupport hsupp).restrict Ω).locallyIntegrable
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ hw hf hg₁ hg₂

omit [NeZero d] in
lemma fderiv_iteratedFDeriv_apply_const
    {u : E → ℝ} (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u)
    (j : ℕ) (v : Fin j → E) (w : E) (x : E) :
    fderiv ℝ (fun y => (iteratedFDeriv ℝ j u y) v) x w =
      (fderiv ℝ (iteratedFDeriv ℝ j u) x) w v := by
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ →L[ℝ] ℝ :=
    { toFun := fun L => L v
      map_add' := by intro L M; rfl
      map_smul' := by intro c L; rfl }
  have hg : DifferentiableAt ℝ (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ => A L)
      (iteratedFDeriv ℝ j u x) :=
    A.hasFDerivAt.differentiableAt
  have hf : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) x :=
    (hu_smooth.iteratedFDeriv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (i := j)
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (j : ℕ∞) ≤ (⊤ : ℕ∞)))).contDiffAt.differentiableAt
      (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have h : fderiv ℝ (fun y => A (iteratedFDeriv ℝ j u y)) x =
      A.comp (fderiv ℝ (iteratedFDeriv ℝ j u) x) := by
    change fderiv ℝ ((fun L : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ => A L) ∘
        iteratedFDeriv ℝ j u) x = A.comp (fderiv ℝ (iteratedFDeriv ℝ j u) x)
    rw [fderiv_comp x hg hf]
    congr 1
    exact A.hasFDerivAt.fderiv
  calc
    fderiv ℝ (fun y => (iteratedFDeriv ℝ j u y) v) x w
        = fderiv ℝ (fun y => A (iteratedFDeriv ℝ j u y)) x w := rfl
    _ = (A.comp (fderiv ℝ (iteratedFDeriv ℝ j u) x)) w := by rw [h]
    _ = A ((fderiv ℝ (iteratedFDeriv ℝ j u) x) w) := rfl
    _ = (fderiv ℝ (iteratedFDeriv ℝ j u) x) w v := rfl

omit [NeZero d] in
lemma iteratedFDeriv_succ_cons_apply
    {u : E → ℝ} (hu_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) u)
    (j : ℕ) (α : Fin j → Fin d) (i : Fin d) :
    (fun x => (fderiv ℝ
        (fun y => (iteratedFDeriv ℝ j u y) (fun i' : Fin j => EuclideanSpace.single (α i')
          (1 : ℝ))) x)
          (EuclideanSpace.single i (1 : ℝ))) =
      fun x => (iteratedFDeriv ℝ (j + 1) u x)
        (Fin.cons (EuclideanSpace.single i (1 : ℝ))
          (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ))) := by
  funext x
  have hu_inner : ContDiff ℝ (⊤ : ℕ∞) u :=
    hu_smooth.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞))
  calc
    (fderiv ℝ (fun y => (iteratedFDeriv ℝ j u y)
          (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ))) x)
          (EuclideanSpace.single i (1 : ℝ))
        = (fderiv ℝ (iteratedFDeriv ℝ j u) x) (EuclideanSpace.single i (1 : ℝ))
            (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ)) :=
          fderiv_iteratedFDeriv_apply_const hu_inner j
            (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ)) (EuclideanSpace.single i
              (1 : ℝ)) x
    _ = (iteratedFDeriv ℝ (j + 1) u x)
          (Fin.cons (EuclideanSpace.single i (1 : ℝ))
            (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ))) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl

omit [NeZero d] in
lemma iteratedFDeriv_fderiv_cons_eq
    {u : E → ℝ} (hu_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) u)
    (j : ℕ) (α : Fin j → Fin d) (i : Fin d) :
    (fun x => (iteratedFDeriv ℝ j
        (fun y => (fderiv ℝ u y) (EuclideanSpace.single i (1 : ℝ))) x)
          (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ))) =
      fun x => (iteratedFDeriv ℝ (j + 1) u x)
        (Fin.cons (EuclideanSpace.single i (1 : ℝ))
          (fun i' : Fin j => EuclideanSpace.single (α i') (1 : ℝ))) := by
  induction j with
  | zero =>
      funext x
      simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
      funext x
      have hu_inner : ContDiff ℝ (⊤ : ℕ∞) u :=
        hu_smooth.of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞))
      have hIH := ih (fun i' : Fin j => α i'.succ)
      have hIH_fderiv :
          (fderiv ℝ (fun y => (iteratedFDeriv ℝ j
              (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ))) y)
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) x)
              (EuclideanSpace.single (α 0) (1 : ℝ)) =
            (fderiv ℝ (fun y => (iteratedFDeriv ℝ (j + 1) u y)
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))) x)
              (EuclideanSpace.single (α 0) (1 : ℝ)) := by
        congr 1
        exact congrArg (fun f : E → ℝ => fderiv ℝ f x) hIH
      have hLHS :
          (iteratedFDeriv ℝ (j + 1)
              (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ))) x)
                (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ)) =
            (fderiv ℝ (iteratedFDeriv ℝ j
              (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ)))) x
                (EuclideanSpace.single (α 0) (1 : ℝ)))
              (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)) := rfl
      have hw_smooth' : ContDiff ℝ (⊤ : ℕ∞)
          (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ))) :=
        (hu_inner.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      have hclm_L :
          fderiv ℝ (fun y => (iteratedFDeriv ℝ j
              (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ))) y)
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) x
              (EuclideanSpace.single (α 0) (1 : ℝ)) =
            (fderiv ℝ (iteratedFDeriv ℝ j
              (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ)))) x
                (EuclideanSpace.single (α 0) (1 : ℝ)))
              (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)) :=
          fderiv_iteratedFDeriv_apply_const hw_smooth'
            j (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))
            (EuclideanSpace.single (α 0) (1 : ℝ)) x
      have hclm_R :
          fderiv ℝ (fun y => (iteratedFDeriv ℝ (j + 1) u y)
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))) x
              (EuclideanSpace.single (α 0) (1 : ℝ)) =
            (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single (α 0) (1 : ℝ)))
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) :=
          fderiv_iteratedFDeriv_apply_const hu_inner (j + 1)
            (Fin.cons (EuclideanSpace.single i (1 : ℝ))
              (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))
            (EuclideanSpace.single (α 0) (1 : ℝ)) x
      have hswap :
          (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single (α 0) (1 : ℝ)))
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) =
            (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single i (1 : ℝ)))
              (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ)) := by
        let σ : Equiv.Perm (Fin (j + 2)) := Equiv.swap (0 : Fin (j + 2)) (1 : Fin (j + 2))
        have hperm := ContDiffAt.iteratedFDeriv_comp_perm (𝕜 := ℝ) (f := u)
          (show ContDiffAt ℝ (⊤ : WithTop ℕ∞) u x from hu_smooth.contDiffAt)
          (n := j + 2)
          (v := Fin.cons (EuclideanSpace.single (α 0) (1 : ℝ))
            (Fin.cons (EuclideanSpace.single i (1 : ℝ))
              (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))) σ
        have hperm' :
            iteratedFDeriv ℝ (j + 2) u x
                (Fin.cons (EuclideanSpace.single (α 0) (1 : ℝ))
                  (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                    (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))) =
              iteratedFDeriv ℝ (j + 2) u x
                (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                  (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ))) := by
          rw [← hperm]
          congr 1
          funext k
          cases k with
          | mk n hn =>
              cases n with
              | zero => simp [σ]
              | succ n =>
                  cases n with
                  | zero => simp [σ]
                  | succ n =>
                      have hk0 : (⟨n + 1 + 1, hn⟩ : Fin (j + 2)) ≠ 0 := by
                        intro h
                        have : n + 1 + 1 = 0 := congrArg Fin.val h
                        omega
                      have hk1 : (⟨n + 1 + 1, hn⟩ : Fin (j + 2)) ≠ 1 := by
                        intro h
                        have : n + 1 + 1 = 1 := congrArg Fin.val h
                        omega
                      simp [σ, Fin.cons, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
        have hL : iteratedFDeriv ℝ (j + 2) u x
              (Fin.cons (EuclideanSpace.single (α 0) (1 : ℝ))
                (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                  (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))) =
            (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single (α 0) (1 : ℝ)))
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) := rfl
        have hR : iteratedFDeriv ℝ (j + 2) u x
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ))) =
            (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single i (1 : ℝ)))
              (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ)) := rfl
        exact (hL.symm.trans hperm').trans hR
      calc
        (iteratedFDeriv ℝ (j + 1)
            (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ))) x)
              (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ))
            = (fderiv ℝ (iteratedFDeriv ℝ j
                (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ)))) x
                  (EuclideanSpace.single (α 0) (1 : ℝ)))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)) := hLHS
        _ = fderiv ℝ (fun y => (iteratedFDeriv ℝ j
              (fun z => (fderiv ℝ u z) (EuclideanSpace.single i (1 : ℝ))) y)
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) x
              (EuclideanSpace.single (α 0) (1 : ℝ)) := hclm_L.symm
        _ = fderiv ℝ (fun y => (iteratedFDeriv ℝ (j + 1) u y)
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ)))) x
              (EuclideanSpace.single (α 0) (1 : ℝ)) := hIH_fderiv
        _ = (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single (α 0) (1 : ℝ)))
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin j => EuclideanSpace.single (α i'.succ) (1 : ℝ))) := hclm_R
        _ = (fderiv ℝ (iteratedFDeriv ℝ (j + 1) u) x
                (EuclideanSpace.single i (1 : ℝ)))
              (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ)) := hswap
        _ = (iteratedFDeriv ℝ (j + 2) u x)
              (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                (fun i' : Fin (j + 1) => EuclideanSpace.single (α i') (1 : ℝ))) := rfl

lemma iterWeakPartial_ae_eq_iteratedFDeriv_of_smooth
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) u)
    (hu_support : HasCompactSupport u) (hu_sub : tsupport u ⊆ Ω) :
    ∀ (j : ℕ) (α : Fin j → Fin d),
      iterWeakPartial (d := d) 2 j α u Ω =ᵐ[volume.restrict Ω]
        (fun x => (iteratedFDeriv ℝ j u x) (fun i : Fin j => EuclideanSpace.single (α i)
          (1 : ℝ))) := by
  intro j
  induction j generalizing u with
  | zero =>
      intro α
      simp [iterWeakPartial_zero, iteratedFDeriv_zero_apply]
  | succ j ih =>
      intro α
      rw [iterWeakPartial_succ]
      have hpart := chosenWeakPartialOrZero_ae_eq_fderiv_of_smooth hΩ hu_smooth hu_support hu_sub (α 0)
      have hw_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞)
          (fun x => (fderiv ℝ u x) (EuclideanSpace.single (α 0) (1 : ℝ))) :=
        (hu_smooth.fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
      have hw_support : HasCompactSupport
          (fun x => (fderiv ℝ u x) (EuclideanSpace.single (α 0) (1 : ℝ))) :=
        hu_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (α 0) (1 : ℝ))
      have hw_sub : tsupport (fun x => (fderiv ℝ u x) (EuclideanSpace.single (α 0) (1 : ℝ))) ⊆ Ω :=
        (tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single (α 0) (1 : ℝ))).trans hu_sub
      have hIH := ih (u := fun x => (fderiv ℝ u x) (EuclideanSpace.single (α 0) (1 : ℝ)))
        hw_smooth hw_support hw_sub (fun i : Fin j => α i.succ)
      have htransport : iterWeakPartial (d := d) 2 j (fun i : Fin j => α i.succ)
            (chosenWeakPartialOrZero 2 (α 0) u Ω) Ω =ᵐ[volume.restrict Ω]
          iterWeakPartial (d := d) 2 j (fun i : Fin j => α i.succ)
            (fun x => (fderiv ℝ u x) (EuclideanSpace.single (α 0) (1 : ℝ))) Ω :=
        iterWeakPartial_ae_congr (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ j
          (fun i : Fin j => α i.succ) hpart
      refine ae_eq_trans htransport ?_
      calc
        iterWeakPartial (d := d) 2 j (fun i : Fin j => α i.succ)
            (fun x => (fderiv ℝ u x) (EuclideanSpace.single (α 0) (1 : ℝ))) Ω
            =ᵐ[volume.restrict Ω]
          (fun x => (iteratedFDeriv ℝ j
            (fun y => (fderiv ℝ u y) (EuclideanSpace.single (α 0) (1 : ℝ))) x)
              (fun i : Fin j => EuclideanSpace.single (α i.succ) (1 : ℝ))) := hIH
        _ =ᵐ[volume.restrict Ω]
          (fun x => (iteratedFDeriv ℝ (j + 1) u x)
            (fun i : Fin (j + 1) => EuclideanSpace.single (α i) (1 : ℝ))) := by
          filter_upwards with x
          convert congrFun (iteratedFDeriv_fderiv_cons_eq hu_smooth j
            (fun i : Fin j => α i.succ) (α 0)) x using 1
          apply congrArg (iteratedFDeriv ℝ (j + 1) u x)
          funext i
          exact Fin.cases rfl (fun _ => rfl) i

omit [NeZero d] in
lemma eLpNorm_iterWeakPartial_le_of_norm_le
    {Ω : Set E} {u : E → ℝ} {R : ℝ≥0∞} {k : ℕ}
    (hu : iteratedWeakSobolevNorm (d := d) (k + 1) 2 u Ω ≤ R)
    {j : ℕ} (hj : j ≤ k + 1) (α : Fin j → Fin d) :
    eLpNorm (iterWeakPartial (d := d) 2 j α u Ω) 2 (volume.restrict Ω) ≤ R := by
  classical
  have hmem_j : j ∈ Finset.range (k + 2) := by
    simp [Finset.mem_range]
    omega
  have h1 : eLpNorm (iterWeakPartial (d := d) 2 j α u Ω) 2 (volume.restrict Ω) ≤
      (∑ α' : Fin j → Fin d,
        eLpNorm (iterWeakPartial (d := d) 2 j α' u Ω) 2 (volume.restrict Ω) : ℝ≥0∞) :=
    Finset.single_le_sum
      (show ∀ x ∈ (Finset.univ : Finset (Fin j → Fin d)),
        (0 : ℝ≥0∞) ≤ eLpNorm (iterWeakPartial (d := d) 2 j x u Ω) 2 (volume.restrict Ω)
        from fun x _ => bot_le) (Finset.mem_univ α)
  have h2 : (∑ α' : Fin j → Fin d,
        eLpNorm (iterWeakPartial (d := d) 2 j α' u Ω) 2 (volume.restrict Ω) : ℝ≥0∞) ≤
      iteratedWeakSobolevNorm (d := d) (k + 1) 2 u Ω := by
    unfold iteratedWeakSobolevNorm
    exact Finset.single_le_sum
      (show ∀ x ∈ Finset.range (k + 2),
        (0 : ℝ≥0∞) ≤ (∑ α' : Fin x → Fin d,
          eLpNorm (iterWeakPartial (d := d) 2 x α' u Ω) 2 (volume.restrict Ω))
        from fun x _ => Finset.sum_nonneg (fun _ _ => bot_le)) hmem_j
  exact le_trans h1 (le_trans h2 hu)

omit [NeZero d] in
lemma exists_diagonal_extraction_lp
    {ι : Type*} [Finite ι] {Ω : Set E}
    {s : ι → ℕ → E → ℝ}
    (h : ∀ t : ι, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : E → ℝ, MemLp a 2 (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => s t (ψ (σ n)) x - a x) 2
          (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ t : ι, ∃ a : E → ℝ, MemLp a 2 (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => s t (ψ n) x - a x) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hmain : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ t ∈ (Finset.univ : Finset ι), ∃ a : E → ℝ, MemLp a 2 (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => s t (ψ n) x - a x) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
        refine ⟨id, strictMono_id, ?_⟩
        intro t ht
        exact absurd ht (Finset.notMem_empty t)
    | insert t T' ht_notin ih =>
        rcases ih with ⟨ψ₀, hψ₀_mono, hP₀⟩
        rcases h t ψ₀ hψ₀_mono with ⟨σ, hσ_mono, a, ha_mem, ha⟩
        refine ⟨ψ₀ ∘ σ, hψ₀_mono.comp hσ_mono, ?_⟩
        intro t' ht'
        rcases Finset.mem_insert.mp ht' with rfl | ht'_T'
        · exact ⟨a, ha_mem, ha⟩
        · rcases hP₀ t' ht'_T' with ⟨a_t', ha_t'_mem, ha_t'⟩
          exact ⟨a_t', ha_t'_mem, ha_t'.comp (tendsto_atTop_atTop_of_monotone hσ_mono.monotone
            (fun n => ⟨n, hσ_mono.id_le n⟩))⟩
  rcases hmain with ⟨ψ, hψ_mono, hP⟩
  exact ⟨ψ, hψ_mono, fun t => hP t (Finset.mem_univ t)⟩

lemma eLpNorm_grad_eq_restrict
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    {φ : E → ℝ} (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_sub : tsupport φ ⊆ Ω)
    {p : ℝ≥0∞} (i : Fin d) :
    eLpNorm (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ))) p volume =
      eLpNorm (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ))) p
        (volume.restrict Ω) := by
  have hgrad_eq_indicator :
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ))) =
        Ω.indicator (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ))) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hzero :=
        DeGiorgi.fderiv_apply_zero_outside_of_tsupport_subset
          (Ω := Ω) (hf := hφ_smooth) (hsub := hφ_sub) hx i
      simp [hx, hzero]
  conv_lhs => rw [hgrad_eq_indicator]
  exact MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
    (μ := volume) (s := Ω) (p := p)
    (f := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i (1 : ℝ))) hΩ_meas.nullMeasurableSet

omit [NeZero d] in
lemma eLpNorm_phi_sub_indicator_eq
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    {φ u : E → ℝ}
    (hφ_sub : tsupport φ ⊆ Ω)
    {p : ℝ≥0∞} :
    eLpNorm (fun x => φ x - Ω.indicator u x) p volume =
      eLpNorm (fun x => φ x - u x) p (volume.restrict Ω) := by
  have hEq :
      (fun x => φ x - Ω.indicator u x) =
        Ω.indicator (fun x => φ x - u x) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hφx : φ x = 0 :=
        DeGiorgi.zero_outside_of_tsupport_subset (Ω := Ω) hφ_sub hx
      simp [hx, hφx]
  conv_lhs => rw [hEq]
  exact MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
    (μ := volume) (s := Ω) (p := p) (f := fun x => φ x - u x) hΩ_meas.nullMeasurableSet

theorem rellich_kondrachov_W01p_seq_smooth
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : ℕ → E → ℝ}
    (hu_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n))
    (hu_support : ∀ n, HasCompactSupport (u n))
    (hu_support_sub : ∀ n, tsupport (u n) ⊆ Ω)
    {R : ℝ}
    (hu_bdd_fun : ∀ n, eLpNorm (u n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hu_bdd_grad : ∀ n,
      ∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) 2
          (volume.restrict Ω) ≤ ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u_lim : E → ℝ, MemLp u_lim 2 (volume.restrict Ω) ∧
        Tendsto (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) 2
          (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  set K : Set E := closure Ω with hK_def
  have hK_compact : IsCompact K := hΩ_bdd.isCompact_closure
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  set u_ext : ℕ → E → ℝ := fun n => Ω.indicator (u n) with hu_ext_def
  have hu_ext_support : ∀ n, ∀ x, x ∉ K → u_ext n x = 0 := by
    intro n x hx
    rw [hu_ext_def]
    have hx0 : x ∉ Ω := by
      intro hxΩ
      exact hx (subset_closure hxΩ)
    simp [Set.indicator_of_notMem hx0]
  have hu_ext_memLp : ∀ n, MemLp (u_ext n) 2 volume := by
    intro n
    have hm : MemLp (u n) 2 (volume.restrict Ω) := by
      have hinner : ContDiff ℝ (⊤ : ℕ∞) (u n) := hu_smooth n
      exact (hinner.continuous.memLp_of_hasCompactSupport (hu_support n)).restrict Ω
    exact (memLp_indicator_iff_restrict (μ := volume) (s := Ω) (f := u n) (p := 2) hΩ_meas.nullMeasurableSet).mpr hm
  have hu_ext_eLp : ∀ n,
      eLpNorm (u_ext n) 2 volume = eLpNorm (u n) 2 (volume.restrict Ω) := by
    intro n
    rw [hu_ext_def]
    exact MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (s := Ω)
      (f := u n) (p := 2) hΩ_meas.nullMeasurableSet
  have hu_ext_bdd : ∀ n, eLpNorm (u_ext n) 2 volume ≤ ENNReal.ofReal R := by
    intro n
    rw [hu_ext_eLp n]
    exact hu_bdd_fun n
  have hu_ext_translation :
      ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ h : E, ‖h‖ < δ →
        eLpNorm (fun x => u_ext n (x - h) - u_ext n x) 2 volume ≤
          ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨ε / (max R 0 + 1), ?_, ?_⟩
    · exact div_pos hε (by have h := le_max_right R 0; linarith)
    intro n h hh
    have hpoint : (fun x => u_ext n (x - h) - u_ext n x) =
        (fun x => u n (x - h) - u n x) := by
      funext x
      rw [hu_ext_def]
      by_cases hx1 : x - h ∈ Ω
      · by_cases hx2 : x ∈ Ω
        · simp [hx1, hx2]
        · have hu0 : u n x = 0 :=
            DeGiorgi.zero_outside_of_tsupport_subset (hu_support_sub n) hx2
          simp [hx1, hx2, hu0]
      · by_cases hx2 : x ∈ Ω
        · have hu0 : u n (x - h) = 0 :=
            DeGiorgi.zero_outside_of_tsupport_subset (hu_support_sub n) hx1
          simp [hx1, hx2, hu0]
        · have hu0 : u n (x - h) = 0 :=
            DeGiorgi.zero_outside_of_tsupport_subset (hu_support_sub n) hx1
          have hu1 : u n x = 0 :=
            DeGiorgi.zero_outside_of_tsupport_subset (hu_support_sub n) hx2
          simp [hx1, hx2, hu0, hu1]
    have htrans := eLpNorm_translate_sub_le_sum_components (d := d) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hu_smooth n) h
    have hgrad : (∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) 2 volume) ≤
        ENNReal.ofReal R := by
      have hper : ∀ i : Fin d,
          eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) 2 volume =
            eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) 2
              (volume.restrict Ω) := fun i =>
        eLpNorm_grad_eq_restrict hΩ_meas (hu_smooth n) (hu_support_sub n) i
      calc
        (∑ i : Fin d,
          eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) 2 volume)
            = (∑ i : Fin d,
              eLpNorm (fun x => (fderiv ℝ (u n) x) (EuclideanSpace.single i (1 : ℝ))) 2
                (volume.restrict Ω)) := by
              exact Finset.sum_congr rfl (fun i _ => hper i)
        _ ≤ ENNReal.ofReal R := hu_bdd_grad n
    have hPhB' : eLpNorm (fun x => u_ext n (x - h) - u_ext n x) 2 volume ≤
        ENNReal.ofReal ‖h‖ * ENNReal.ofReal R := by
      rw [hpoint]
      exact htrans.trans (mul_le_mul_of_nonneg_left hgrad bot_le)
    have hR_le_max : (R : ℝ) ≤ max R 0 := le_max_left R 0
    have h2 : ENNReal.ofReal ‖h‖ * ENNReal.ofReal R ≤
        ENNReal.ofReal ‖h‖ * ENNReal.ofReal (max R 0) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hR_le_max)
    have hmaxR_nn : 0 ≤ max R 0 := le_max_right R 0
    have hdelta_pos : 0 < (max R 0 + 1) := by linarith
    have hh_le : ‖h‖ ≤ ε / (max R 0 + 1) := hh.le
    have hh_nn : 0 ≤ ‖h‖ := norm_nonneg _
    have h3 : ‖h‖ * max R 0 ≤ ε := by
      have h3a : ‖h‖ * max R 0 ≤ ‖h‖ * (max R 0 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hh_nn
      have h3b : ‖h‖ * (max R 0 + 1) ≤ ε := by
        rw [show (ε : ℝ) = ε / (max R 0 + 1) * (max R 0 + 1) from
          (div_mul_cancel₀ ε hdelta_pos.ne').symm]
        exact mul_le_mul_of_nonneg_right hh_le (by linarith)
      linarith
    have h4 : ENNReal.ofReal ‖h‖ * ENNReal.ofReal (max R 0) ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul hh_nn]
      exact ENNReal.ofReal_le_ofReal h3
    exact hPhB'.trans (h2.trans h4)
  rcases tendsto_subseq_of_uniform_translation_in_Lp (d := d)
    (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    hK_compact hu_ext_memLp hu_ext_support hu_ext_bdd hu_ext_translation with
    ⟨φ, hφ_mono, u_lim_v, hu_lim_v_memLp, h_tendsto_v⟩
  refine ⟨φ, hφ_mono, u_lim_v, hu_lim_v_memLp.restrict Ω, ?_⟩
  have hSqueeze : ∀ k,
      eLpNorm (fun x => u (φ k) x - u_lim_v x) 2 (volume.restrict Ω) ≤
        eLpNorm (fun x => u_ext (φ k) x - u_lim_v x) 2 volume := by
    intro k
    have h_cong : ∀ᵐ x ∂(volume.restrict Ω),
        u (φ k) x - u_lim_v x = u_ext (φ k) x - u_lim_v x := by
      filter_upwards [self_mem_ae_restrict hΩ_meas] with x hx
      simp [hu_ext_def, Set.indicator_of_mem hx]
    have h_eq : eLpNorm (fun x => u (φ k) x - u_lim_v x) 2 (volume.restrict Ω) =
        eLpNorm (fun x => u_ext (φ k) x - u_lim_v x) 2 (volume.restrict Ω) :=
      eLpNorm_congr_ae h_cong
    rw [h_eq]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  refine ENNReal.tendsto_atTop_zero.mpr ?_
  intro ε hε
  rcases (ENNReal.tendsto_atTop_zero.mp h_tendsto_v) ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  exact (hSqueeze k).trans (hN k hk)


lemma smooth_extract_of_sequence
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (v : ℕ → E → ℝ)
    (hv_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hv_support : ∀ n, HasCompactSupport (v n))
    (hv_sub : ∀ n, tsupport (v n) ⊆ Ω)
    {R : ℝ}
    (hv_fun : ∀ n, eLpNorm (v n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hv_grad : ∀ n,
      (∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (v n) x) (EuclideanSpace.single i (1 : ℝ))) 2
          (volume.restrict Ω)) ≤ ENNReal.ofReal R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ w_lim : E → ℝ, MemLp w_lim 2 (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => v (σ n) x - w_lim x) 2
          (volume.restrict Ω)) atTop (𝓝 0) :=
  rellich_kondrachov_W01p_seq_smooth hΩ_open hΩ_bdd hv_smooth hv_support hv_sub hv_fun hv_grad

theorem rellich_kondrachov_Wkp_seq_smooth
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {k : ℕ} {u : ℕ → E → ℝ}
    (hu_smooth : ∀ n, ContDiff ℝ (⊤ : WithTop ℕ∞) (u n))
    (hu_support : ∀ n, HasCompactSupport (u n))
    (hu_support_sub : ∀ n, tsupport (u n) ⊆ Ω)
    {R : ℝ} (hR : 0 ≤ R)
    (hu_bdd : ∀ n, iteratedWeakSobolevNorm (d := d) (k + 1) 2 (u n) Ω ≤ ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (j : ℕ), j ≤ k → ∀ α : Fin j → Fin d,
        ∃ w_lim : E → ℝ, MemLp w_lim 2 (volume.restrict Ω) ∧
          Tendsto (fun n => eLpNorm
            (fun x => iterWeakPartial (d := d) 2 j α (u (φ n)) Ω x - w_lim x)
            2 (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let s : (Σ j : Fin (k + 1), Fin j.1 → Fin d) → ℕ → E → ℝ := fun t n x =>
    (iteratedFDeriv ℝ t.1.1 (u n) x) (fun i : Fin t.1.1 => EuclideanSpace.single (t.2 i) (1 : ℝ))
  have hs_smooth : ∀ t n, ContDiff ℝ (⊤ : WithTop ℕ∞) (s t n) := by
    intro t n
    have hf : ContDiff ℝ (⊤ : WithTop ℕ∞) (iteratedFDeriv ℝ t.1.1 (u n)) :=
      (hu_smooth n).iteratedFDeriv_right (m := (⊤ : WithTop ℕ∞)) (i := t.1.1)
        (n := (⊤ : WithTop ℕ∞)) (by simp)
    let A : ContinuousMultilinearMap ℝ (fun _ : Fin t.1.1 => E) ℝ →L[ℝ] ℝ :=
      { toFun := fun L => L (fun i : Fin t.1.1 => EuclideanSpace.single (t.2 i) (1 : ℝ))
        map_add' := by intro L M; rfl
        map_smul' := by intro c L; rfl }
    exact A.contDiff.comp hf
  have hs_support : ∀ t n, HasCompactSupport (s t n) := by
    intro t n
    have hf : HasCompactSupport (iteratedFDeriv ℝ t.1.1 (u n)) :=
      (hu_support n).iteratedFDeriv t.1.1
    refine hf.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    by_contra hx0
    have hfx : (iteratedFDeriv ℝ t.1.1 (u n) x) = 0 := by
      by_contra hfx
      exact hx0 (by simp [Function.support, hfx])
    simp [s, hfx] at hx
  have hs_support_sub : ∀ t n, tsupport (s t n) ⊆ Ω := by
    intro t n
    have hs : Function.support (s t n) ⊆ Function.support (iteratedFDeriv ℝ t.1.1 (u n)) := by
      intro x hx
      by_contra hx0
      have hfx : (iteratedFDeriv ℝ t.1.1 (u n) x) = 0 := by
        by_contra hfx
        exact hx0 (by simp [Function.support, hfx])
      simp [s, hfx] at hx
    exact (closure_mono hs).trans ((tsupport_iteratedFDeriv_subset (n := t.1.1)).trans
      (hu_support_sub n))
  have hs_ae : ∀ t n,
      (iterWeakPartial (d := d) 2 t.1.1 t.2 (u n) Ω =ᵐ[volume.restrict Ω] s t n) := by
    intro t n
    exact iterWeakPartial_ae_eq_iteratedFDeriv_of_smooth hΩ_open (hu_smooth n)
      (hu_support n) (hu_support_sub n) t.1.1 t.2
  have hs_fun_bdd : ∀ t n,
      eLpNorm (s t n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R := by
    intro t n
    rw [show eLpNorm (s t n) 2 (volume.restrict Ω) =
        eLpNorm (iterWeakPartial (d := d) 2 t.1.1 t.2 (u n) Ω) 2 (volume.restrict Ω) from
      (eLpNorm_congr_ae (p := 2) (hs_ae t n)).symm]
    exact eLpNorm_iterWeakPartial_le_of_norm_le (hu_bdd n)
      (show (t.1.1 : ℕ) ≤ k + 1 from by omega) t.2
  have hs_grad_bdd : ∀ t n,
      (∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i (1 : ℝ))) 2
          (volume.restrict Ω)) ≤ ENNReal.ofReal (R * (d : ℝ)) := by
    intro t n
    have hterm : ∀ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i (1 : ℝ))) 2
            (volume.restrict Ω) ≤ ENNReal.ofReal R := by
      intro i
      have hid : (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i (1 : ℝ))) =
          fun x => (iteratedFDeriv ℝ (t.1.1 + 1) (u n) x)
            (Fin.cons (EuclideanSpace.single i (1 : ℝ))
              (fun i' : Fin t.1.1 => EuclideanSpace.single (t.2 i') (1 : ℝ))) := by
        change (fun x => (fderiv ℝ (fun y => (iteratedFDeriv ℝ t.1.1 (u n) y)
          (fun i' : Fin t.1.1 => EuclideanSpace.single (t.2 i') (1 : ℝ))) x)
            (EuclideanSpace.single i (1 : ℝ))) = _
        exact iteratedFDeriv_succ_cons_apply (hu_smooth n) t.1.1 t.2 i
      have hae' : iterWeakPartial (d := d) 2 (t.1.1 + 1) (Fin.cons i t.2)
        (u n) Ω =ᵐ[volume.restrict Ω]
          (fun x => (iteratedFDeriv ℝ (t.1.1 + 1) (u n) x)
            (Fin.cons (EuclideanSpace.single i (1 : ℝ))
              (fun i' : Fin t.1.1 => EuclideanSpace.single (t.2 i') (1 : ℝ)))) :=
        iterWeakPartial_ae_eq_iteratedFDeriv_of_smooth hΩ_open (hu_smooth n)
          (hu_support n) (hu_support_sub n) (t.1.1 + 1) (Fin.cons i t.2)
      calc
        eLpNorm (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i (1 : ℝ))) 2
            (volume.restrict Ω)
            = eLpNorm (iterWeakPartial (d := d) 2 (t.1.1 + 1) (Fin.cons i t.2) (u n) Ω) 2
                (volume.restrict Ω) := by
              refine (eLpNorm_congr_ae (p := 2) ?_).symm
              calc
                iterWeakPartial (d := d) 2 (t.1.1 + 1) (Fin.cons i t.2) (u n) Ω
                    =ᵐ[volume.restrict Ω] (fun x => (iteratedFDeriv ℝ (t.1.1 + 1) (u n) x)
                        (Fin.cons (EuclideanSpace.single i (1 : ℝ))
                          (fun i' : Fin t.1.1 => EuclideanSpace.single (t.2 i') (1 : ℝ)))) := hae'
                _ =ᵐ[volume.restrict Ω] (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i
                  (1 : ℝ))) := by
                  rw [hid]
        _ ≤ ENNReal.ofReal R :=
          eLpNorm_iterWeakPartial_le_of_norm_le (hu_bdd n)
            (show (t.1.1 : ℕ) + 1 ≤ k + 1 from by omega) (Fin.cons i t.2)
    calc
      (∑ i : Fin d,
          eLpNorm (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i (1 : ℝ))) 2
            (volume.restrict Ω))
          ≤ ∑ i : Fin d, ENNReal.ofReal R := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ENNReal.ofReal (R * (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        simp [ENNReal.ofReal_mul hR, mul_comm]
  let R1 : ℝ := R * (d : ℝ) + R
  have hRd_nonneg : 0 ≤ R * (d : ℝ) := mul_nonneg hR (Nat.cast_nonneg d)
  have hR1_nonneg : 0 ≤ R1 := by
    dsimp [R1]
    linarith
  have h_fun_le_R1 : ∀ t n, eLpNorm (s t n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R1 := by
    intro t n
    exact le_trans (hs_fun_bdd t n) (ENNReal.ofReal_le_ofReal (by
      dsimp [R1]
      linarith))
  have h_grad_le_R1 : ∀ t n,
      (∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (s t n) x) (EuclideanSpace.single i (1 : ℝ))) 2
          (volume.restrict Ω)) ≤ ENNReal.ofReal R1 := by
    intro t n
    exact le_trans (hs_grad_bdd t n) (ENNReal.ofReal_le_ofReal (by
      dsimp [R1]
      linarith))
  have h_extract : ∀ t : (Σ j : Fin (k + 1), Fin j.1 → Fin d),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧
          ∃ w_lim : E → ℝ, MemLp w_lim 2 (volume.restrict Ω) ∧
            Tendsto (fun n => eLpNorm (fun x => s t (ψ (σ n)) x - w_lim x) 2
              (volume.restrict Ω)) atTop (𝓝 0) := by
    intro t ψ hψ
    let v : ℕ → E → ℝ := fun m => s t (ψ m)
    have hv_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n => by
      change ContDiff ℝ (⊤ : ℕ∞) (s t (ψ n))
      exact (hs_smooth t (ψ n)).of_le (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞))
    have hv_support : ∀ n, HasCompactSupport (v n) := fun n => by
      change HasCompactSupport (s t (ψ n))
      exact hs_support t (ψ n)
    have hv_sub : ∀ n, tsupport (v n) ⊆ Ω := fun n => by
      change tsupport (s t (ψ n)) ⊆ Ω
      exact hs_support_sub t (ψ n)
    have hv_fun : ∀ n, eLpNorm (v n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R1 := fun n => by
      change eLpNorm (s t (ψ n)) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R1
      exact h_fun_le_R1 t (ψ n)
    have hv_grad : ∀ n,
        (∑ i : Fin d,
          eLpNorm (fun x => (fderiv ℝ (v n) x) (EuclideanSpace.single i (1 : ℝ))) 2
            (volume.restrict Ω)) ≤ ENNReal.ofReal R1 := fun n => by
      change (∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ (s t (ψ n)) x) (EuclideanSpace.single i (1 : ℝ))) 2
          (volume.restrict Ω)) ≤ ENNReal.ofReal R1
      exact h_grad_le_R1 t (ψ n)
    exact smooth_extract_of_sequence hΩ_open hΩ_bdd v hv_smooth hv_support hv_sub hv_fun hv_grad
  obtain ⟨ψ, hψ_mono, hψ_convergence⟩ := exists_diagonal_extraction_lp (Ω := Ω) (s := s) h_extract
  refine ⟨ψ, hψ_mono, ?_⟩
  intro j hj α
  let t : Σ j : Fin (k + 1), Fin j.1 → Fin d := ⟨⟨j, by omega⟩, α⟩
  rcases hψ_convergence t with ⟨a, ha_mem, ha⟩
  refine ⟨a, ha_mem, ?_⟩
  refine (Filter.tendsto_congr (fun n => ?_)).mpr ha
  exact eLpNorm_congr_ae (by
    filter_upwards [hs_ae t (ψ n)] with x hx
    simp [s, t, hx])

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/HigherOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/Rellich.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem allChartsInteriorSupport_of_tsupport_subset_interior
    {u : M → ℝ}
    (hu : tsupport u ⊆ (modelWithCornersEuclideanHalfSpace n).interior M) :
    AllChartsInteriorSupport (n := n) (M := M) u := by
  intro α
  unfold chartSmoothExtInteriorSupport
  rintro y ⟨x, hx, rfl⟩
  have hx_pou : x ∈ tsupport
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) :=
    tsupport_mul_subset_left hx
  have hx_src : x ∈ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α hx_pou
  have hx_u : x ∈ tsupport u := tsupport_mul_subset_right hx
  have hy_int : extChartAt I_hs α x ∈ interior (extChartAt I_hs α).target :=
    DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.extChartAt_mem_interior_target_of_isInteriorPoint
      α hx_src (hu hx_u)
  have hy_range : extChartAt I_hs α x ∈ interior (Set.range I_hs) :=
    interior_mono (extChartAt_target_subset_range α) hy_int
  rwa [interior_range_modelWithCornersEuclideanHalfSpace] at hy_range

private lemma exists_chart_rellich_subseq
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : ℕ → M → ℝ}
    (hu_smooth : ∀ k, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ (u k))
    (hu_int : ∀ k,
      tsupport (u k) ⊆ (modelWithCornersEuclideanHalfSpace n).interior M)
    {C : ℝ}
    (hu_bdd : ∀ k, wkpNormChart (n := n) (M := M) 1 2 (u k) ≤ ENNReal.ofReal C)
    (α : M) (ψ : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ R : ℝ, 0 < R ∧
        (∀ k, tsupport
          (chartSmoothExt (n := n) (M := M) α
            (fun x : M =>
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u (ψ (σ k)) x)) ⊆
          Metric.ball (0 : EuN) R) ∧
        ∃ w : EuN → ℝ,
          MemLp w 2 (volume.restrict (Metric.ball (0 : EuN) R)) ∧
          Tendsto
            (fun k => eLpNorm
              (fun z => chartSmoothExt (n := n) (M := M) α
                  (fun x : M =>
                    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                      : C^∞⟮I_hs, M; ℝ⟯) x * u (ψ (σ k)) x) z - w z)
              2 (volume.restrict (Metric.ball (0 : EuN) R)))
            atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR, hcontrol⟩ :=
    exists_chart_smooth_extension_sobolev_control (n := n) (M := M) g α
  let v : ℕ → EuN → ℝ := fun k =>
    chartSmoothExt (n := n) (M := M) α
      (fun x : M =>
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u (ψ k) x)
  have hv_control : ∀ k,
      ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ Metric.ball (0 : EuN) R ∧
        eLpNorm (v k) 2 (volume.restrict (Metric.ball (0 : EuN) R)) ≤
          wkpNormChart (n := n) (M := M) 1 2 (u (ψ k)) ∧
        (∑ i : Fin n,
          eLpNorm (fun z : EuN =>
              (fderiv ℝ (v k) z) (EuclideanSpace.single i 1)) 2
            (volume.restrict (Metric.ball (0 : EuN) R))) ≤
          wkpNormChart (n := n) (M := M) 1 2 (u (ψ k)) := by
    intro k
    have h := hcontrol (q := 2) (by norm_num)
      (hu_smooth (ψ k))
      (allChartsInteriorSupport_of_tsupport_subset_interior
        (n := n) (M := M) (hu_int (ψ k)))
    dsimp only at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hv_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) := fun k => (hv_control k).1
  have hv_supp : ∀ k, HasCompactSupport (v k) := fun k => (hv_control k).2.1
  have hv_sub : ∀ k, tsupport (v k) ⊆ Metric.ball (0 : EuN) R :=
    fun k => (hv_control k).2.2.1
  have hv_fun : ∀ k,
      eLpNorm (v k) 2 (volume.restrict (Metric.ball (0 : EuN) R)) ≤
        ENNReal.ofReal C := fun k =>
    (hv_control k).2.2.2.1.trans (hu_bdd (ψ k))
  have hv_grad : ∀ k,
      (∑ i : Fin n,
        eLpNorm (fun z : EuN =>
            (fderiv ℝ (v k) z) (EuclideanSpace.single i 1)) 2
          (volume.restrict (Metric.ball (0 : EuN) R))) ≤
        ENNReal.ofReal C := fun k =>
    (hv_control k).2.2.2.2.trans (hu_bdd (ψ k))
  rcases DifferentialGeometry.Analysis.Sobolev.Euclidean.rellich_kondrachov_W01p_seq_smooth
    (d := n) Metric.isOpen_ball Metric.isBounded_ball hv_smooth hv_supp hv_sub hv_fun hv_grad
    with ⟨σ, hσ, w, hw, hconv⟩
  exact ⟨σ, hσ, R, hR, fun k => hv_sub (σ k), w, hw, hconv⟩

private lemma exists_diagonal_chart_rellich_subseq
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : ℕ → M → ℝ}
    (hu_smooth : ∀ k, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ (u k))
    (hu_int : ∀ k,
      tsupport (u k) ⊆ (modelWithCornersEuclideanHalfSpace n).interior M)
    {C : ℝ}
    (hu_bdd : ∀ k, wkpNormChart (n := n) (M := M) 1 2 (u k) ≤ ENNReal.ofReal C)
    (S : Finset M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ S,
        ∃ R : ℝ, 0 < R ∧
          (∀ k, tsupport
            (chartSmoothExt (n := n) (M := M) α
              (fun x : M =>
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                  : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)) ⊆
            Metric.ball (0 : EuN) R) ∧
          ∃ w : EuN → ℝ,
            MemLp w 2 (volume.restrict (Metric.ball (0 : EuN) R)) ∧
            Tendsto
              (fun k => eLpNorm
                (fun z => chartSmoothExt (n := n) (M := M) α
                    (fun x : M =>
                      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                        : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x) z - w z)
                2 (volume.restrict (Metric.ball (0 : EuN) R)))
              atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨id, strictMono_id, fun α hα => absurd hα (Finset.notMem_empty α)⟩
  | insert a S ha ih =>
      rcases ih with ⟨φ, hφ, hprev⟩
      rcases exists_chart_rellich_subseq (n := n) (M := M) g hu_smooth hu_int hu_bdd a φ with
        ⟨σ, hσ, R, hR, hsupp, w, hw, hconv⟩
      refine ⟨φ ∘ σ, hφ.comp hσ, ?_⟩
      intro α hα
      rcases Finset.mem_insert.mp hα with rfl | hα
      · exact ⟨R, hR, hsupp, w, hw, hconv⟩
      · rcases hprev α hα with ⟨Rα, hRα, hsuppα, wα, hwα, hconvα⟩
        refine ⟨Rα, hRα, fun k => hsuppα (σ k), wα, hwα, ?_⟩
        exact hconvα.comp
          (tendsto_atTop_atTop_of_monotone hσ.monotone
            (fun k => ⟨k, hσ.id_le k⟩))

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartPushedRaw_eq_chartSmoothExt_comp_toEuclidean_symm
    (α : M) (f : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
        (I := I_hs) (M := M) α f =
      fun y => chartSmoothExt (n := n) (M := M) α f
        ((toEuclidean (E := EuN)).symm y) := by
  classical
  funext y
  have hy_iff : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I_hs) (M := M) α ↔
      (toEuclidean (E := EuN)).symm y ∈ (extChartAt I_hs α).target := by
    unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨(toEuclidean (E := EuN)).symm y, hy,
        (toEuclidean (E := EuN)).apply_symm_apply y⟩
  by_cases hy : (toEuclidean (E := EuN)).symm y ∈ (extChartAt I_hs α).target
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I_hs) (M := M) α f (hy_iff.mpr hy)]
    unfold chartSmoothExt
    rw [ite_eq_left hy]
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I_hs) (M := M) α f (hy_iff.not.mpr hy)]
    unfold chartSmoothExt
    rw [ite_eq_right hy]

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_eLpNorm_chartPushedRaw_le_const_mul_chartSmoothExt
    (α : M) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧
      ∀ (f : M → ℝ) {R : ℝ},
        tsupport (chartSmoothExt (n := n) (M := M) α f) ⊆
            Metric.ball (0 : EuN) R →
          eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
                (I := I_hs) (M := M) α f)
              2
              ((volume : Measure
                (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))).restrict
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                  (I := I_hs) (M := M) α)) ≤
            A * eLpNorm (chartSmoothExt (n := n) (M := M) α f) 2
              (volume.restrict (Metric.ball (0 : EuN) R)) := by
  classical
  let e : EuN ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) :=
    toEuclidean (E := EuN)
  let μe : Measure EuN := Measure.map
    (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN)
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))))
  let c : ℝ≥0 := Measure.addHaarScalarFactor μe (volume : Measure EuN)
  let A : ℝ≥0∞ := ↑(c ^ (2 : ℝ≥0∞).toReal⁻¹)
  have hc : c ≠ 0 := by
    exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      μe (volume : Measure EuN)).ne'
  have hc_pos : 0 < c := bot_lt_iff_ne_bot.mpr hc
  have hμe : μe = c • (volume : Measure EuN) :=
    Measure.isAddLeftInvariant_eq_smul μe (volume : Measure EuN)
  refine ⟨A, ?_, by simp [A], ?_⟩
  · simp only [A, ENNReal.coe_pos]
    positivity
  intro f R hsupp
  let raw : EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
      (I := I_hs) (M := M) α f
  let ext : EuN → ℝ := chartSmoothExt (n := n) (M := M) α f
  have hraw : raw = fun y => ext (e.symm y) := by
    exact chartPushedRaw_eq_chartSmoothExt_comp_toEuclidean_symm
      (n := n) (M := M) α f
  have he : MeasurableEmbedding (e.symm :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN) :=
    e.symm.toHomeomorph.measurableEmbedding
  have hfull : eLpNorm raw 2
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))) =
      eLpNorm ext 2 μe := by
    rw [hraw]
    change eLpNorm (ext ∘ (e.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))) =
      eLpNorm ext 2 (Measure.map
        (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN)
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))))
    exact (MeasurableEmbedding.eLpNorm_map_measure
        (μ := (volume : Measure
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))))
        (f := (e.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN))
        (g := ext) (p := (2 : ℝ≥0∞)) he).symm
  have hrestrict : eLpNorm ext 2 (volume : Measure EuN) =
      eLpNorm ext 2 (volume.restrict (Metric.ball (0 : EuN) R)) := by
    have heq : ext = (Metric.ball (0 : EuN) R).indicator ext := by
      funext z
      by_cases hz : z ∈ Metric.ball (0 : EuN) R
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        exact image_eq_zero_of_notMem_tsupport (fun hzs => hz (hsupp hzs))
    calc
      eLpNorm ext 2 volume =
          eLpNorm ((Metric.ball (0 : EuN) R).indicator ext) 2 volume := by
        rw [← heq]
      _ = eLpNorm ext 2 (volume.restrict (Metric.ball (0 : EuN) R)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
  refine (eLpNorm_mono_measure raw Measure.restrict_le_self).trans ?_
  rw [hfull, hμe, eLpNorm_smul_measure_of_ne_zero' hc, hrestrict]
  rfl

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartSmoothExt_sub (α : M) (f h : M → ℝ) :
    chartSmoothExt (n := n) (M := M) α (fun x => f x - h x) =
      fun z => chartSmoothExt (n := n) (M := M) α f z -
        chartSmoothExt (n := n) (M := M) α h z := by
  classical
  funext z
  unfold chartSmoothExt
  split_ifs <;> ring

private lemma tsupport_sub_subset_union
    {X : Type*} [TopologicalSpace X] (f h : X → ℝ) :
    tsupport (fun x => f x - h x) ⊆ tsupport f ∪ tsupport h := by
  rw [tsupport]
  refine ((isClosed_tsupport f).union (isClosed_tsupport h)).closure_subset_iff.mpr ?_
  intro x hx
  by_contra hx_union
  rw [Set.mem_union, not_or] at hx_union
  apply hx
  change f x - h x = 0
  rw [image_eq_zero_of_notMem_tsupport hx_union.1,
    image_eq_zero_of_notMem_tsupport hx_union.2, sub_zero]

private lemma tsupport_pou_mul_sub_subset_tsupport_pou
    (α : M) (f h : M → ℝ) :
    tsupport (fun x =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * f x -
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * h x) ⊆
      tsupport
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) := by
  refine (tsupport_sub_subset_union
    (fun x =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * f x)
    (fun x =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * h x)).trans ?_
  exact union_subset
    (tsupport_mul_subset_left (f :=
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ)) (g := f))
    (tsupport_mul_subset_left (f :=
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ)) (g := h))

private lemma eLpNorm_sub_cauchy_of_tendsto_zero
    {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {v : ℕ → X → ℝ} {w : X → ℝ}
    (hconv : Tendsto
      (fun k => eLpNorm (fun x => v k x - w x) 2 μ) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        eLpNorm (fun x => v j x - v k x) 2 μ ≤ ENNReal.ofReal ε := by
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero] at hconv
  rcases hconv (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (by linarith)) with ⟨N, hN⟩
  refine ⟨N, fun j hj k hk => ?_⟩
  have htriangle : eLpNorm (fun x => v j x - v k x) 2 μ ≤
      eLpNorm (fun x => v j x - w x) 2 μ +
        eLpNorm (fun x => w x - v k x) 2 μ := by
    have hfun : (fun x => v j x - v k x) =
        fun x => (v j x - w x) + (w x - v k x) := by
      funext x
      ring
    rw [hfun]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hswap : eLpNorm (fun x => w x - v k x) 2 μ =
      eLpNorm (fun x => v k x - w x) 2 μ := by
    have hfun : (fun x => w x - v k x) = -(fun x => v k x - w x) := by
      funext x
      simp
    rw [hfun, eLpNorm_neg]
  rw [hswap] at htriangle
  refine htriangle.trans ?_
  have hj' := hN j hj
  have hk' := hN k hk
  calc
    eLpNorm (fun x => v j x - w x) 2 μ +
        eLpNorm (fun x => v k x - w x) 2 μ ≤
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add hj' hk'
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ ε / 2)
        (by linarith : (0 : ℝ) ≤ ε / 2)]
      congr 1
      ring

private lemma eLpNorm_pou_mul_sub_cauchy_of_chart_tendsto
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : ℕ → M → ℝ}
    (hu_smooth : ∀ k, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ (u k))
    (α : M) {φ : ℕ → ℕ} {R : ℝ}
    (hsupp : ∀ k, tsupport
      (chartSmoothExt (n := n) (M := M) α
        (fun x : M =>
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)) ⊆
      Metric.ball (0 : EuN) R)
    {w : EuN → ℝ}
    (hconv : Tendsto
      (fun k => eLpNorm
        (fun z => chartSmoothExt (n := n) (M := M) α
            (fun x : M =>
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x) z - w z)
        2 (volume.restrict (Metric.ball (0 : EuN) R)))
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        eLpNorm
          (fun x : M =>
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x -
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)
          2
          (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I_hs) g
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)) ≤
          ENNReal.ofReal ε := by
  classical
  let v : ℕ → EuN → ℝ := fun k =>
    chartSmoothExt (n := n) (M := M) α
      (fun x : M =>
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset
      (I := I_hs) (M := M) g α
      (isClosed_tsupport
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ)).isCompact
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α)
      (p := 2) (by norm_num) (by norm_num)
  obtain ⟨A, hA_pos, hA_top, hA_bound⟩ :=
    exists_eLpNorm_chartPushedRaw_le_const_mul_chartSmoothExt
      (n := n) (M := M) α
  let D : ℝ := C * A.toReal
  have hA_toReal_pos : 0 < A.toReal := ENNReal.toReal_pos hA_pos.ne' hA_top
  have hD_pos : 0 < D := mul_pos hC_pos hA_toReal_pos
  intro ε hε
  rcases eLpNorm_sub_cauchy_of_tendsto_zero hconv
      (ε / D) (div_pos hε hD_pos) with ⟨N, hN⟩
  refine ⟨N, fun j hj k hk => ?_⟩
  let f : M → ℝ := fun x =>
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x
  let h : M → ℝ := fun x =>
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x
  have hf_meas : Measurable f :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯).contMDiff.continuous.measurable.mul
      (hu_smooth (φ j)).continuous.measurable
  have hh_meas : Measurable h :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯).contMDiff.continuous.measurable.mul
      (hu_smooth (φ k)).continuous.measurable
  have hglobal := hC_bound (hf_meas.sub hh_meas)
    (tsupport_pou_mul_sub_subset_tsupport_pou
      (n := n) (M := M) α (u (φ j)) (u (φ k)))
  have hext_supp : tsupport
      (chartSmoothExt (n := n) (M := M) α (fun x => f x - h x)) ⊆
        Metric.ball (0 : EuN) R := by
    rw [chartSmoothExt_sub (n := n) (M := M)]
    exact (tsupport_sub_subset_union (v j) (v k)).trans
      (union_subset (hsupp j) (hsupp k))
  have hraw := hA_bound (fun x => f x - h x) hext_supp
  rw [chartSmoothExt_sub (n := n) (M := M)] at hraw
  have hlocal := hN j hj k hk
  have hD_eq : ENNReal.ofReal D = ENNReal.ofReal C * A := by
    change ENNReal.ofReal (C * A.toReal) = ENNReal.ofReal C * A
    rw [ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_toReal hA_top]
  calc
    eLpNorm (fun x => f x - h x) 2
        (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I_hs) g
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)) ≤
      ENNReal.ofReal C *
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
            (I := I_hs) (M := M) α (fun x => f x - h x))
          2
          ((volume : Measure
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I_hs) (M := M) α)) := hglobal
    _ ≤ ENNReal.ofReal C *
        (A * eLpNorm (fun z => v j z - v k z) 2
          (volume.restrict (Metric.ball (0 : EuN) R))) :=
      by gcongr
    _ ≤ ENNReal.ofReal C * (A * ENNReal.ofReal (ε / D)) :=
      by gcongr
    _ = (ENNReal.ofReal C * A) * ENNReal.ofReal (ε / D) := by
      rw [mul_assoc]
    _ = ENNReal.ofReal D * ENNReal.ofReal (ε / D) := by rw [hD_eq]
    _ = ENNReal.ofReal (D * (ε / D)) :=
      (ENNReal.ofReal_mul hD_pos.le).symm
    _ = ENNReal.ofReal ε := by
      congr 1
      field_simp

theorem rellich_kondrachov_chart_seq_of_tsupport_subset_interior
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : ℕ → M → ℝ}
    (hu_smooth : ∀ k, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ (u k))
    (hu_int : ∀ k,
      tsupport (u k) ⊆ (modelWithCornersEuclideanHalfSpace n).interior M)
    {C : ℝ}
    (hu_bdd : ∀ k, wkpNormChart (n := n) (M := M) 1 2 (u k) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u_lim : M → ℝ,
        MemLp u_lim 2
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            (I := I_hs) (M := M) g) ∧
        Tendsto
          (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) 2
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
              (I := I_hs) (M := M) g))
          atTop (𝓝 0) := by
  classical
  let μg : Measure M :=
    DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I_hs) g
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
  let _ : IsFiniteMeasure μg :=
    DifferentialGeometry.Integral.Measure.riemannianMeasure_isFiniteMeasure_of_compactSpace
      (I := I_hs) (M := M) g
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
  let S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I_hs) (M := M)
  rcases exists_diagonal_chart_rellich_subseq
      (n := n) (M := M) g hu_smooth hu_int hu_bdd S with
    ⟨φ, hφ, hcharts⟩
  let fSeq : ℕ → M → ℝ := fun k => u (φ k)
  have hf_memLp : ∀ k, MemLp (fSeq k) 2 μg := by
    intro k
    exact (hu_smooth (φ k)).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_cauchy : Tendsto
      (fun jk : ℕ × ℕ => eLpNorm (fSeq jk.1 - fSeq jk.2) 2 μg)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst ε
      exact ⟨(0, 0), fun _ _ => le_top⟩
    let d : ℕ := S.attach.card + 1
    have hd_pos : 0 < d := Nat.zero_lt_succ _
    have hd_ne : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hquot_pos : 0 < ε / (d : ℝ≥0∞) :=
      ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top d)
    have hquot_top : ε / (d : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.div_ne_top hε_top hd_ne
    let δ : ℝ := (ε / (d : ℝ≥0∞)).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hquot_pos.ne' hquot_top
    have hN_exists : ∀ α : {x : M // x ∈ S},
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
          eLpNorm
            (fun x : M =>
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
                  : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x -
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
                  : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)
            2 μg ≤ ENNReal.ofReal δ := by
      intro α
      rcases hcharts α.1 α.2 with ⟨R, hR, hsupp, w, _hw, hconv⟩
      exact eLpNorm_pou_mul_sub_cauchy_of_chart_tendsto
        (n := n) (M := M) g hu_smooth α.1 hsupp hconv δ hδ_pos
    choose N hN using hN_exists
    let Nmax : ℕ := S.attach.sup N
    refine ⟨(Nmax, Nmax), ?_⟩
    rintro ⟨j, k⟩ hjk
    have hj_ge : ∀ α ∈ S.attach, j ≥ N α := fun α hα =>
      le_trans (Finset.le_sup (f := N) hα) hjk.1
    have hk_ge : ∀ α ∈ S.attach, k ≥ N α := fun α hα =>
      le_trans (Finset.le_sup (f := N) hα) hjk.2
    have hdiff_eq : (fun x : M => u (φ j) x - u (φ k) x) =
        fun x => ∑ α ∈ S.attach,
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x) := by
      funext x
      rw [Finset.sum_sub_distrib]
      have hsum_j :
          ∑ α ∈ S.attach,
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x = u (φ j) x := by
        have h_attach := Finset.sum_attach S
          (f := fun α : M =>
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x)
        rw [h_attach, ← Finset.sum_mul]
        change (∑ α ∈ S,
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : M → ℝ) x) * u (φ j) x = u (φ j) x
        rw [show S =
          DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
            (I := I_hs) (M := M) from rfl]
        rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one,
          one_mul]
      have hsum_k :
          ∑ α ∈ S.attach,
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x = u (φ k) x := by
        have h_attach := Finset.sum_attach S
          (f := fun α : M =>
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)
        rw [h_attach, ← Finset.sum_mul]
        change (∑ α ∈ S,
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
            : M → ℝ) x) * u (φ k) x = u (φ k) x
        rw [show S =
          DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
            (I := I_hs) (M := M) from rfl]
        rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one,
          one_mul]
      rw [hsum_j, hsum_k]
    have hsum_fun : (fun x : M => ∑ α ∈ S.attach,
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)) =
        ∑ α ∈ S.attach, fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x -
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
              : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x) := by
      funext x
      rw [Finset.sum_apply]
    rw [show fSeq j - fSeq k = fun x => u (φ j) x - u (φ k) x from rfl,
      hdiff_eq, hsum_fun]
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    have hterm : ∀ α ∈ S.attach,
        eLpNorm
          (fun x : M =>
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ j) x -
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.1
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)
          2 μg ≤ ENNReal.ofReal δ := fun α _ =>
      hN α j (hj_ge α (Finset.mem_attach S α)) k
        (hk_ge α (Finset.mem_attach S α))
    refine (Finset.sum_le_sum hterm).trans ?_
    have hδ_eq : ENNReal.ofReal δ = ε / (d : ℝ≥0∞) :=
      ENNReal.ofReal_toReal hquot_top
    rw [Finset.sum_const, nsmul_eq_mul, hδ_eq]
    calc
      (S.attach.card : ℝ≥0∞) * (ε / (d : ℝ≥0∞)) ≤
          (d : ℝ≥0∞) * (ε / (d : ℝ≥0∞)) := by
        gcongr
        exact_mod_cast Nat.le_succ S.attach.card
      _ = ε := ENNReal.mul_div_cancel hd_ne (ENNReal.natCast_ne_top d)
  rcases BareFunction.scalar_cauchy_to_limit
      (μ := μg) (p := 2) (by norm_num) (by norm_num) hf_memLp hf_cauchy with
    ⟨u_lim, hu_lim, hlim⟩
  refine ⟨φ, hφ, u_lim, ?_, ?_⟩
  · simpa [μg, DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_def]
      using hu_lim
  · rw [DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_def]
    change Tendsto
      (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) 2 μg) atTop (𝓝 0)
    have heq : (fun k => eLpNorm (fSeq k - u_lim) 2 μg) =
        fun k => eLpNorm (fun x => u (φ k) x - u_lim x) 2 μg := by
      funext k
      apply eLpNorm_congr_ae
      exact Filter.Eventually.of_forall fun x => rfl
    rw [← heq]
    exact hlim

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/WithBoundary/Embedding/Rellich.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletCompactness.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary
namespace Dirichlet

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma eLpNorm_smoothScalarDirichlet_le_norm
    {g : SmoothRiemannianMetric (I_half n) M} (s : SmoothScalarDirichlet g) :
    eLpNorm s.toFun 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) ≤
      ENNReal.ofReal ‖s‖ := by
  have h_norm_le : ‖smoothToLpDirichlet g s‖ ≤ ‖s‖ := s.norm_smoothToLp_le
  have h_lp_norm_def :
      ‖smoothToLpDirichlet g s‖ =
        (eLpNorm s.toFun 2
          (riemannianVolumeMeasure (I := I_half n) (M := M) g)).toReal := by
    unfold smoothToLpDirichlet
    rw [smoothToLpInterior_apply, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp s.memLp_two)
  have h_finite : eLpNorm s.toFun 2
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) ≠ ⊤ :=
    s.memLp_two.eLpNorm_ne_top
  have h_real : (eLpNorm s.toFun 2
      (riemannianVolumeMeasure (I := I_half n) (M := M) g)).toReal ≤ ‖s‖ := by
    rw [← h_lp_norm_def]
    exact h_norm_le
  rw [show eLpNorm s.toFun 2
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) =
      ENNReal.ofReal (eLpNorm s.toFun 2
        (riemannianVolumeMeasure (I := I_half n) (M := M) g)).toReal from
    (ENNReal.ofReal_toReal h_finite).symm]
  exact ENNReal.ofReal_le_ofReal h_real

lemma sqrt_g_inner_grad_smoothScalarDirichlet_memLp_two
    {g : SmoothRiemannianMetric (I_half n) M} (s : SmoothScalarDirichlet g) :
    MemLp (fun x : M => Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)))
      2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I_half n) (M := M) g
  have h_cont : Continuous (fun x : M => Real.sqrt
      (g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x))) :=
    Real.continuous_sqrt.comp
      (DifferentialGeometry.Geometry.Operator.WithBoundary.continuous_g_inner_gradFun_gradFun
        (M := M) g s.smooth s.smooth)
  exact h_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eLpNorm_sqrt_g_inner_grad_smoothScalarDirichlet_le_norm
    {g : SmoothRiemannianMetric (I_half n) M} (s : SmoothScalarDirichlet g) :
    eLpNorm (fun x : M => Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)))
      2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) ≤
        ENNReal.ofReal ‖s‖ := by
  set f : M → ℝ := fun x : M => Real.sqrt
    (g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)) with hf_def
  have hf_memLp : MemLp f 2
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    sqrt_g_inner_grad_smoothScalarDirichlet_memLp_two s
  set Fp : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    hf_memLp.toLp f with hFp_def
  have h_norm_sq : ‖Fp‖ ^ 2 = ∫ x, f x * f x
      ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
    have h := real_inner_self_eq_norm_sq Fp
    rw [L2.inner_def (𝕜 := ℝ)] at h
    have hae : (fun x : M =>
        @inner ℝ _ _ ((Fp : Lp ℝ 2 _) x) ((Fp : Lp ℝ 2 _) x)) =ᵐ[
          riemannianVolumeMeasure (I := I_half n) (M := M) g]
        (fun x : M => f x * f x) := by
      filter_upwards [MemLp.coeFn_toLp hf_memLp] with x hx
      rw [hx]
      rfl
    rw [integral_congr_ae hae] at h
    exact h.symm
  have h_f_sq : ∀ x : M, f x * f x =
      g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x) := by
    intro x
    have h_nonneg : 0 ≤ g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x) :=
      SmoothRiemannianMetric_inner_self_nonneg g x _
    rw [hf_def, show Real.sqrt _ * Real.sqrt _ = (Real.sqrt _) ^ 2 from (sq _).symm]
    exact Real.sq_sqrt h_nonneg
  rw [show (fun x : M => f x * f x) = fun x => g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x) from
    funext h_f_sq] at h_norm_sq
  have h_decomp : ‖s‖ ^ 2 =
      (∫ x, s.toFun x * s.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) +
      (∫ x, g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) := by
    rw [s.norm_sq_eq_inner_self]
    rfl
  have h_grad_le : (∫ x, g.inner x
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
      (DifferentialGeometry.Geometry.Operator.gradFun (I := I_half n) g s.toFun x)
      ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) ≤ ‖s‖ ^ 2 := by
    linarith [s.integral_mul_self_nonneg]
  have h_Fp_norm_le : ‖Fp‖ ≤ ‖s‖ := by
    have h_sq : ‖Fp‖ ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [h_norm_sq]
      exact h_grad_le
    exact (abs_le_of_sq_le_sq' h_sq (norm_nonneg _)).2
  have h_lp_norm_def : ‖Fp‖ =
      (eLpNorm f 2
        (riemannianVolumeMeasure (I := I_half n) (M := M) g)).toReal := by
    rw [hFp_def, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp hf_memLp)
  have h_finite : eLpNorm f 2
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) ≠ ⊤ :=
    hf_memLp.eLpNorm_ne_top
  rw [show eLpNorm f 2
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) =
      ENNReal.ofReal (eLpNorm f 2
        (riemannianVolumeMeasure (I := I_half n) (M := M) g)).toReal from
    (ENNReal.ofReal_toReal h_finite).symm]
  apply ENNReal.ofReal_le_ofReal
  rw [← h_lp_norm_def]
  exact h_Fp_norm_le

theorem smoothScalarDirichlet_memWkpChart
    {g : SmoothRiemannianMetric (I_half n) M} (s : SmoothScalarDirichlet g) :
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.MemWkpChart
      (n := n) (M := M) 1 (2 : ℝ≥0∞) s.toFun := by
  apply DifferentialGeometry.Analysis.Sobolev.WithBoundary.MemWkpChart_of_contMDiff_AllChartsInteriorSupport
    (n := n) (M := M) (p := (2 : ℝ≥0∞))
  · norm_num
  · exact s.smooth
  · exact DifferentialGeometry.Analysis.Sobolev.WithBoundary.allChartsInteriorSupport_of_tsupport_subset_interior
      (n := n) (M := M) s.interior_support

theorem exists_smoothScalarDirichlet_wkpNormChart_bound
    (g : SmoothRiemannianMetric (I_half n) M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : SmoothScalarDirichlet g,
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.wkpNormChart
            (n := n) (M := M) 1 2 s.toFun ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖s‖ := by
  obtain ⟨C₀, hC₀_nonneg, hC₀_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.EquivalenceReverse.wkpNormChart_le_const_mul_intrinsicLpComponents_smooth_uniform
      (n := n) (M := M) g
  refine ⟨2 * C₀, mul_nonneg (by norm_num) hC₀_nonneg, ?_⟩
  intro s
  have hC := hC₀_bound s.smooth
    (DifferentialGeometry.Analysis.Sobolev.WithBoundary.allChartsInteriorSupport_of_tsupport_subset_interior
      (n := n) (M := M) s.interior_support)
  have hsum :
      eLpNorm s.toFun 2
          (riemannianVolumeMeasure (I := I_half n) (M := M) g) +
        eLpNorm (fun x : M => Real.sqrt
          (g.inner x
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := I_half n) g s.toFun x)
            (DifferentialGeometry.Geometry.Operator.gradFun
              (I := I_half n) g s.toFun x))) 2
          (riemannianVolumeMeasure (I := I_half n) (M := M) g) ≤
      ENNReal.ofReal ‖s‖ + ENNReal.ofReal ‖s‖ :=
    add_le_add (eLpNorm_smoothScalarDirichlet_le_norm s)
      (eLpNorm_sqrt_g_inner_grad_smoothScalarDirichlet_le_norm s)
  have hnorm : ENNReal.ofReal ‖s‖ + ENNReal.ofReal ‖s‖ =
      ENNReal.ofReal (2 * ‖s‖) := by
    rw [← ENNReal.ofReal_add (norm_nonneg s) (norm_nonneg s)]
    congr 1
    ring
  rw [hnorm] at hsum
  calc
    _ ≤ ENNReal.ofReal C₀ *
        (eLpNorm s.toFun 2
            (riemannianVolumeMeasure (I := I_half n) (M := M) g) +
          eLpNorm (fun x : M => Real.sqrt
            (g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I_half n) g s.toFun x)
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I_half n) g s.toFun x))) 2
            (riemannianVolumeMeasure (I := I_half n) (M := M) g)) := hC
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (2 * ‖s‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ENNReal.ofReal (2 * C₀) * ENNReal.ofReal ‖s‖ := by
      rw [← ENNReal.ofReal_mul hC₀_nonneg]
      simp [ENNReal.ofReal_mul, hC₀_nonneg]
      ring

abbrev DirichletChartWkp
    : Type _ :=
  DifferentialGeometry.Analysis.Sobolev.WithBoundary.WkpChart
    (n := n) (M := M) 1 2 (by norm_num)

abbrev H1ComplDirichletChartWkp
    : Type _ :=
  UniformSpace.Completion (DirichletChartWkp (n := n) (M := M))

noncomputable def smoothToDirichletChartWkpLin
    (g : SmoothRiemannianMetric (I_half n) M) :
    SmoothScalarDirichlet g →ₗ[ℝ] DirichletChartWkp (n := n) (M := M) :=
  { toFun := fun s =>
      ⟨s.toFun, smoothScalarDirichlet_memWkpChart (n := n) (M := M) s⟩
    map_add' := by
      intro s t
      apply Subtype.ext
      rfl
    map_smul' := by
      intro c s
      apply Subtype.ext
      rfl }

theorem smoothToDirichletChartWkpLin_norm_le
    (g : SmoothRiemannianMetric (I_half n) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : SmoothScalarDirichlet g,
      ‖smoothToDirichletChartWkpLin (n := n) (M := M) g s‖ ≤ C * ‖s‖ := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ :=
    exists_smoothScalarDirichlet_wkpNormChart_bound (n := n) (M := M) g
  refine ⟨C, hC_nonneg, ?_⟩
  intro s
  have h_bound := hC_bound s
  change (DifferentialGeometry.Analysis.Sobolev.WithBoundary.wkpNormChart
      (n := n) (M := M) 1 2 s.toFun).toReal ≤ C * ‖s‖
  have h_rhs_top : ENNReal.ofReal C * ENNReal.ofReal ‖s‖ ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h_toReal := ENNReal.toReal_mono h_rhs_top h_bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg s)] at h_toReal
  simpa [ENNReal.toReal_ofReal hC_nonneg] using h_toReal

noncomputable def smoothToDirichletChartWkp
    (g : SmoothRiemannianMetric (I_half n) M) :
    SmoothScalarDirichlet g →L[ℝ] DirichletChartWkp (n := n) (M := M) := by
  classical
  let h := smoothToDirichletChartWkpLin_norm_le (n := n) (M := M) g
  exact (smoothToDirichletChartWkpLin (n := n) (M := M) g).mkContinuous
    (Classical.choose h) (Classical.choose_spec h).2

noncomputable def smoothToH1ComplDirichletChartWkp
    (g : SmoothRiemannianMetric (I_half n) M) :
    SmoothScalarDirichlet g →L[ℝ]
      H1ComplDirichletChartWkp (n := n) (M := M) :=
  (UniformSpace.Completion.toComplL :
      DirichletChartWkp (n := n) (M := M) →L[ℝ]
        H1ComplDirichletChartWkp (n := n) (M := M)).comp
    (smoothToDirichletChartWkp (n := n) (M := M) g)

private lemma isUniformInducing_smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (I_half n) M) :
    IsUniformInducing (smoothToH1ComplDirichlet g) := by
  change IsUniformInducing (UniformSpace.Completion.toComplL :
    SmoothScalarDirichlet g →L[ℝ] H1ComplDirichlet g)
  rw [show (UniformSpace.Completion.toComplL :
      SmoothScalarDirichlet g → H1ComplDirichlet g) =
      ((↑) : SmoothScalarDirichlet g →
        UniformSpace.Completion (SmoothScalarDirichlet g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalarDirichlet g)

noncomputable def H1ComplDirichletToChartWkp
    (g : SmoothRiemannianMetric (I_half n) M) :
    H1ComplDirichlet g →L[ℝ]
      H1ComplDirichletChartWkp (n := n) (M := M) :=
  ContinuousLinearMap.extend
    (smoothToH1ComplDirichletChartWkp (n := n) (M := M) g)
    (smoothToH1ComplDirichlet g)

@[simp] theorem H1ComplDirichletToChartWkp_smoothToH1ComplDirichlet
    (g : SmoothRiemannianMetric (I_half n) M)
    (s : SmoothScalarDirichlet g) :
    H1ComplDirichletToChartWkp (n := n) (M := M) g
        (smoothToH1ComplDirichlet g s) =
      (smoothToDirichletChartWkp (n := n) (M := M) g s :
        H1ComplDirichletChartWkp (n := n) (M := M)) := by
  unfold H1ComplDirichletToChartWkp
  rw [ContinuousLinearMap.extend_eq
    (smoothToH1ComplDirichletChartWkp (n := n) (M := M) g)
    (e := smoothToH1ComplDirichlet g)
    (denseRange_smoothToH1ComplDirichlet g)
    (isUniformInducing_smoothToH1ComplDirichlet (n := n) (M := M) g) s]
  rfl

private lemma exists_smooth_close_to_H1ComplDirichlet
    (g : SmoothRiemannianMetric (I_half n) M)
    (v : H1ComplDirichlet g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : SmoothScalarDirichlet g,
      ‖v - smoothToH1ComplDirichlet g s‖ < δ := by
  have h_dense : DenseRange (smoothToH1ComplDirichlet g) :=
    denseRange_smoothToH1ComplDirichlet g
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall] at h_dense
  have hv_in : v ∈ closure (Set.range (smoothToH1ComplDirichlet g)) := h_dense v
  rw [Metric.mem_closure_iff] at hv_in
  obtain ⟨q, ⟨s, hs_eq⟩, hs_close⟩ := hv_in δ hδ
  refine ⟨s, ?_⟩
  rw [show smoothToH1ComplDirichlet g s = q from hs_eq]
  rwa [dist_eq_norm] at hs_close

theorem norm_H1ComplDirichletToLp_apply_le
    (g : SmoothRiemannianMetric (I_half n) M)
    (v : H1ComplDirichlet g) :
    ‖H1ComplDirichletToLp g v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on
    (α := SmoothScalarDirichlet g) v ?_ ?_
  · exact isClosed_le (H1ComplDirichletToLp g).continuous.norm continuous_norm
  · intro s
    have h_eq : H1ComplDirichletToLp g ((s : H1ComplDirichlet g)) =
        smoothToLpDirichlet g s := by
      change H1ComplDirichletToLp g (smoothToH1ComplDirichlet g s) =
        smoothToLpDirichlet g s
      exact H1ComplDirichletToLp_smoothToH1ComplDirichlet g s
    have h_norm : ‖((s : H1ComplDirichlet g) : H1ComplDirichlet g)‖ = ‖s‖ := by
      exact UniformSpace.Completion.norm_coe s
    rw [h_eq, h_norm]
    exact s.norm_smoothToLp_le

theorem H1ComplDirichletToLp_isCompactOperator
    (g : SmoothRiemannianMetric (I_half n) M) :
    IsCompactOperator (H1ComplDirichletToLp g) := by
  classical
  have h_iff := isCompactOperator_iff_isCompact_closure_image_closedBall
    (H1ComplDirichletToLp g : H1ComplDirichlet g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) zero_lt_one
  refine h_iff.mpr ?_
  rw [isCompact_iff_isSeqCompact]
  set T : H1ComplDirichlet g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    H1ComplDirichletToLp g with hT_def
  intro y hy_in_closure
  have h_choose_z : ∀ k : ℕ,
      ∃ z ∈ T '' Metric.closedBall (0 : H1ComplDirichlet g) 1,
        dist (y k) z < 1 / (k + 1 : ℝ) := by
    intro k
    have h_pos : (0 : ℝ) < 1 / (k + 1) := by positivity
    have hy_k := hy_in_closure k
    rw [Metric.mem_closure_iff] at hy_k
    exact hy_k _ h_pos
  choose z hz_mem hz_close using h_choose_z
  have h_choose_x : ∀ k : ℕ,
      ∃ x ∈ Metric.closedBall (0 : H1ComplDirichlet g) 1, T x = z k :=
    fun k => hz_mem k
  choose x hx_mem hx_eq using h_choose_x
  have h_choose_s : ∀ k : ℕ, ∃ s : SmoothScalarDirichlet g,
      ‖x k - smoothToH1ComplDirichlet g s‖ < 1 / (k + 1 : ℝ) := by
    intro k
    exact exists_smooth_close_to_H1ComplDirichlet g (x k) (by positivity)
  choose s hs_close using h_choose_s
  have h_x_norm : ∀ k : ℕ, ‖x k‖ ≤ 1 := by
    intro k
    have hx_k := hx_mem k
    rwa [Metric.mem_closedBall, dist_zero_right] at hx_k
  have h_s_isometric : ∀ k : ℕ,
      ‖smoothToH1ComplDirichlet g (s k)‖ = ‖s k‖ := by
    intro k
    change ‖((s k : H1ComplDirichlet g) : H1ComplDirichlet g)‖ = ‖s k‖
    exact UniformSpace.Completion.norm_coe (s k)
  have h_s_norm_le_two : ∀ k : ℕ, ‖s k‖ ≤ 2 := by
    intro k
    have h_close : ‖x k - smoothToH1ComplDirichlet g (s k)‖ ≤ 1 := by
      have h_inv_le_one : (1 : ℝ) / (k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.le_add_left 1 k
      exact (hs_close k).le.trans h_inv_le_one
    have h_tri : ‖smoothToH1ComplDirichlet g (s k)‖ ≤
        ‖x k‖ + ‖x k - smoothToH1ComplDirichlet g (s k)‖ := by
      have h_id : smoothToH1ComplDirichlet g (s k) =
          x k - (x k - smoothToH1ComplDirichlet g (s k)) := by abel
      calc
        ‖smoothToH1ComplDirichlet g (s k)‖ =
            ‖x k - (x k - smoothToH1ComplDirichlet g (s k))‖ := congrArg norm h_id
        _ ≤ ‖x k‖ + ‖x k - smoothToH1ComplDirichlet g (s k)‖ :=
          norm_sub_le (x k) (x k - smoothToH1ComplDirichlet g (s k))
    rw [← h_s_isometric k]
    linarith [h_x_norm k]
  obtain ⟨C₀, hC₀_nonneg, hC₀_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.EquivalenceReverse.wkpNormChart_le_const_mul_intrinsicLpComponents_smooth_uniform
      (n := n) (M := M) g
  have h_wkp_bound : ∀ k : ℕ,
      DifferentialGeometry.Analysis.Sobolev.WithBoundary.wkpNormChart
          (n := n) (M := M) 1 2 (s k).toFun ≤
        ENNReal.ofReal (4 * C₀) := by
    intro k
    have h := hC₀_bound (s k).smooth
      (DifferentialGeometry.Analysis.Sobolev.WithBoundary.allChartsInteriorSupport_of_tsupport_subset_interior
        (n := n) (M := M) (s k).interior_support)
    have h_l2 := eLpNorm_smoothScalarDirichlet_le_norm (s k)
    have h_grad := eLpNorm_sqrt_g_inner_grad_smoothScalarDirichlet_le_norm (s k)
    have h_sum_le :
        eLpNorm (s k).toFun 2
            (riemannianVolumeMeasure (I := I_half n) (M := M) g) +
          eLpNorm (fun q : M => Real.sqrt
            (g.inner q
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I_half n) g (s k).toFun q)
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I_half n) g (s k).toFun q))) 2
            (riemannianVolumeMeasure (I := I_half n) (M := M) g) ≤
          ENNReal.ofReal ‖s k‖ + ENNReal.ofReal ‖s k‖ :=
      add_le_add h_l2 h_grad
    have h_norm_sum : ENNReal.ofReal ‖s k‖ + ENNReal.ofReal ‖s k‖ ≤
        ENNReal.ofReal 4 := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [h_s_norm_le_two k])
    have h_step :
        DifferentialGeometry.Analysis.Sobolev.WithBoundary.wkpNormChart
            (n := n) (M := M) 1 2 (s k).toFun ≤
          ENNReal.ofReal C₀ * ENNReal.ofReal 4 := by
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left (h_sum_le.trans h_norm_sum) zero_le
    rw [← ENNReal.ofReal_mul hC₀_nonneg] at h_step
    simpa [mul_comm] using h_step
  obtain ⟨φ, hφ, u_lim, hu_lim, hu_tendsto⟩ :=
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.rellich_kondrachov_chart_seq_of_tsupport_subset_interior
      (n := n) (M := M) g (fun k => (s k).smooth)
      (fun k => (s k).interior_support) h_wkp_bound
  set L : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    hu_lim.toLp u_lim with hL_def
  have h_smooth_tendsto :
      Tendsto (fun k => smoothToLpDirichlet g (s (φ k))) atTop (𝓝 L) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f := fun k => (s (φ k)).toFun)
      (f_ℒp := fun k => (s (φ k)).memLp_two)
      (f_lim := u_lim) (f_lim_ℒp := hu_lim)).mpr hu_tendsto
    rw [hL_def]
    refine h.congr' (Filter.Eventually.of_forall fun k => ?_)
    unfold smoothToLpDirichlet
    exact smoothToLpInterior_apply g (s (φ k))
  have h_y_tendsto : Tendsto (fun k => y (φ k)) atTop (𝓝 L) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h_vanish : Tendsto
        (fun k : ℕ => (2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 2 * 0 by ring]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h_dist : Tendsto
        (fun k => dist (smoothToLpDirichlet g (s (φ k))) L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp h_smooth_tendsto
    have h_upper : Tendsto
        (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1)) +
          dist (smoothToLpDirichlet g (s (φ k))) L) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 0 + 0 by ring]
      exact h_vanish.add h_dist
    refine squeeze_zero (fun k => dist_nonneg) ?_ h_upper
    intro k
    have h_yz : dist (y (φ k)) (z (φ k)) < 1 / ((φ k : ℝ) + 1) := hz_close (φ k)
    have hT_s_eq : smoothToLpDirichlet g (s (φ k)) =
        T (smoothToH1ComplDirichlet g (s (φ k))) := by
      rw [hT_def]
      exact (H1ComplDirichletToLp_smoothToH1ComplDirichlet g (s (φ k))).symm
    have h_zs_eq : z (φ k) - smoothToLpDirichlet g (s (φ k)) =
        T (x (φ k) - smoothToH1ComplDirichlet g (s (φ k))) := by
      rw [← hx_eq (φ k), hT_s_eq, ← T.map_sub]
    have h_zs_le :
        dist (z (φ k)) (smoothToLpDirichlet g (s (φ k))) ≤
          ‖x (φ k) - smoothToH1ComplDirichlet g (s (φ k))‖ := by
      rw [dist_eq_norm, h_zs_eq, hT_def]
      exact norm_H1ComplDirichletToLp_apply_le g _
    have h_inv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hφ.le_apply 1
    calc
      dist (y (φ k)) L ≤
          dist (y (φ k)) (z (φ k)) + dist (z (φ k)) L := dist_triangle _ _ _
      _ ≤ dist (y (φ k)) (z (φ k)) +
          (dist (z (φ k)) (smoothToLpDirichlet g (s (φ k))) +
            dist (smoothToLpDirichlet g (s (φ k))) L) := by
        gcongr
        exact dist_triangle _ _ _
      _ ≤ 1 / ((φ k : ℝ) + 1) + 1 / ((φ k : ℝ) + 1) +
          dist (smoothToLpDirichlet g (s (φ k))) L := by
        linarith [h_yz, h_zs_le.trans_lt (hs_close (φ k))]
      _ ≤ 2 * (1 / ((k : ℝ) + 1)) +
          dist (smoothToLpDirichlet g (s (φ k))) L := by
        linarith
  refine ⟨L, ?_, φ, hφ, h_y_tendsto⟩
  exact IsClosed.mem_of_tendsto isClosed_closure h_y_tendsto
    (Filter.Eventually.of_forall fun k => hy_in_closure (φ k))

noncomputable def resolventDirichletL2
    (g : SmoothRiemannianMetric (I_half n) M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
  (H1ComplDirichletToLp g).comp (resolventDirichlet g)

@[simp] lemma resolventDirichletL2_apply
    (g : SmoothRiemannianMetric (I_half n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) g)) :
    resolventDirichletL2 g f =
      H1ComplDirichletToLp g (resolventDirichlet g f) := rfl

theorem resolventDirichletL2_isCompactOperator
    (g : SmoothRiemannianMetric (I_half n) M) :
    IsCompactOperator (resolventDirichletL2 g) := by
  change IsCompactOperator
    ((fun v => H1ComplDirichletToLp g v) ∘ fun f => resolventDirichlet g f)
  exact (H1ComplDirichletToLp_isCompactOperator g).comp_clm (resolventDirichlet g)

end Dirichlet
end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletCompactness.lean ======
