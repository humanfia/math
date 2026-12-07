-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/PouComponentBound/PouCutoffComponentBridge.lean, DifferentialGeometry/Analysis/Sobolev/Chart/ChartTransition/QuasiMeasurePreserving.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/Representation/TensorL2ChartComponentExt.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/Representation/TensorChartFrameSection.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentExistence.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/Defs.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentTerm.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentSupport.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransitionTransport
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.AbstractChartPullCutoff
import Submission.DG.Analysis.Elliptic.TensorRegularity.WeakSolution.WeakSolutionHeadline
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.ArbitraryOrderChartSobolev
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Support
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Iterated
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.L2Approximation
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.PartitionOfUnitySobolevRegularity
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Defs
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.WeightedLpBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/PouComponentBound/PouCutoffComponentBridge.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def chartPushedPouWeight (α : M) : EuclN → ℝ :=
  chartPushedRaw I α (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedPouWeight_abs_le_one (α : M) (y : EuclN) :
    |chartPushedPouWeight (I := I) (M := M) α y| ≤ 1 := by
  classical
  unfold chartPushedPouWeight
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    set x : M := (extChartAt I α).symm (toEuclidean.symm y) with hx_def
    have h_nn : 0 ≤ ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
      (chartAtlasPOU I M).nonneg α x
    have h_le : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≤ 1 :=
      (chartAtlasPOU I M).le_one α x
    rw [abs_of_nonneg h_nn]
    exact h_le
  · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy, abs_zero]
    exact zero_le_one

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedPouWeight_norm_le_one (α : M) (y : EuclN) :
    ‖chartPushedPouWeight (I := I) (M := M) α y‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact chartPushedPouWeight_abs_le_one (I := I) (M := M) α y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma chartPushedPouWeight_measurable (α : M) :
    Measurable (chartPushedPouWeight (I := I) (M := M) α) := by
  classical
  unfold chartPushedPouWeight
  exact chartPushedRaw_measurable (I := I) (M := M) α
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous).measurable

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedPouWeight_aestronglyMeasurable (α : M) :
    AEStronglyMeasurable (chartPushedPouWeight (I := I) (M := M) α)
      (chartLebesgueMeasure (I := I) (M := M) α) :=
  (chartPushedPouWeight_measurable (I := I) (M := M) α).aestronglyMeasurable

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedPouWeight_mul_memLp
    (α : M) {f : EuclN → ℝ}
    (hf : MemLp f 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    MemLp (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  have hmeas : AEStronglyMeasurable
      (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y)
      (chartLebesgueMeasure (I := I) (M := M) α) :=
    (chartPushedPouWeight_aestronglyMeasurable
      (I := I) (M := M) α).mul hf.aestronglyMeasurable
  have hpt : ∀ y : EuclN,
      ‖chartPushedPouWeight (I := I) (M := M) α y * f y‖ ≤ ‖f y‖ := by
    intro y
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (chartPushedPouWeight_norm_le_one (I := I) (M := M) α y)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
  calc eLpNorm (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y) 2
        (chartLebesgueMeasure (I := I) (M := M) α)
      ≤ eLpNorm f 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
        eLpNorm_mono hmeas hpt
    _ < ⊤ := hf

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_chartPushedPouWeight_mul_le
    (α : M) (f : EuclN → ℝ) :
    eLpNorm (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y) 2
        (chartLebesgueMeasure (I := I) (M := M) α) ≤
      eLpNorm f 2 (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  have hpt : ∀ y : EuclN,
      ‖chartPushedPouWeight (I := I) (M := M) α y * f y‖ ≤ ‖f y‖ := by
    intro y
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (chartPushedPouWeight_norm_le_one (I := I) (M := M) α y)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
  by_cases hf : AEStronglyMeasurable f
    (chartLebesgueMeasure (I := I) (M := M) α)
  · exact eLpNorm_mono
      ((chartPushedPouWeight_aestronglyMeasurable
        (I := I) (M := M) α).mul hf) hpt
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

private def boundedPouMulLp
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (chartPushedPouWeight_mul_memLp (I := I) (M := M) α (Lp.memLp f)).toLp
    (fun y => chartPushedPouWeight (I := I) (M := M) α y *
      (f : EuclN → ℝ) y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLp_coeFn
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    ((boundedPouMulLp (I := I) (M := M) α f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      fun y => chartPushedPouWeight (I := I) (M := M) α y *
        (f : EuclN → ℝ) y := by
  unfold boundedPouMulLp
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLp_add
    (α : M) (f₁ f₂ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLp (I := I) (M := M) α (f₁ + f₂) =
      boundedPouMulLp (I := I) (M := M) α f₁ +
        boundedPouMulLp (I := I) (M := M) α f₂ := by
  classical
  apply Lp.ext
  refine (boundedPouMulLp_coeFn (I := I) (M := M) α (f₁ + f₂)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  filter_upwards [Lp.coeFn_add f₁ f₂,
    boundedPouMulLp_coeFn (I := I) (M := M) α f₁,
    boundedPouMulLp_coeFn (I := I) (M := M) α f₂] with y hy_add hy₁ hy₂
  rw [Pi.add_apply, hy₁, hy₂, hy_add, Pi.add_apply, mul_add]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLp_smul
    (α : M) (c : ℝ) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLp (I := I) (M := M) α (c • f) =
      c • boundedPouMulLp (I := I) (M := M) α f := by
  classical
  apply Lp.ext
  refine (boundedPouMulLp_coeFn (I := I) (M := M) α (c • f)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
  filter_upwards [Lp.coeFn_smul c f,
    boundedPouMulLp_coeFn (I := I) (M := M) α f] with y hy_smul hy
  rw [Pi.smul_apply, hy, hy_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

private def boundedPouMulLpLin (α : M) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) →ₗ[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) where
  toFun f := boundedPouMulLp (I := I) (M := M) α f
  map_add' f₁ f₂ := boundedPouMulLp_add (I := I) (M := M) α f₁ f₂
  map_smul' c f := boundedPouMulLp_smul (I := I) (M := M) α c f

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] private lemma boundedPouMulLpLin_apply
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLpLin (I := I) (M := M) α f =
      boundedPouMulLp (I := I) (M := M) α f := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLpLin_norm_le
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    ‖boundedPouMulLpLin (I := I) (M := M) α f‖ ≤ 1 * ‖f‖ := by
  classical
  rw [one_mul, boundedPouMulLpLin_apply]
  unfold boundedPouMulLp
  rw [MeasureTheory.Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  exact eLpNorm_chartPushedPouWeight_mul_le (I := I) (M := M) α _

def boundedPouMulLpCLM (α : M) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) →L[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (boundedPouMulLpLin (I := I) (M := M) α).mkContinuous 1
    (boundedPouMulLpLin_norm_le (I := I) (M := M) α)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] private lemma boundedPouMulLpCLM_apply
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLpCLM (I := I) (M := M) α f =
      boundedPouMulLp (I := I) (M := M) α f := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLpCLM_coeFn
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    ((boundedPouMulLpCLM (I := I) (M := M) α f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      fun y => chartPushedPouWeight (I := I) (M := M) α y *
        (f : EuclN → ℝ) y := by
  rw [boundedPouMulLpCLM_apply]
  exact boundedPouMulLp_coeFn (I := I) (M := M) α f

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pou_smul_eq_pou_smul_cutoff_smul
    (α : M) (x : M) (v : ℝ) :
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        (((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          v) := by
  classical
  by_cases hρ : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hρ, zero_mul, zero_mul]
  · have hx_support : x ∈
        tsupport
          (fun y : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) :=
      subset_tsupport _ hρ
    have hχ : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
        M → ℝ) x = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) α hx_support
    rw [hχ, one_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentPou_eq_pou_mul_cutoffComponentScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (x : M) :
    tensorChartComponentPou (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2 x := by
  classical
  unfold tensorChartComponentPou cutoffComponentScalar
  exact pou_smul_eq_pou_smul_cutoff_smul (I := I) (M := M) α x
    (tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_eq_chartPushedPouWeight_mul
    (α : M) (F : M → ℝ) (y : EuclN) :
    chartPushedRaw I α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * F x)
        y =
      chartPushedPouWeight (I := I) (M := M) α y *
        chartPushedRaw I α F y := by
  classical
  unfold chartPushedPouWeight
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
      chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
      chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy,
      chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy, zero_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponent_eq_chartPushedPouWeight_mul_cutoffComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (y : EuclN) :
    tensorChartComponent (I := I) (M := M) g r s S α P₀.1 P₀.2 y =
      chartPushedPouWeight (I := I) (M := M) α y *
        cutoffComponentEuclid (I := I) (M := M) g r s S α P₀.1 P₀.2 y := by
  classical
  rw [tensorChartComponent_def, cutoffComponentEuclid_eq_chartPushedRaw]
  have h_scalar :
      tensorChartComponentPou (I := I) (M := M) g r s S α P₀.1 P₀.2 =
        fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2 x := by
    funext x
    exact tensorChartComponentPou_eq_pou_mul_cutoffComponentScalar
      (I := I) (M := M) g r s S α P₀ x
  rw [h_scalar]
  exact chartPushedRaw_pou_mul_eq_chartPushedPouWeight_mul (I := I) (M := M) α
    (cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2) y

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma tensorL2ChartComponent_smooth_eq_boundedPouMul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponent (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀ =
      boundedPouMulLpCLM (I := I) (M := M) α
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (S : TensorL2 r s g) α P₀) := by
  classical
  apply Lp.ext
  refine (tensorL2ChartComponent_smoothToTensorL2_coeFn
    (I := I) (M := M) g r s S α P₀).trans ?_
  refine Filter.EventuallyEq.symm (Filter.EventuallyEq.trans
    (boundedPouMulLpCLM_coeFn (I := I) (M := M) α
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀)) ?_)
  filter_upwards [tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn
    (I := I) (M := M) g r s S α P₀] with y hy
  rw [hy]
  exact (tensorChartComponent_eq_chartPushedPouWeight_mul_cutoffComponentEuclid
    (I := I) (M := M) g r s S α P₀ y).symm

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma continuous_boundedPouMul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    Continuous (fun u : TensorL2 r s g =>
      boundedPouMulLpCLM (I := I) (M := M) α
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)) := by
  classical
  have h_fun :
      (fun u : TensorL2 r s g =>
        boundedPouMulLpCLM (I := I) (M := M) α
          (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)) =
        (fun u : TensorL2 r s g =>
          boundedPouMulLpCLM (I := I) (M := M) α
            (tensorL2ChartComponentCutoffCLM (I := I) (M := M)
              g r s α P₀ u)) := by
    funext u
    rw [tensorL2ChartComponentCutoffCLM_apply]
  rw [h_fun]
  exact (boundedPouMulLpCLM (I := I) (M := M) α).continuous.comp
    (tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α P₀).continuous

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma tensorL2ChartComponent_eq_boundedPouMul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ =
      boundedPouMulLpCLM (I := I) (M := M) α
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀) := by
  classical
  set lhs : TensorL2 r s g → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
    fun v => tensorL2ChartComponent (I := I) (M := M) g r s v α P₀
    with hlhs_def
  set rhs : TensorL2 r s g → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
    fun v => boundedPouMulLpCLM (I := I) (M := M) α
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s v α P₀)
    with hrhs_def
  suffices h_eq : lhs = rhs by
    exact congrFun h_eq u
  have h_lhs_cont : Continuous lhs := by
    rw [hlhs_def]
    exact continuous_tensorL2ChartComponent (I := I) (M := M) g r s α P₀
  have h_rhs_cont : Continuous rhs := by
    rw [hrhs_def]
    exact continuous_boundedPouMul_cutoff (I := I) (M := M) g r s α P₀
  have h_denseRange :
      DenseRange ((↑) : SmoothCcTensor g r s → TensorL2 r s g) :=
    UniformSpace.Completion.denseRange_coe
  refine h_denseRange.equalizer h_lhs_cont h_rhs_cont ?_
  funext S
  rw [Function.comp_apply, Function.comp_apply, hlhs_def, hrhs_def]
  exact tensorL2ChartComponent_smooth_eq_boundedPouMul_cutoff
    (I := I) (M := M) g r s S α P₀

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem tensorL2ChartComponent_eq_chartPushedPou_mul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ((tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => chartPushedRaw I α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
  classical
  rw [tensorL2ChartComponent_eq_boundedPouMul_cutoff (I := I) (M := M)
    g r s u α P₀]
  exact boundedPouMulLpCLM_coeFn (I := I) (M := M) α
    (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2ChartComponent_ae_eq_pou_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ((tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => chartPushedRaw I α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
                (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y) := by
  classical
  refine (tensorL2ChartComponent_eq_chartPushedPou_mul_cutoff
    (I := I) (M := M) g r s u α P₀).trans ?_
  filter_upwards [tensorL2ChartComponentCutoff_ae_eq_pou_transport_sum
    (I := I) (M := M) g r s u α P₀] with y hy
  rw [hy]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/PouComponentBound/PouCutoffComponentBridge.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/ChartTransition/QuasiMeasurePreserving.lean ======
section



noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def chartTransitionEuclidRestr (γ α : M) : EuclN → EuclN := by
  classical
  exact (chartOverlapEuclid (I := I) (M := M) γ α).piecewise
    (chartTransitionEuclid (I := I) (M := M) γ α)
    (fun _ : EuclN => 0)

omit [IsManifold I ∞ M] in
lemma chartTransitionEuclidRestr_eqOn_overlap (γ α : M) :
    Set.EqOn (chartTransitionEuclidRestr (I := I) (M := M) γ α)
      (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) := by
  classical
  intro y hy
  change (chartOverlapEuclid (I := I) (M := M) γ α).piecewise
    (chartTransitionEuclid (I := I) (M := M) γ α) (fun _ : EuclN => 0) y = _
  rw [Set.piecewise_eq_of_mem _ _ _ hy]

omit [IsManifold I ∞ M] in
lemma chartTransitionEuclidRestr_ae_eq_restrict
    [I.Boundaryless] (γ α : M) :
    chartTransitionEuclidRestr (I := I) (M := M) γ α
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) γ α)]
      chartTransitionEuclid (I := I) (M := M) γ α := by
  have h_overlap_meas : MeasurableSet (chartOverlapEuclid (I := I) (M := M) γ α) :=
    (chartOverlapEuclid_isOpen (I := I) (M := M) γ α).measurableSet
  refine (ae_restrict_iff' h_overlap_meas).2 ?_
  exact Filter.Eventually.of_forall (fun y hy =>
    chartTransitionEuclidRestr_eqOn_overlap (I := I) (M := M) γ α hy)

lemma chartTransitionEuclidRestr_measurable
    [I.Boundaryless] (γ α : M) :
    Measurable (chartTransitionEuclidRestr (I := I) (M := M) γ α) := by
  classical
  have h_overlap_open : IsOpen (chartOverlapEuclid (I := I) (M := M) γ α) :=
    chartOverlapEuclid_isOpen (I := I) (M := M) γ α
  have h_cont_on : ContinuousOn (chartTransitionEuclid (I := I) (M := M) γ α)
      (chartOverlapEuclid (I := I) (M := M) γ α) :=
    (chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) γ α).continuousOn
  have h_const_on : ContinuousOn (fun _ : EuclN => (0 : EuclN))
      ((chartOverlapEuclid (I := I) (M := M) γ α)ᶜ) :=
    continuousOn_const
  exact ContinuousOn.measurable_piecewise h_cont_on h_const_on
    h_overlap_open.measurableSet

omit [IsManifold I ∞ M] in
lemma chartTransitionEuclid_preimage_inter_overlap
    (γ α : M) (s : Set EuclN) :
    chartTransitionEuclid (I := I) (M := M) γ α ⁻¹' s ∩
        chartOverlapEuclid (I := I) (M := M) γ α =
      chartTransitionEuclid (I := I) (M := M) α γ ''
        (s ∩ chartOverlapEuclid (I := I) (M := M) α γ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨hxs, hxΩ⟩
    refine ⟨chartTransitionEuclid (I := I) (M := M) γ α x, ⟨hxs, ?_⟩, ?_⟩
    · exact chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hxΩ
    · exact chartTransitionEuclid_left_inv (I := I) (M := M) γ α hxΩ
  · rintro ⟨y, ⟨hys, hyΩ⟩, hxy⟩
    refine ⟨?_, ?_⟩
    · have h_left : chartTransitionEuclid (I := I) (M := M) γ α
          (chartTransitionEuclid (I := I) (M := M) α γ y) = y :=
        chartTransitionEuclid_left_inv (I := I) (M := M) α γ hyΩ
      rw [← hxy, h_left]; exact hys
    · rw [← hxy]
      exact chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) α γ hyΩ

lemma chartTransitionEuclid_preimage_overlap_null
    (γ α : M)
    {s : Set EuclN} (hs : (volume : Measure EuclN) s = 0) :
    (volume : Measure EuclN)
        (chartTransitionEuclid (I := I) (M := M) γ α ⁻¹' s ∩
          chartOverlapEuclid (I := I) (M := M) γ α) = 0 := by
  rw [chartTransitionEuclid_preimage_inter_overlap (I := I) (M := M) γ α s]
  have h_diffOn : DifferentiableOn ℝ
      (chartTransitionEuclid (I := I) (M := M) α γ)
      (chartOverlapEuclid (I := I) (M := M) α γ) :=
    (chartTransitionEuclid_contDiffOn_overlap (I := I) (M := M) α γ).differentiableOn
      (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have h_diffOn_sub : DifferentiableOn ℝ
      (chartTransitionEuclid (I := I) (M := M) α γ)
      (s ∩ chartOverlapEuclid (I := I) (M := M) α γ) :=
    h_diffOn.mono Set.inter_subset_right
  have h_sub_null : (volume : Measure EuclN)
      (s ∩ chartOverlapEuclid (I := I) (M := M) α γ) = 0 :=
    measure_mono_null Set.inter_subset_left hs
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume) h_diffOn_sub h_sub_null

theorem chartTransitionEuclid_quasiMeasurePreserving_restrict
    [I.Boundaryless] (γ α : M) :
    MeasureTheory.Measure.QuasiMeasurePreserving
      (chartTransitionEuclidRestr (I := I) (M := M) γ α)
      ((volume : Measure EuclN).restrict
        (chartOverlapEuclid (I := I) (M := M) γ α))
      (volume : Measure EuclN) := by
  refine ⟨(chartTransitionEuclidRestr_measurable (I := I) (M := M) γ α).aemeasurable, ?_⟩
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk ?_
  intro s hs_meas hs_zero
  have h_overlap_meas : MeasurableSet (chartOverlapEuclid (I := I) (M := M) γ α) :=
    (chartOverlapEuclid_isOpen (I := I) (M := M) γ α).measurableSet
  have h_pre_meas : MeasurableSet
      (chartTransitionEuclidRestr (I := I) (M := M) γ α ⁻¹' s) :=
    chartTransitionEuclidRestr_measurable (I := I) (M := M) γ α hs_meas
  rw [MeasureTheory.Measure.map_apply
        (chartTransitionEuclidRestr_measurable (I := I) (M := M) γ α) hs_meas,
      MeasureTheory.Measure.restrict_apply h_pre_meas]
  have h_inter_eq :
      chartTransitionEuclidRestr (I := I) (M := M) γ α ⁻¹' s ∩
          chartOverlapEuclid (I := I) (M := M) γ α =
        chartTransitionEuclid (I := I) (M := M) γ α ⁻¹' s ∩
          chartOverlapEuclid (I := I) (M := M) γ α := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_left_iff]
    intro hy
    rw [chartTransitionEuclidRestr_eqOn_overlap (I := I) (M := M) γ α hy]
  rw [h_inter_eq]
  exact chartTransitionEuclid_preimage_overlap_null (I := I) (M := M) γ α hs_zero

theorem chartTransitionEuclidRestr_comp_ae_eq_restrict
    [I.Boundaryless] (γ α : M)
    {f h : EuclN → ℝ}
    (hfh : f =ᵐ[(volume : Measure EuclN).restrict
        (chartOverlapEuclid (I := I) (M := M) α γ)] h) :
    (fun y => f (chartTransitionEuclidRestr (I := I) (M := M) γ α y)) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) γ α)]
      fun y => h (chartTransitionEuclidRestr (I := I) (M := M) γ α y) := by
  have h_qmp_into :
      MeasureTheory.QuasiMeasurePreserving
        (chartTransitionEuclidRestr (I := I) (M := M) γ α)
        ((volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) γ α))
        ((volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) α γ)) := by
    refine ⟨(chartTransitionEuclidRestr_measurable (I := I) (M := M) γ α).aemeasurable, ?_⟩
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk ?_
    intro s hs_meas hs_zero
    have h_overlap_α_meas :
        MeasurableSet (chartOverlapEuclid (I := I) (M := M) α γ) :=
      (chartOverlapEuclid_isOpen (I := I) (M := M) α γ).measurableSet
    have h_pre_meas : MeasurableSet
        (chartTransitionEuclidRestr (I := I) (M := M) γ α ⁻¹' s) :=
      chartTransitionEuclidRestr_measurable (I := I) (M := M) γ α hs_meas
    rw [MeasureTheory.Measure.restrict_apply hs_meas] at hs_zero
    rw [MeasureTheory.Measure.map_apply
          (chartTransitionEuclidRestr_measurable (I := I) (M := M) γ α) hs_meas,
        MeasureTheory.Measure.restrict_apply h_pre_meas]
    have h_inter_eq :
        chartTransitionEuclidRestr (I := I) (M := M) γ α ⁻¹' s ∩
            chartOverlapEuclid (I := I) (M := M) γ α =
          chartTransitionEuclid (I := I) (M := M) γ α ⁻¹'
              (s ∩ chartOverlapEuclid (I := I) (M := M) α γ) ∩
            chartOverlapEuclid (I := I) (M := M) γ α := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hys, hyΩ⟩
        have hy_eq : chartTransitionEuclidRestr (I := I) (M := M) γ α y =
            chartTransitionEuclid (I := I) (M := M) γ α y :=
          chartTransitionEuclidRestr_eqOn_overlap (I := I) (M := M) γ α hyΩ
        refine ⟨⟨hy_eq ▸ hys, ?_⟩, hyΩ⟩
        exact chartTransitionEuclid_mapsTo_overlap (I := I) (M := M) γ α hyΩ
      · rintro ⟨⟨hys, _⟩, hyΩ⟩
        have hy_eq : chartTransitionEuclidRestr (I := I) (M := M) γ α y =
            chartTransitionEuclid (I := I) (M := M) γ α y :=
          chartTransitionEuclidRestr_eqOn_overlap (I := I) (M := M) γ α hyΩ
        exact ⟨hy_eq ▸ hys, hyΩ⟩
    rw [h_inter_eq]
    exact chartTransitionEuclid_preimage_overlap_null (I := I) (M := M) γ α hs_zero
  exact h_qmp_into.ae_eq_comp hfh

theorem chartTransitionEuclid_comp_ae_eq_restrict
    [I.Boundaryless] (γ α : M)
    {f h : EuclN → ℝ}
    (hfh : f =ᵐ[(volume : Measure EuclN).restrict
        (chartOverlapEuclid (I := I) (M := M) α γ)] h) :
    (fun y => f (chartTransitionEuclid (I := I) (M := M) γ α y)) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) γ α)]
      fun y => h (chartTransitionEuclid (I := I) (M := M) γ α y) := by
  have h_repr := chartTransitionEuclidRestr_ae_eq_restrict (I := I) (M := M) γ α
  have h_f_repr : (fun y => f (chartTransitionEuclid (I := I) (M := M) γ α y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) γ α)]
      fun y => f (chartTransitionEuclidRestr (I := I) (M := M) γ α y) := by
    filter_upwards [h_repr] with y hy
    rw [hy]
  have h_h_repr : (fun y => h (chartTransitionEuclidRestr (I := I) (M := M) γ α y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) γ α)]
      fun y => h (chartTransitionEuclid (I := I) (M := M) γ α y) := by
    filter_upwards [h_repr] with y hy
    rw [hy]
  exact (h_f_repr.trans
    (chartTransitionEuclidRestr_comp_ae_eq_restrict (I := I) (M := M) γ α hfh)).trans
    h_h_repr

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/ChartTransition/QuasiMeasurePreserving.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/Representation/TensorL2ChartComponentExt.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def smoothFnSmul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ φ)
    (S : SmoothCcTensor g r s) : SmoothCcTensor g r s where
  toSection :=
    { toFun := fun x : M => φ x • S.toSection x
      contMDiff_toFun := ContMDiff.smul_section hφ S.toSection.contMDiff }
  hasCompactSupport := by
    classical
    refine HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport ?_
    intro x hx
    rw [Function.mem_support] at hx
    refine subset_tsupport S.toFun ?_
    rw [Function.mem_support]
    intro hS_zero
    apply hx
    change TensorRSSpace.toModel (φ x • S.toSection x) = 0
    rw [TensorRSSpace.toModel_smul,
      show TensorRSSpace.toModel (S.toSection x) = S.toFun x from rfl, hS_zero,
      smul_zero]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
private lemma smoothFnSmul_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I (𝓘(ℝ, ℝ)) ∞ φ)
    (S : SmoothCcTensor g r s) (x : M) :
    (smoothFnSmul (I := I) (M := M) g r s φ hφ S).toSection x =
      φ x • S.toSection x := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartAtlasPOU_finset_sum_eq_one (x : M) :
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M) α x) = 1 := by
  classical
  have h_finsum : ∑ᶠ α : M, ((chartAtlasPOU I M) α x) = 1 :=
    (chartAtlasPOU I M).sum_eq_one (Set.mem_univ x)
  have h_support : Function.support (fun α : M => ((chartAtlasPOU I M) α x)) ⊆
      (chartAtlasPOUFinset (I := I) (M := M) : Set M) := by
    intro α hα
    rw [Function.mem_support] at hα
    rw [Finset.mem_coe, chartAtlasPOU_finset_mem]
    exact ⟨x, hα⟩
  rw [← h_finsum, finsum_eq_sum_of_support_subset _ h_support]

private def pouSq (x : M) : ℝ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    ((chartAtlasPOU I M) α x) * ((chartAtlasPOU I M) α x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma contMDiff_pouSq :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ (pouSq (I := I) (M := M)) := by
  classical
  refine contMDiff_finsetSum (fun α _ => ?_)
  exact ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff).mul
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouSq_pos (x : M) : 0 < pouSq (I := I) (M := M) x := by
  classical
  have h_sum := chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have h_nonneg : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      0 ≤ ((chartAtlasPOU I M) α x) := fun α _ => (chartAtlasPOU I M).nonneg α x
  have h_sum_lt :
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), (0 : ℝ) <
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), ((chartAtlasPOU I M) α x) := by
    rw [Finset.sum_const_zero, h_sum]
    exact zero_lt_one
  obtain ⟨α₀, hα₀_mem, hα₀_pos⟩ :=
    Finset.exists_lt_of_sum_lt h_sum_lt
  refine lt_of_lt_of_le (mul_pos hα₀_pos hα₀_pos) ?_
  refine Finset.single_le_sum (f := fun α : M =>
    ((chartAtlasPOU I M) α x) * ((chartAtlasPOU I M) α x))
    (fun α hα => mul_nonneg (h_nonneg α hα) (h_nonneg α hα)) hα₀_mem

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouSq_ne_zero (x : M) : pouSq (I := I) (M := M) x ≠ 0 :=
  (pouSq_pos (I := I) (M := M) x).ne'

private def pouSqRecip (x : M) : ℝ := (pouSq (I := I) (M := M) x)⁻¹

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma contMDiff_pouSqRecip :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ (pouSqRecip (I := I) (M := M)) :=
  (contMDiff_pouSq (I := I) (M := M)).inv₀ (pouSq_ne_zero (I := I) (M := M))

private def reconSeed
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    SmoothCcTensor g r s :=
  smoothFnSmul (I := I) (M := M) g r s
    (pouSqRecip (I := I) (M := M)) (contMDiff_pouSqRecip (I := I) (M := M)) T

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma sum_pouSmul_pouSmul_reconSeed_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        pouSmul (I := I) (M := M) g r s α
          (pouSmul (I := I) (M := M) g r s α
            (reconSeed (I := I) (M := M) g r s T)) = T := by
  classical
  refine SmoothCcTensor.ext (ContMDiffSection.ext (fun x => ?_))
  have h_eval :
      (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          pouSmul (I := I) (M := M) g r s α
            (pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection x =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          (pouSmul (I := I) (M := M) g r s α
            (pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection x := by
    have h_sum_section :
        (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            pouSmul (I := I) (M := M) g r s α
              (pouSmul (I := I) (M := M) g r s α
                (reconSeed (I := I) (M := M) g r s T))).toSection =
          ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            (pouSmul (I := I) (M := M) g r s α
              (pouSmul (I := I) (M := M) g r s α
                (reconSeed (I := I) (M := M) g r s T))).toSection :=
      map_sum (SmoothCcTensor.toSectionAddHom (I := I) (M := M) (g := g)
        (r := r) (s := s)) _ _
    rw [h_sum_section]
    have h_coe : ⇑(∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          (pouSmul (I := I) (M := M) g r s α
            (pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection) =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ⇑(pouSmul (I := I) (M := M) g r s α
            (pouSmul (I := I) (M := M) g r s α
              (reconSeed (I := I) (M := M) g r s T))).toSection :=
      map_sum (ContMDiffSection.coeAddHom I (TensorRSModel r s ℝ E) ∞
        (fun x : M => TensorRSSpace r s I x)) _ _
    have h_eval' := congrFun h_coe x
    rw [Finset.sum_apply] at h_eval'
    exact h_eval'
  rw [h_eval]
  have h_summand : ∀ α : M,
      (pouSmul (I := I) (M := M) g r s α
          (pouSmul (I := I) (M := M) g r s α
            (reconSeed (I := I) (M := M) g r s T))).toSection x =
        (((chartAtlasPOU I M) α x) * ((chartAtlasPOU I M) α x) *
            pouSqRecip (I := I) (M := M) x) • T.toSection x := by
    intro α
    rw [pouSmul_toSection_apply, pouSmul_toSection_apply]
    rw [show (reconSeed (I := I) (M := M) g r s T) =
        smoothFnSmul (I := I) (M := M) g r s
          (pouSqRecip (I := I) (M := M)) (contMDiff_pouSqRecip (I := I) (M := M))
          T from rfl,
      smoothFnSmul_toSection_apply, smul_smul, smul_smul]
  rw [Finset.sum_congr rfl (fun α _ => h_summand α), ← Finset.sum_smul]
  have h_weight :
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ((chartAtlasPOU I M) α x) * ((chartAtlasPOU I M) α x) *
            pouSqRecip (I := I) (M := M) x = 1 := by
    rw [← Finset.sum_mul]
    change pouSq (I := I) (M := M) x * (pouSq (I := I) (M := M) x)⁻¹ = 1
    exact mul_inv_cancel₀ (pouSq_ne_zero (I := I) (M := M) x)
  rw [h_weight, one_smul]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma inner_pouSmul_eq_zero_of_chartComponent_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Sg : SmoothCcTensor g r s)
    (hSg : tsupport Sg.toFun ⊆ (chartAt H α).source)
    (w : TensorL2 r s g)
    (hw : ∀ Q : CompIdx E r s,
      tensorL2ChartComponent (I := I) (M := M) g r s w α Q = 0) :
    (⟪(pouSmul (I := I) (M := M) g r s α Sg : TensorL2 r s g), w⟫_ℝ : ℝ) = 0 := by
  classical
  rw [tensorL2Inner_pouSmul_tensorL2ChartComponent_pull
    (I := I) (M := M) g r s α w Sg hSg]
  have h_each : ∀ Q : CompIdx E r s,
      ((tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)] 0 := by
    intro Q
    have h0 : ((tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α] 0 := by
      rw [hw Q]
      exact Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := chartLebesgueMeasure (I := I) (M := M) α)
    exact h0
  have h_integrand_ae :
      (fun y : EuclN => densityOnEuclid (I := I) g α y *
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
              ((tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
                y)) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)] 0 := by
    have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)),
        ∀ Q : CompIdx E r s,
          ((tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
      rw [MeasureTheory.ae_all_iff]
      intro Q
      filter_upwards [h_each Q] with y hy using hy
    filter_upwards [h_all] with y hy
    change densityOnEuclid (I := I) g α y *
        (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
            ((tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
              y) = 0
    have h_sum_zero :
        (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            tensorComponentEuclid (I := I) (M := M) g r s Sg α P y *
            ((tensorL2ChartComponent (I := I) (M := M) g r s w α Q :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
              y) = 0 := by
      refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ => ?_))
      rw [hy Q, mul_zero]
    rw [h_sum_zero, mul_zero]
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  rw [setIntegral_congr_ae hctE_meas
    ((ae_restrict_iff' hctE_meas).mp h_integrand_ae)]
  exact integral_zero EuclN ℝ

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorL2_eq_zero_of_chartComponent_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (w : TensorL2 r s g)
    (hw : ∀ (α : M) (Q : CompIdx E r s),
      tensorL2ChartComponent (I := I) (M := M) g r s w α Q = 0) :
    w = 0 := by
  classical
  refine inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
  have h_dense : DenseRange ((↑) :
      SmoothCcTensor g r s → UniformSpace.Completion (SmoothCcTensor g r s)) :=
    UniformSpace.Completion.denseRange_coe
  have h_on_smooth : ∀ T : SmoothCcTensor g r s,
      (⟪w, (T : TensorL2 r s g)⟫_ℝ : ℝ) = 0 := by
    intro T
    have h_recon :
        (T : TensorL2 r s g) =
          ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
            ((pouSmul (I := I) (M := M) g r s α
              (pouSmul (I := I) (M := M) g r s α
                (reconSeed (I := I) (M := M) g r s T))) : TensorL2 r s g) := by
      have h_map := map_sum
        (UniformSpace.Completion.toComplL :
          SmoothCcTensor g r s →L[ℝ] TensorL2 r s g)
        (fun α : M => pouSmul (I := I) (M := M) g r s α
          (pouSmul (I := I) (M := M) g r s α
            (reconSeed (I := I) (M := M) g r s T)))
        (chartAtlasPOUFinset (I := I) (M := M))
      rw [sum_pouSmul_pouSmul_reconSeed_eq (I := I) (M := M) g r s T] at h_map
      rw [show ((T : TensorL2 r s g)) =
          (UniformSpace.Completion.toComplL :
            SmoothCcTensor g r s →L[ℝ] TensorL2 r s g) T from rfl, h_map]
      rfl
    rw [h_recon, inner_sum]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    have hSg : tsupport
        (pouSmul (I := I) (M := M) g r s α
          (reconSeed (I := I) (M := M) g r s T)).toFun ⊆ (chartAt H α).source :=
      pouSmul_tsupport_subset_chartSource (I := I) (M := M) g r s α
        (reconSeed (I := I) (M := M) g r s T)
    rw [real_inner_comm]
    exact inner_pouSmul_eq_zero_of_chartComponent_eq_zero
      (I := I) (M := M) g r s α
      (pouSmul (I := I) (M := M) g r s α (reconSeed (I := I) (M := M) g r s T))
      hSg w (fun Q => hw α Q)
  have h_zero : (fun x : TensorL2 r s g => (⟪w, x⟫_ℝ : ℝ)) =
      (fun _ : TensorL2 r s g => (0 : ℝ)) := by
    refine h_dense.equalizer ?_ continuous_const ?_
    · exact (innerSL ℝ w).continuous
    · funext T
      exact h_on_smooth T
  exact congrFun h_zero w

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2_eq_of_chartComponent_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (u v : TensorL2 r s g)
    (h : ∀ (α : M) (P₀ : TensorCompIdx (E := E) r s),
      tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ =
      tensorL2ChartComponent (I := I) (M := M) g r s v α P₀) :
    u = v := by
  classical
  rw [← sub_eq_zero]
  refine tensorL2_eq_zero_of_chartComponent_eq_zero (I := I) (M := M)
    g r s (u - v) (fun α P₀ => ?_)
  rw [← tensorL2ChartComponentCLM_apply (I := I) (M := M) g r s α P₀,
    map_sub, tensorL2ChartComponentCLM_apply, tensorL2ChartComponentCLM_apply,
    h α P₀, sub_self]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/Representation/TensorL2ChartComponentExt.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/Representation/TensorChartFrameSection.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma component_contDiff_of_contDiffOn (α : M)
    {f : EuclN → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hf_support : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ f :=
  contDiff_of_contDiffOn_chartTarget_zero_off (I := I) (M := M) α
    (isClosed_tsupport f) hf_support hf
    (fun _ hy => image_eq_zero_of_notMem_tsupport hy)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma componentBump_contMDiffOn
    (α : M) {f : EuclN → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hf_support : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartTestPullback (I := I) α f)
      (chartAt H α).source :=
  chartTestPullback_contMDiffOn (I := I) (M := M) α
    (component_contDiff_of_contDiffOn (I := I) (M := M) α hf hf_support)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
private lemma componentBump_tsupport_subset
    (α : M) {f : EuclN → ℝ}
    (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (chartTestPullback (I := I) α f) ⊆ (chartAt H α).source :=
  chartTestPullback_tsupport_subset_source (I := I) (M := M) α hf_cs hf_support

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {ι : Type*} (t : Finset ι) (S : ι → SmoothCcTensor g r s) (b : M) :
    tensorTrivProj (I := I) (M := M) g r s (∑ i ∈ t, S i) α b =
      ∑ i ∈ t, tensorTrivProj (I := I) (M := M) g r s (S i) α b := by
  classical
  have hadd : ∀ S₁ S₂ : SmoothCcTensor g r s,
      tensorTrivProj (I := I) (M := M) g r s (S₁ + S₂) α b =
        tensorTrivProj (I := I) (M := M) g r s S₁ α b +
          tensorTrivProj (I := I) (M := M) g r s S₂ α b := by
    intro S₁ S₂
    unfold tensorTrivProj
    rw [show (S₁ + S₂).toSection b = S₁.toSection b + S₂.toSection b from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    exact ContinuousLinearMap.map_add _ _ _
  have hzero : tensorTrivProj (I := I) (M := M) g r s
      (0 : SmoothCcTensor g r s) α b = 0 := by
    unfold tensorTrivProj
    rw [show (0 : SmoothCcTensor g r s).toSection b = 0 from by
      rw [SmoothCcTensor.toSection_zero]; rfl]
    exact ContinuousLinearMap.map_zero _
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hzero]
  | insert i A hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {ι : Type*} (t : Finset ι) (S : ι → SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s (∑ i ∈ t, S i)
        α Idx Jdx b =
      ∑ i ∈ t, tensorChartComponentRaw (I := I) (M := M) g r s (S i)
        α Idx Jdx b := by
  classical
  unfold tensorChartComponentRaw
  rw [tensorTrivProj_sum (I := I) (M := M) g r s α t S b]
  exact map_sum (tensorChartComponentProjection (E := E) r s Idx Jdx) _ _

noncomputable def tensorBundleSectionOfChartComponents
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α) :
    SmoothCcTensor g r s := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  classical
  exact
    ∑ P : TensorCompIdx (E := E) r s,
      chartBasisTensorSection (I := I) (M := M) g r s α
        (chartTestPullback (I := I) α (u P))
        (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
        (componentBump_tsupport_subset (I := I) (M := M) α
          (hsupp P).1 (hsupp P).2)
        P

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tensorBundleSectionOfChartComponents_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α u hu hsupp =
      ∑ P : TensorCompIdx (E := E) r s,
        chartBasisTensorSection (I := I) (M := M) g r s α
          (chartTestPullback (I := I) α (u P))
          (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
          (componentBump_tsupport_subset (I := I) (M := M) α
            (hsupp P).1 (hsupp P).2)
          P := by
  classical
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorBundleSectionOfChartComponents_toSection_eq_zero_off_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α)
    {x : M} (hx : x ∉ (chartAt H α).source) :
    (tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α
        u hu hsupp).toSection x = 0 := by
  classical
  rw [tensorBundleSectionOfChartComponents_eq (I := I) (M := M) g r s α u hu hsupp]
  set S : TensorCompIdx (E := E) r s → SmoothCcTensor g r s :=
    fun P => chartBasisTensorSection (I := I) (M := M) g r s α
      (chartTestPullback (I := I) α (u P))
      (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
      (componentBump_tsupport_subset (I := I) (M := M) α
        (hsupp P).1 (hsupp P).2) P with hS_def
  have h_sum_section :
      (∑ P : TensorCompIdx (E := E) r s, S P).toSection =
        ∑ P : TensorCompIdx (E := E) r s, (S P).toSection :=
    map_sum (SmoothCcTensor.toSectionAddHom (I := I) (M := M) (g := g)
      (r := r) (s := s)) _ _
  have h_coe : ⇑(∑ P : TensorCompIdx (E := E) r s, (S P).toSection) =
      ∑ P : TensorCompIdx (E := E) r s, ⇑(S P).toSection :=
    map_sum (ContMDiffSection.coeAddHom I (TensorRSModel r s ℝ E) ∞
      (fun b : M => TensorRSSpace r s I b)) _ _
  have h_eval : (∑ P : TensorCompIdx (E := E) r s, S P).toSection x =
      ∑ P : TensorCompIdx (E := E) r s, (S P).toSection x := by
    rw [h_sum_section]
    have := congrFun h_coe x
    rw [Finset.sum_apply] at this
    exact this
  rw [h_eval]
  refine Finset.sum_eq_zero (fun P _ => ?_)
  rw [hS_def, chartBasisTensorSection_toSection_apply (I := I) (M := M) g r s α
    (componentBump_contMDiffOn (I := I) (M := M) α (hu P) (hsupp P).2)
    (componentBump_tsupport_subset (I := I) (M := M) α
      (hsupp P).1 (hsupp P).2) P x,
    chartTestPullback_apply_of_notMem (I := I) α _ hx, zero_smul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_tensorBundleSectionOfChartComponents
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hu : ∀ P, ContDiffOn ℝ ∞ (u P)
      (chartTargetEuclid (I := I) (M := M) α))
    (hsupp : ∀ P, HasCompactSupport (u P) ∧
      tsupport (u P) ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α
          u hu hsupp)
        α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      u P y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  classical
  rw [tensorBundleSectionOfChartComponents_eq (I := I) (M := M) g r s α
    u hu hsupp]
  rw [tensorChartComponentRaw_sum (I := I) (M := M) g r s α Finset.univ _
    P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))]
  have hterm : ∀ Q : TensorCompIdx (E := E) r s,
      tensorChartComponentRaw (I := I) (M := M) g r s
          (chartBasisTensorSection (I := I) (M := M) g r s α
            (chartTestPullback (I := I) α (u Q))
            (componentBump_contMDiffOn (I := I) (M := M) α (hu Q) (hsupp Q).2)
            (componentBump_tsupport_subset (I := I) (M := M) α
              (hsupp Q).1 (hsupp Q).2)
            Q)
          α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        chartPushedRaw I α (chartTestPullback (I := I) α (u Q)) y *
          (if (P.1, P.2) = Q then (1 : ℝ) else 0) :=
    fun Q => chartBasisTensorSection_chartComp (I := I) (M := M) g r s α
      (componentBump_contMDiffOn (I := I) (M := M) α (hu Q) (hsupp Q).2)
      (componentBump_tsupport_subset (I := I) (M := M) α
        (hsupp Q).1 (hsupp Q).2)
      Q P.1 P.2 hy
  rw [Finset.sum_congr rfl (fun Q _ => hterm Q)]
  rw [Finset.sum_eq_single P]
  · rw [show ((P.1, P.2) : TensorCompIdx (E := E) r s) = P from Prod.ext rfl rfl]
    rw [ite_eq_left rfl, mul_one]
    exact chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α (u P) hy
  · intro Q _ hne
    rw [show ((P.1, P.2) : TensorCompIdx (E := E) r s) = P from Prod.ext rfl rfl]
    rw [ite_eq_right (fun h => hne h.symm), mul_zero]
  · intro hP
    exact absurd (Finset.mem_univ P) hP

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/Representation/TensorChartFrameSection.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentExistence.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.EuclideanIteratedEmbedding

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [CompleteSpace E] in
theorem exists_smooth_eigenvectorChartComponent_representative
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∃ u_smooth : EuclN → ℝ,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) u_smooth
        (chartTargetEuclid (I := I) (M := M) α) ∧
      HasCompactSupport u_smooth ∧
      tsupport u_smooth ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      u_smooth =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
        eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P₀ := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set u : EuclN → ℝ :=
    eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀
    with hu_def
  set K : Set EuclN := chartPouKernel (I := I) (M := M) α with hK_def
  have hΩ_open : IsOpen Ω :=
    DifferentialGeometry.Analysis.Laplacian.MetricExtension.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hK_compact : IsCompact K := chartPouKernel_isCompact (I := I) (M := M) α
  have hK_subset_Ω : K ⊆ Ω :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α
  have hu_memWkp : ∀ k : ℕ,
      MemWkp (d := Module.finrank ℝ E) k 2 u Ω := fun k =>
    eigenvector_chartComponent_memWkp_arbitrary g r s i k α P₀
  obtain ⟨u₀, hu₀_cdiff, hu_ae_u₀⟩ :=
    exists_contDiffOn_ae_eq_of_forall_memWkp_two (d := Module.finrank ℝ E) hΩ_open hu_memWkp
  obtain ⟨δ, η, hδ_pos, _hδ_subset, hη_cdiff, hη_compact, _hη_range,
      hη_one_cthick, hη_tsupp⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := Module.finrank ℝ E)
      hK_compact hΩ_open hK_subset_Ω
  have hη_one_K : ∀ y ∈ K, η y = 1 := fun y hy =>
    hη_one_cthick y (Metric.self_subset_cthickening _ hy)
  set u_smooth : EuclN → ℝ := fun y => η y * u₀ y with hu_smooth_def
  have hu_smooth_cdiff : ContDiffOn ℝ (∞ : WithTop ℕ∞) u_smooth Ω :=
    (hη_cdiff.contDiffOn).mul hu₀_cdiff
  have hu_smooth_compact : HasCompactSupport u_smooth :=
    HasCompactSupport.mul_right hη_compact
  have hu_smooth_tsupp : tsupport u_smooth ⊆ Ω :=
    (tsupport_mul_subset_left).trans hη_tsupp
  refine ⟨u_smooth, hu_smooth_cdiff, hu_smooth_compact, hu_smooth_tsupp, ?_⟩
  have hu_ae_zero :
      u =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)]
        (fun _ : EuclN => (0 : ℝ)) :=
    eigenvectorChartComponentFun_ae_zero_off_chartPouKernel
      g r s i α P₀
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hΩK_open : IsOpen (Ω \ K) := hΩ_open.sdiff hK_closed
  have hΩK_subset : Ω \ K ⊆ Ω := Set.sdiff_subset
  have hu₀_ae_u_ΩK : u₀ =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)] u :=
    Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset hΩK_subset hu_ae_u₀)
  have hu_smooth_ae_zero_ΩK :
      u_smooth =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)]
        (fun _ : EuclN => (0 : ℝ)) := by
    have hu₀_ae_zero_ΩK :
        u₀ =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)]
          (fun _ : EuclN => (0 : ℝ)) := hu₀_ae_u_ΩK.trans hu_ae_zero
    filter_upwards [hu₀_ae_zero_ΩK] with y hy
    simp [hu_smooth_def, hy]
  have hu_ae_u_smooth_ΩK :
      u =ᵐ[(volume : Measure EuclN).restrict (Ω \ K)] u_smooth :=
    hu_ae_zero.trans hu_smooth_ae_zero_ΩK.symm
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hu₀_ae_u_K : u₀ =ᵐ[(volume : Measure EuclN).restrict K] u :=
    Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset hK_subset_Ω hu_ae_u₀)
  have hu_smooth_ae_u₀_K :
      u_smooth =ᵐ[(volume : Measure EuclN).restrict K] u₀ := by
    refine (ae_restrict_iff' hK_meas).mpr ?_
    exact Filter.Eventually.of_forall fun y hy => by
      simp [hu_smooth_def, hη_one_K y hy]
  have hu_ae_u_smooth_K :
      u =ᵐ[(volume : Measure EuclN).restrict K] u_smooth :=
    (hu₀_ae_u_K.symm).trans hu_smooth_ae_u₀_K.symm
  have hΩ_eq : Ω = K ∪ (Ω \ K) := by
    rw [Set.union_sdiff_cancel hK_subset_Ω]
  have hu_ae_u_smooth :
      u =ᵐ[(volume : Measure EuclN).restrict Ω] u_smooth := by
    rw [hΩ_eq]
    exact (MeasureTheory.ae_restrict_union_iff K (Ω \ K)
      (fun x => u x = u_smooth x)).mpr ⟨hu_ae_u_smooth_K, hu_ae_u_smooth_ΩK⟩
  exact hu_ae_u_smooth.symm

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentExistence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/Defs.lean ======
section



noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma toEuclidean_extChartAt_mem_chartTargetEuclid
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    (toEuclidean (E := E)) (extChartAt I α x) ∈
      chartTargetEuclid (I := I) (M := M) α := by
  refine ⟨extChartAt I α x, ?_, rfl⟩
  exact (extChartAt I α).map_source
    (by rw [extChartAt_source (I := I)]; exact hx)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma symm_toEuclidean_symm_toEuclidean_extChartAt
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    (extChartAt I α).symm
        ((toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) (extChartAt I α x))) = x := by
  rw [(toEuclidean (E := E)).symm_apply_apply]
  exact (extChartAt I α).left_inv
    (by rw [extChartAt_source (I := I)]; exact hx)

section MainResults

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)

def chosenComp (α : M) (P : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  Classical.choose
    (exists_smooth_eigenvectorChartComponent_representative
      (I := I) (M := M) g r s i α P)

omit [CompleteSpace E] in
private lemma chosenComp_contDiffOn
    (α : M) (P : TensorCompIdx (E := E) r s) :
    ContDiffOn ℝ ∞ (chosenComp (I := I) (M := M) g r s i α P)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
    (exists_smooth_eigenvectorChartComponent_representative
      (I := I) (M := M) g r s i α P)).1

omit [CompleteSpace E] in
private lemma chosenComp_hasCompactSupport
    (α : M) (P : TensorCompIdx (E := E) r s) :
    HasCompactSupport (chosenComp (I := I) (M := M) g r s i α P) :=
  (Classical.choose_spec
    (exists_smooth_eigenvectorChartComponent_representative
      (I := I) (M := M) g r s i α P)).2.1

omit [CompleteSpace E] in
private lemma chosenComp_tsupport (α : M) (P : TensorCompIdx (E := E) r s) :
    tsupport (chosenComp (I := I) (M := M) g r s i α P) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  (Classical.choose_spec
    (exists_smooth_eigenvectorChartComponent_representative
      (I := I) (M := M) g r s i α P)).2.2.1

omit [CompleteSpace E] in
lemma chosenComp_ae_eq (α : M) (P : TensorCompIdx (E := E) r s) :
    chosenComp (I := I) (M := M) g r s i α P
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      eigenvectorChartComponentFun (I := I) (M := M) g r s i α P :=
  (Classical.choose_spec
    (exists_smooth_eigenvectorChartComponent_representative
      (I := I) (M := M) g r s i α P)).2.2.2

omit [CompleteSpace E] in
private lemma chosenComp_hu (α : M) :
    ∀ P : TensorCompIdx (E := E) r s,
      ContDiffOn ℝ ∞ (chosenComp (I := I) (M := M) g r s i α P)
        (chartTargetEuclid (I := I) (M := M) α) :=
  fun P => chosenComp_contDiffOn (I := I) (M := M) g r s i α P

omit [CompleteSpace E] in
private lemma chosenComp_hsupp (α : M) :
    ∀ P : TensorCompIdx (E := E) r s,
      HasCompactSupport (chosenComp (I := I) (M := M) g r s i α P) ∧
        tsupport (chosenComp (I := I) (M := M) g r s i α P) ⊆
          chartTargetEuclid (I := I) (M := M) α :=
  fun P => ⟨chosenComp_hasCompactSupport (I := I) (M := M) g r s i α P,
    chosenComp_tsupport (I := I) (M := M) g r s i α P⟩

def eigenvectorSmoothChart (α : M) : SmoothCcTensor g r s :=
  tensorBundleSectionOfChartComponents (I := I) (M := M) g r s α
    (chosenComp (I := I) (M := M) g r s i α)
    (chosenComp_hu (I := I) (M := M) g r s i α)
    (chosenComp_hsupp (I := I) (M := M) g r s i α)

omit [CompleteSpace E] in
lemma tensorChartComponentRaw_eigenvectorSmoothChart_self
    (α : M) (P : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
        α P.1 P.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      chosenComp (I := I) (M := M) g r s i α P y :=
  tensorChartComponentRaw_tensorBundleSectionOfChartComponents
    (I := I) (M := M) g r s α
    (chosenComp (I := I) (M := M) g r s i α)
    (chosenComp_hu (I := I) (M := M) g r s i α)
    (chosenComp_hsupp (I := I) (M := M) g r s i α) P hy

noncomputable def eigenvectorSmooth : SmoothCcTensor g r s :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    eigenvectorSmoothChart (I := I) (M := M) g r s i α

omit [CompleteSpace E] in
lemma eigenvectorSmooth_eq :
    eigenvectorSmooth (I := I) (M := M) g r s i =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        eigenvectorSmoothChart (I := I) (M := M) g r s i α := rfl

omit [CompleteSpace E] in
private lemma eigenvectorSmoothChart_toSection_eq_zero_off_source
    (α : M) {x : M} (hx : x ∉ (chartAt H α).source) :
    (eigenvectorSmoothChart (I := I) (M := M) g r s i α).toSection x =
      0 :=
  tensorBundleSectionOfChartComponents_toSection_eq_zero_off_source
    (I := I) (M := M) g r s α
    (chosenComp (I := I) (M := M) g r s i α)
    (chosenComp_hu (I := I) (M := M) g r s i α)
    (chosenComp_hsupp (I := I) (M := M) g r s i α) hx

omit [CompleteSpace E] in
lemma tensorChartComponentRaw_eigenvectorSmoothChart_eq_zero_off_source
    (α β : M) (P : TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∉ (chartAt H α).source) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
        β P.1 P.2 x = 0 := by
  rw [tensorChartComponentRaw_def]
  have hsec :
      (eigenvectorSmoothChart (I := I) (M := M) g r s i α).toSection x = 0 :=
    eigenvectorSmoothChart_toSection_eq_zero_off_source
      (I := I) (M := M) g r s i α hx
  rw [show tensorTrivProj (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α) β x =
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) β).continuousLinearMapAt ℝ x
        ((eigenvectorSmoothChart (I := I) (M := M) g r s i α).toSection x)
      from rfl, hsec, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]

end MainResults

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentTerm.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)

open Classical in
omit [CompleteSpace E] in
private lemma raw_eigenvectorSmoothChart_eq_ite
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α β : M) (P₀ : TensorCompIdx (E := E) r s)
    {x : M} (hxβ : x ∈ (chartAt H β).source) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
        β P₀.1 P₀.2 x =
      (if x ∈ (chartAt H α).source then
        ∑ Q : TensorCompIdx (E := E) r s,
          transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
            tensorChartComponentRaw (I := I) (M := M) g r s
              (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
              α Q.1 Q.2 x
        else 0) := by
  classical
  by_cases hxα : x ∈ (chartAt H α).source
  · rw [ite_eq_left hxα]
    exact tensorChartComponentRaw_eq_transitionCoeff_sum
      (E := E) (I := I) (M := M) g r s
      (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
      α β P₀ ⟨hxα, hxβ⟩
  · rw [ite_eq_right hxα]
    exact tensorChartComponentRaw_eigenvectorSmoothChart_eq_zero_off_source
      (I := I) (M := M) g r s i α β P₀ hxα

open Classical in
omit [CompleteSpace E] in
theorem eigenvectorSmoothChart_tensorL2ChartComponent_coeFn_aeEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) (α β : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    ((tensorL2ChartComponent (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α :
          TensorL2 r s g) β P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y => chartPushedRaw I β
          (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        chartPushedRaw I β
          (fun x => if x ∈ (chartAt H α).source then
            ∑ Q : TensorCompIdx (E := E) r s,
              transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
                tensorChartComponentRaw (I := I) (M := M) g r s
                  (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
                  α Q.1 Q.2 x
            else 0) y) := by
  classical
  have h_coeFn :=
    tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M) g r s
      (eigenvectorSmoothChart (I := I) (M := M) g r s i α) β P₀
  have h_mem : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) β),
      y ∈ chartTargetEuclid (I := I) (M := M) β := by
    rw [chartLebesgueMeasure]
    exact ae_restrict_mem (chartTargetEuclid_measurableSet (I := I) (M := M) β)
  filter_upwards [h_coeFn, h_mem] with y hy_coe hy
  rw [hy_coe]
  rw [tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (I := I) (M := M) g r s
    (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
    β P₀.1 P₀.2 hy]
  congr 1
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β
      (tensorChartComponentRaw (I := I) (M := M) g r s
        (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
        β P₀.1 P₀.2) hy,
    chartPushedRaw_apply_of_mem (I := I) (M := M) β
      (fun x => if x ∈ (chartAt H α).source then
        ∑ Q : TensorCompIdx (E := E) r s,
          transitionCoeff (E := E) (I := I) (M := M) r s α β P₀ Q x *
            tensorChartComponentRaw (I := I) (M := M) g r s
              (eigenvectorSmoothChart (I := I) (M := M) g r s i α)
              α Q.1 Q.2 x
        else 0) hy]
  exact raw_eigenvectorSmoothChart_eq_ite (I := I) (M := M) g r s
    i α β P₀ (symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentTerm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentSupport.lean ======
section


open DifferentialGeometry.Analysis.Spectral
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_ae_eq_chartPushedPouWeight_mul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (Q : TensorCompIdx (E := E) r s) :
    eigenvectorChartComponentFun (I := I) (M := M) g r s i α Q
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => chartPushedPouWeight (I := I) (M := M) α y *
        ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α Q :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
  exact tensorL2ChartComponent_eq_chartPushedPou_mul_cutoff
    (I := I) (M := M) g r s
    (tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i) α Q

omit [CompleteSpace E] in
theorem eigenvectorChartComponentFun_ae_zero_where_chartPushedPouWeight_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (Q : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      chartPushedPouWeight (I := I) (M := M) α y = 0 →
        eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α Q y = 0 := by
  filter_upwards
    [eigenvectorChartComponentFun_ae_eq_chartPushedPouWeight_mul_cutoff
      (I := I) (M := M) g r s i α Q] with y hy hy_zero
  rw [hy, hy_zero, zero_mul]

omit [CompleteSpace E] in
theorem eigenvectorChartComponentFun_ae_eq_zero_on_chartPushedPouWeight_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (Q : TensorCompIdx (E := E) r s) :
    eigenvectorChartComponentFun (I := I) (M := M) g r s i α Q
      =ᵐ[(chartLebesgueMeasure (I := I) (M := M) α).restrict
        {y : EuclN | chartPushedPouWeight (I := I) (M := M) α y = 0}]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_meas : MeasurableSet
      {y : EuclN | chartPushedPouWeight (I := I) (M := M) α y = 0} :=
    measurableSet_eq_fun (chartPushedPouWeight_measurable (I := I) (M := M) α)
      measurable_const
  rw [Filter.EventuallyEq, ae_restrict_iff' h_meas]
  filter_upwards
    [eigenvectorChartComponentFun_ae_zero_where_chartPushedPouWeight_zero
      (I := I) (M := M) g r s i α Q] with y hy hy_zero
  exact hy hy_zero

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentSupport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentTransport.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma ae_eq_of_ae_eq_restrict_of_eqOn_compl
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} {s : Set X} (hs : MeasurableSet s)
    (h_restrict : f =ᵐ[μ.restrict s] h)
    (h_compl : ∀ x, x ∉ s → f x = h x) :
    f =ᵐ[μ] h := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  have h_diff_subset : {x | ¬ f x = h x} ⊆ s := by
    intro x hx
    by_contra hxs
    exact hx (h_compl x hxs)
  have h_inter : {x | ¬ f x = h x} = {x | ¬ f x = h x} ∩ s :=
    (Set.inter_eq_left.mpr h_diff_subset).symm
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at h_restrict
  rw [MeasureTheory.Measure.restrict_apply₀'] at h_restrict
  · rwa [h_inter]
  · exact hs.nullMeasurableSet

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : TensorEigenIdx (I := I) (M := M) g r s)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
    (β γ : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    y ∈ chartOverlapEuclid (I := I) (M := M) β γ ↔
      (extChartAt I β).symm ((toEuclidean (E := E)).symm y) ∈
        (chartAt H γ).source := by
  classical
  set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y) with hz_def
  have hz_sourceβ : z ∈ (chartAt H β).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy
  have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I β).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hy_eq : (toEuclidean (E := E)) (extChartAt I β z) = y := by
    rw [hz_def, (extChartAt I β).right_inv hsymm_target]
    exact (toEuclidean (E := E)).apply_symm_apply y
  constructor
  · rintro ⟨w, ⟨x, hx_in, hxw⟩, hwy⟩
    have hx_eq_z : x = z := by
      have hx_sourceβ : x ∈ (extChartAt I β).source := by
        rw [extChartAt_source (I := I)]; exact hx_in.1
      rw [hz_def, ← hwy, ← hxw, (toEuclidean (E := E)).symm_apply_apply,
        (extChartAt I β).left_inv hx_sourceβ]
    rw [hx_eq_z] at hx_in
    exact hx_in.2
  · intro hz_sourceγ
    exact ⟨extChartAt I β z, ⟨z, ⟨hz_sourceβ, hz_sourceγ⟩, rfl⟩, hy_eq⟩

private def chartKernelCutoffPushed (γ : M) : EuclN → ℝ :=
  chartPushedRaw (I := I) (M := M) γ
    (fun x => ((chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoffPushed_eq_one_on_chartPouKernel
    (γ : M) {y : EuclN}
    (hy : y ∈ chartPouKernel (I := I) (M := M) γ) :
    chartKernelCutoffPushed (I := I) (M := M) γ y = 1 := by
  classical
  rw [chartPouKernel] at hy
  obtain ⟨v, ⟨w, hw_support, hwv⟩, hvy⟩ := hy
  have hw_sourceγ : w ∈ (chartAt H γ).source :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) γ hw_support
  have hw_extsrc : w ∈ (extChartAt I γ).source := by
    rw [extChartAt_source (I := I)]; exact hw_sourceγ
  have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) γ :=
    chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) γ
      ⟨v, ⟨w, hw_support, hwv⟩, hvy⟩
  have hsymm : (extChartAt I γ).symm ((toEuclidean (E := E)).symm y) = w := by
    rw [← hvy, ← hwv, (toEuclidean (E := E)).symm_apply_apply,
      (extChartAt I γ).left_inv hw_extsrc]
  unfold chartKernelCutoffPushed
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) γ _ hy_target, hsymm]
  exact chartKernelCutoff_eqOn_one (I := I) (M := M) γ hw_support

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartKernelCutoffPushed_toEuclidean_extChartAt
    (γ : M) {z : M} (hz : z ∈ (chartAt H γ).source) :
    chartKernelCutoffPushed (I := I) (M := M) γ
        ((toEuclidean (E := E)) (extChartAt I γ z)) =
      ((chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
  unfold chartKernelCutoffPushed
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) γ _
      (toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) γ hz),
    symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) γ hz]

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_ae_eq_chartKernelCutoffPushed_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (γ : M) (Q : TensorCompIdx (E := E) r s) :
    eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
      =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) γ)]
      (fun y => chartKernelCutoffPushed (I := I) (M := M) γ y *
        eigenvectorChartComponentFun (I := I) (M := M)
          g r s i γ Q y) := by
  classical
  have hK_meas : MeasurableSet (chartPouKernel (I := I) (M := M) γ) :=
    chartPouKernel_measurableSet (I := I) (M := M) γ
  have h_on_K : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) γ)),
      y ∈ chartPouKernel (I := I) (M := M) γ →
        eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q y =
          chartKernelCutoffPushed (I := I) (M := M) γ y *
            eigenvectorChartComponentFun (I := I) (M := M)
              g r s i γ Q y := by
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    rw [chartKernelCutoffPushed_eq_one_on_chartPouKernel (I := I) (M := M) γ hy,
      one_mul]
  have h_off_raw :=
    eigenvectorChartComponentFun_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s i γ Q
  have h_off_restrict :
      eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
        =ᵐ[((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ)).restrict
            (chartPouKernel (I := I) (M := M) γ)ᶜ]
        (fun _ : EuclN => (0 : ℝ)) := by
    have h_restrict_eq :
        ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) γ)).restrict
          (chartPouKernel (I := I) (M := M) γ)ᶜ =
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) γ \
            chartPouKernel (I := I) (M := M) γ) := by
      rw [Measure.restrict_restrict hK_meas.compl, Set.inter_comm,
        ← Set.sdiff_eq]
    rw [h_restrict_eq]
    exact h_off_raw
  have h_off_K : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) γ)),
      y ∉ chartPouKernel (I := I) (M := M) γ →
        eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q y =
          chartKernelCutoffPushed (I := I) (M := M) γ y *
            eigenvectorChartComponentFun (I := I) (M := M)
              g r s i γ Q y := by
    have h_imp := (ae_restrict_iff' hK_meas.compl).mp h_off_restrict
    filter_upwards [h_imp] with y hy hy_off
    have hy_zero : eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q y = 0 := hy hy_off
    rw [hy_zero, mul_zero]
  filter_upwards [h_on_K, h_off_K] with y hy_on hy_off
  by_cases hy_mem : y ∈ chartPouKernel (I := I) (M := M) γ
  · exact hy_on hy_mem
  · exact hy_off hy_mem

omit [CompleteSpace E] in
private lemma chosenComp_comp_chartTransition_ae_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β γ : M) (Q : TensorCompIdx (E := E) r s) :
    (fun y => chosenComp (I := I) (M := M) g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)]
      (fun y => eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y)) := by
  have h_target := chosenComp_ae_eq (I := I) (M := M) g r s i γ Q
  have h_overlap :
      chosenComp (I := I) (M := M) g r s i γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartOverlapEuclid (I := I) (M := M) γ β)]
        eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q :=
    ae_mono (Measure.restrict_mono_set _
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ β)) h_target
  exact chartTransitionEuclid_comp_ae_eq_restrict (I := I) (M := M) β γ h_overlap

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_comp_chartTransition_ae_eq_cutoff_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β γ : M) (Q : TensorCompIdx (E := E) r s) :
    (fun y => eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y))
      =ᵐ[(volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)]
      (fun y => chartKernelCutoffPushed (I := I) (M := M) γ
          (chartTransitionEuclid (I := I) (M := M) β γ y) *
        eigenvectorChartComponentFun (I := I) (M := M)
          g r s i γ Q
          (chartTransitionEuclid (I := I) (M := M) β γ y)) := by
  have h_target :=
    eigenvectorChartComponentFun_ae_eq_chartKernelCutoffPushed_mul
      (I := I) (M := M) g r s i γ Q
  have h_overlap :
      eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
        =ᵐ[(volume : Measure EuclN).restrict
            (chartOverlapEuclid (I := I) (M := M) γ β)]
        (fun y => chartKernelCutoffPushed (I := I) (M := M) γ y *
          eigenvectorChartComponentFun (I := I) (M := M)
            g r s i γ Q y) :=
    ae_mono (Measure.restrict_mono_set _
      (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) γ β)) h_target
  exact chartTransitionEuclid_comp_ae_eq_restrict (I := I) (M := M) β γ h_overlap

open Classical in
open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorSmoothChart_transport_term_aeEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (β γ : M) (P₀ Q : TensorCompIdx (E := E) r s) :
    (fun y => chartPushedRaw I β
        (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      chartPushedRaw I β
        (fun x => if x ∈ (chartAt H γ).source then
          transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q x *
            tensorChartComponentRaw (I := I) (M := M) g r s
              (eigenvectorSmoothChart (I := I) (M := M) g r s i γ)
              γ Q.1 Q.2 x
          else 0) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
    (fun y => chartPushedRaw I β
        (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
      ((chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
          (tensorL2ChartComponent (I := I) (M := M) g r s
            (tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) γ Q) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y) := by
  classical
  set W : EuclN → ℝ := fun y => chartPushedRaw I β
    (fun x => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y with hW_def
  set A : EuclN → ℝ := fun y => chartPushedRaw I β
    (fun x => if x ∈ (chartAt H γ).source then
      transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q x *
        tensorChartComponentRaw (I := I) (M := M) g r s
          (eigenvectorSmoothChart (I := I) (M := M) g r s i γ)
          γ Q.1 Q.2 x
      else 0) y with hA_def
  set B : EuclN → ℝ := fun y =>
    ((chartTransitionTransportCLM (I := I) (M := M) r s γ β P₀ Q
        (tensorL2ChartComponent (I := I) (M := M) g r s
          (tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) γ Q) :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y with hB_def
  set RHS : EuclN → ℝ := fun y =>
    chartPushedRaw (I := I) (M := M) β
        (transportCoeffManifold (I := I) (M := M) r s γ β P₀ Q) y *
      eigenvectorChartComponentFun (I := I) (M := M) g r s i γ Q
        (chartTransitionEuclid (I := I) (M := M) β γ y) with hRHS_def
  have hB_eq : B =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] RHS := by
    have h := chartTransitionTransportCLM_coeFn_aeEq (I := I) (M := M) r s γ β
      P₀ Q (tensorL2ChartComponent (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) γ Q)
    exact h.trans (Filter.EventuallyEq.of_eq rfl)
  have h_goal : (fun y => W y * A y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] (fun y => W y * RHS y) := by
    have hΩ_open : IsOpen (chartOverlapEuclid (I := I) (M := M) β γ) :=
      chartOverlapEuclid_isOpen (I := I) (M := M) β γ
    have hΩ_meas : MeasurableSet (chartOverlapEuclid (I := I) (M := M) β γ) :=
      hΩ_open.measurableSet
    have h_restrict_eq :
        (chartLebesgueMeasure (I := I) (M := M) β).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ) =
        (volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ) := by
      rw [chartLebesgueMeasure, Measure.restrict_restrict hΩ_meas,
        Set.inter_eq_left.mpr
          (chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β γ)]
    have h_on_overlap : (fun y => W y * A y)
        =ᵐ[(chartLebesgueMeasure (I := I) (M := M) β).restrict
            (chartOverlapEuclid (I := I) (M := M) β γ)]
        (fun y => W y * RHS y) := by
      rw [h_restrict_eq]
      have h_mem : ∀ᵐ y ∂((volume : Measure EuclN).restrict
          (chartOverlapEuclid (I := I) (M := M) β γ)),
          y ∈ chartOverlapEuclid (I := I) (M := M) β γ :=
        ae_restrict_mem hΩ_meas
      have h_cc := chosenComp_comp_chartTransition_ae_eq
        (I := I) (M := M) g r s i β γ Q
      have h_kc :=
        eigenvectorChartComponentFun_comp_chartTransition_ae_eq_cutoff_mul
          (I := I) (M := M) g r s i β γ Q
      filter_upwards [h_mem, h_cc, h_kc] with y hy_mem hy_cc hy_kc
      have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β :=
        chartOverlapEuclid_subset_chartTarget (I := I) (M := M) β γ hy_mem
      set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
        with hz_def
      have hz_sourceβ : z ∈ (chartAt H β).source :=
        symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) β hy_target
      have hz_sourceγ : z ∈ (chartAt H γ).source :=
        (mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
          (I := I) (M := M) β γ hy_target).mp hy_mem
      set zγ : EuclN := (toEuclidean (E := E)) (extChartAt I γ z) with hzγ_def
      have hsymm_target : (toEuclidean (E := E)).symm y ∈
          (extChartAt I β).target := by
        rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
        exact hy_target
      have hy_eq : (toEuclidean (E := E)) (extChartAt I β z) = y := by
        rw [hz_def, (extChartAt I β).right_inv hsymm_target]
        exact (toEuclidean (E := E)).apply_symm_apply y
      have hT_eq : chartTransitionEuclid (I := I) (M := M) β γ y = zγ := by
        rw [← hy_eq, hzγ_def]
        exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) β γ hz_sourceβ
      have hA_y : A y =
          transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z *
            chosenComp (I := I) (M := M) g r s i γ Q zγ := by
        rw [hA_def]
        simp only
        rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, ite_eq_left hz_sourceγ]
        congr 1
        have h_raw := tensorChartComponentRaw_eigenvectorSmoothChart_self
          (I := I) (M := M) g r s i γ Q
          (toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) γ
            hz_sourceγ)
        rw [symm_toEuclidean_symm_toEuclidean_extChartAt
          (I := I) (M := M) γ hz_sourceγ] at h_raw
        rw [h_raw, hzγ_def]
      have hRHS_y : RHS y =
          (((chartKernelCutoff (I := I) (M := M) β :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            ((chartKernelCutoff (I := I) (M := M) γ :
                C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
            transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z) *
          eigenvectorChartComponentFun (I := I) (M := M)
            g r s i γ Q zγ := by
        rw [hRHS_def]
        simp only
        rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
          ← hz_def, transportCoeffManifold_apply, hT_eq]
      have h_cutγ : chartKernelCutoffPushed (I := I) (M := M) γ zγ =
          ((chartKernelCutoff (I := I) (M := M) γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
        rw [hzγ_def]
        exact chartKernelCutoffPushed_toEuclidean_extChartAt
          (I := I) (M := M) γ hz_sourceγ
      rw [hT_eq] at hy_cc hy_kc
      rw [h_cutγ] at hy_kc
      set Eγ : ℝ := eigenvectorChartComponentFun (I := I) (M := M)
        g r s i γ Q zγ with hEγ_def
      rw [hA_y, hy_cc, hRHS_y]
      by_cases hWy : W y = 0
      · rw [hWy, zero_mul, zero_mul]
      · have hWy_val : W y =
            ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) z := by
          rw [hW_def]
          simp only
          rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
            ← hz_def]
        have hz_pou : z ∈ tsupport
            (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
          refine subset_tsupport _ ?_
          rw [Function.mem_support]
          rw [hWy_val] at hWy
          exact hWy
        have h_cutβ : ((chartKernelCutoff (I := I) (M := M) β :
            C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 1 :=
          chartKernelCutoff_eqOn_one (I := I) (M := M) β hz_pou
        rw [h_cutβ, one_mul]
        rw [show transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z * Eγ =
            transitionCoeff (E := E) (I := I) (M := M) r s γ β P₀ Q z *
              (((chartKernelCutoff (I := I) (M := M) γ :
                  C^∞⟮I, M; ℝ⟯) : M → ℝ) z * Eγ) from by rw [← hy_kc]]
        ring
    have h_off_overlap : ∀ y, y ∉ chartOverlapEuclid (I := I) (M := M) β γ →
        W y * A y = W y * RHS y := by
      intro y hy_notin
      by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) β
      · set z : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y)
          with hz_def
        have hz_notin_sourceγ : z ∉ (chartAt H γ).source := by
          intro hz_sourceγ
          exact hy_notin
            ((mem_chartOverlapEuclid_iff_of_mem_chartTargetEuclid
              (I := I) (M := M) β γ hy_target).mpr hz_sourceγ)
        have hA_y : A y = 0 := by
          rw [hA_def]
          simp only
          rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
            ← hz_def, ite_eq_right hz_notin_sourceγ]
        have hRHS_y : RHS y = 0 := by
          rw [hRHS_def]
          simp only
          have h_cutγ_zero : ((chartKernelCutoff (I := I) (M := M) γ :
              C^∞⟮I, M; ℝ⟯) : M → ℝ) z = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h =>
              hz_notin_sourceγ
                (chartKernelCutoff_tsupport_subset_source (I := I) (M := M) γ h))
          have h_coeff_zero : chartPushedRaw (I := I) (M := M) β
              (transportCoeffManifold (I := I) (M := M) r s γ β P₀ Q) y = 0 := by
            rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy_target,
              ← hz_def, transportCoeffManifold_apply, h_cutγ_zero]
            ring
          rw [h_coeff_zero, zero_mul]
        rw [hA_y, hRHS_y]
      · have hWy : W y = 0 := by
          rw [hW_def]
          simp only
          exact chartPushedRaw_apply_of_notMem (I := I) (M := M) β _ hy_target
        rw [hWy, zero_mul, zero_mul]
    exact ae_eq_of_ae_eq_restrict_of_eqOn_compl hΩ_meas h_on_overlap
      h_off_overlap
  refine h_goal.trans ?_
  exact (Filter.EventuallyEq.refl _ W).mul hB_eq.symm

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/SmoothRepresentative/ChartComponentTransport.lean ======
