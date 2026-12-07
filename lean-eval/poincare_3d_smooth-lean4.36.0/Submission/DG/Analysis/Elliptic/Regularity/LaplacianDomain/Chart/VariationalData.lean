-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/CLM/Defs.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Multiplication/LeibnizSource.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientH1LipschitzBound.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/WeakPartialOnVolume.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/SmoothApproximation.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/ArbitraryTest.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/PulledIntegralContinuity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/Identity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/IntegralIdentity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Chart/VariationalData.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.Extend
import Submission.DG.Analysis.Elliptic.Regularity.LaplacianDomain.L2
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Analysis.Elliptic.Regularity.SmoothScalar.MulLp
import Submission.DG.Analysis.Elliptic.Operator.VariationalLaplacian
import Submission.DG.Geometry.Operator.Laplacian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Submission.DG.Analysis.Elliptic.Regularity.H1Compl.WeakPartialLimit
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.ComponentNormBound
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Analysis.Sobolev.Manifold.Measure.UniformChartComparison
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.H1ComplFromDom
import Submission.DG.Analysis.Elliptic.Regularity.H1Compl.ToLpChartBridge
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
import Submission.DG.Analysis.Elliptic.Operator.ChartLocalLaplacian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/CLM/Defs.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M]
  [CompactSpace M] in
lemma gradInnerSmooth_continuous
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    Continuous (fun x : M =>
      g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)) := by
  have h := TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g
    (gradG (I := I) g ρα) (gradG (I := I) g ⟨v.toFun, v.smooth⟩)
  refine h.congr ?_
  intro x
  change g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) =
    g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerSmooth_memLp_two
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    MemLp (fun x : M =>
        g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (gradInnerSmooth_continuous (I := I) (M := M) g ρα v).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def gradInnerSmooth
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (gradInnerSmooth_memLp_two (I := I) (M := M) g ρα v).toLp _

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerSmooth_def
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    gradInnerSmooth (I := I) (M := M) g ρα v =
      (gradInnerSmooth_memLp_two (I := I) (M := M) g ρα v).toLp _ := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerSmooth_coeFn
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    (gradInnerSmooth (I := I) (M := M) g ρα v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x)) :=
  MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
lemma gradInnerSmooth_pt_add
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v w : SmoothScalar g) (x : M) :
    g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g (v + w).toFun x) =
      g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) +
        g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g w.toFun x) := by
  have hgrad_add : gradFun (I := I) g (v + w).toFun x =
      gradFun (I := I) g v.toFun x + gradFun (I := I) g w.toFun x := by
    have hfun : (v + w).toFun = v.toFun + w.toFun := rfl
    rw [hfun]
    exact gradFun_add (I := I) g (v.smooth.mdifferentiable (by simp) x)
      (w.smooth.mdifferentiable (by simp) x)
  rw [hgrad_add, ContinuousLinearMap.map_add]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [CompactSpace M] in
lemma gradInnerSmooth_pt_smul
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (v : SmoothScalar g) (x : M) :
    g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g (c • v).toFun x) =
      c * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) := by
  have hgrad_smul : gradFun (I := I) g (c • v).toFun x =
      c • gradFun (I := I) g v.toFun x := by
    have h := SmoothScalar.grad_g_smul_apply (I := I) (g := g) c v x
    change gradFun (I := I) g (c • v).toFun x =
      c • gradFun (I := I) g v.toFun x at h
    exact h
  rw [hgrad_smul]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmooth_add
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v w : SmoothScalar g) :
    gradInnerSmooth (I := I) (M := M) g ρα (v + w) =
      gradInnerSmooth (I := I) (M := M) g ρα v +
        gradInnerSmooth (I := I) (M := M) g ρα w := by
  apply MeasureTheory.Lp.ext
  have h_sum_coe := MeasureTheory.Lp.coeFn_add
    (gradInnerSmooth (I := I) (M := M) g ρα v)
    (gradInnerSmooth (I := I) (M := M) g ρα w)
  have h_lhs := gradInnerSmooth_coeFn (I := I) (M := M) g ρα (v + w)
  have h_v := gradInnerSmooth_coeFn (I := I) (M := M) g ρα v
  have h_w := gradInnerSmooth_coeFn (I := I) (M := M) g ρα w
  refine h_lhs.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_sum_coe, h_v, h_w] with x h_sum h_v_eq h_w_eq
  rw [h_sum, Pi.add_apply, h_v_eq, h_w_eq]
  exact (gradInnerSmooth_pt_add (I := I) (M := M) g ρα v w x).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmooth_smul
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (v : SmoothScalar g) :
    gradInnerSmooth (I := I) (M := M) g ρα (c • v) =
      c • gradInnerSmooth (I := I) (M := M) g ρα v := by
  apply MeasureTheory.Lp.ext
  have h_smul_coe := MeasureTheory.Lp.coeFn_smul c
    (gradInnerSmooth (I := I) (M := M) g ρα v)
  have h_lhs := gradInnerSmooth_coeFn (I := I) (M := M) g ρα (c • v)
  have h_v := gradInnerSmooth_coeFn (I := I) (M := M) g ρα v
  refine h_lhs.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_smul_coe, h_v] with x h_smul h_v_eq
  rw [h_smul, Pi.smul_apply, h_v_eq, smul_eq_mul]
  exact (gradInnerSmooth_pt_smul (I := I) (M := M) g ρα c v x).symm

noncomputable def gradInnerSmoothLin
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun v := gradInnerSmooth (I := I) (M := M) g ρα v
  map_add' v w := gradInnerSmooth_add (I := I) (M := M) g ρα v w
  map_smul' c v := gradInnerSmooth_smul (I := I) (M := M) g ρα c v

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerSmoothLin_apply
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    gradInnerSmoothLin (I := I) (M := M) g ρα v =
      gradInnerSmooth (I := I) (M := M) g ρα v := rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M]
  in
private lemma exists_gradSupBound
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M,
        Real.sqrt (g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g ρα x)) ≤ C := by
  classical
  have hcont : Continuous (fun x : M => Real.sqrt
      (g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g ρα x))) := by
    have h_in := gradInnerSmooth_continuous (I := I) (M := M) g ρα
      ⟨ρα, ρα.contMDiff⟩
    exact Real.continuous_sqrt.comp h_in
  have hCpt := (isCompact_univ (X := M)).image hcont
  obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  have hxC : Real.sqrt (g.inner x (gradFun (I := I) g ρα x)
      (gradFun (I := I) g ρα x)) ≤ C₀ :=
    hC₀ ⟨x, Set.mem_univ _, rfl⟩
  exact hxC.trans (le_max_left _ _)

noncomputable def gradSupBound
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) : ℝ :=
  Classical.choose (exists_gradSupBound (I := I) (M := M) g ρα)

omit [NeZero (Module.finrank ℝ E)] [T2Space M]
  in
lemma gradSupBound_nonneg
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    0 ≤ gradSupBound (I := I) (M := M) g ρα :=
  (Classical.choose_spec
    (exists_gradSupBound (I := I) (M := M) g ρα)).1

omit [NeZero (Module.finrank ℝ E)] [T2Space M]
  in
lemma sqrt_inner_grad_self_le_gradSupBound
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (x : M) :
    Real.sqrt (g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g ρα x)) ≤ gradSupBound (I := I) (M := M) g ρα :=
  (Classical.choose_spec
    (exists_gradSupBound (I := I) (M := M) g ρα)).2 x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
lemma abs_gradInner_le_sqrt_mul_sqrt
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    |g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)| ≤
      Real.sqrt (g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g ρα x)) *
      Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) :=
  abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x _ _

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
lemma abs_gradInner_le_gradSupBound_mul_sqrt
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    |g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)| ≤
      gradSupBound (I := I) (M := M) g ρα *
        Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) := by
  have h1 := abs_gradInner_le_sqrt_mul_sqrt (I := I) (M := M) g ρα v x
  have h2 := sqrt_inner_grad_self_le_gradSupBound (I := I) (M := M) g ρα x
  have h_sqrt_v_nn : 0 ≤ Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
      (gradFun (I := I) g v.toFun x)) := Real.sqrt_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h_sqrt_v_nn)

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_gradInnerSmooth_sq
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ ^ 2 =
      ∫ x, (g.inner x (gradFun (I := I) g ρα x)
            (gradFun (I := I) g v.toFun x)) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := real_inner_self_eq_norm_sq (gradInnerSmooth (I := I) (M := M) g ρα v)
  rw [L2.inner_def (𝕜 := ℝ)] at h
  have hae_coe := gradInnerSmooth_coeFn (I := I) (M := M) g ρα v
  have hae : (fun a : M =>
        @inner ℝ _ _
          ((gradInnerSmooth (I := I) (M := M) g ρα v :
              Lp ℝ 2 _) a)
          ((gradInnerSmooth (I := I) (M := M) g ρα v :
              Lp ℝ 2 _) a)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun a : M =>
        (g.inner a (gradFun (I := I) g ρα a)
          (gradFun (I := I) g v.toFun a)) ^ 2) := by
    filter_upwards [hae_coe] with a hae_a
    rw [hae_a]
    rw [show (g.inner a (gradFun (I := I) g ρα a)
          (gradFun (I := I) g v.toFun a)) ^ 2 =
        g.inner a (gradFun (I := I) g ρα a)
          (gradFun (I := I) g v.toFun a) *
        g.inner a (gradFun (I := I) g ρα a)
          (gradFun (I := I) g v.toFun a) from sq _]
    rfl
  rw [integral_congr_ae hae] at h
  exact h.symm

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
lemma sq_gradInner_le_gradSupBound_sq_mul
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    (g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)) ^ 2 ≤
      gradSupBound (I := I) (M := M) g ρα ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) := by
  have h_abs := abs_gradInner_le_gradSupBound_mul_sqrt (I := I) (M := M) g ρα v x
  have h_abs_nn : 0 ≤ |g.inner x (gradFun (I := I) g ρα x)
      (gradFun (I := I) g v.toFun x)| := abs_nonneg _
  have h_rhs_nn : 0 ≤ gradSupBound (I := I) (M := M) g ρα *
      Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)) :=
    mul_nonneg (gradSupBound_nonneg (I := I) (M := M) g ρα) (Real.sqrt_nonneg _)
  have h_sq := mul_self_le_mul_self h_abs_nn h_abs
  have h_lhs_sq : |g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x)| *
      |g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x)| =
      (g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x)) ^ 2 := by
    rw [← sq, sq_abs]
  have h_v_self_nn : 0 ≤ g.inner x (gradFun (I := I) g v.toFun x)
      (gradFun (I := I) g v.toFun x) :=
    metric_inner_self_nonneg (I := I) (M := M) g x _
  have h_rhs_sq : (gradSupBound (I := I) (M := M) g ρα *
        Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))) *
      (gradSupBound (I := I) (M := M) g ρα *
        Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))) =
      gradSupBound (I := I) (M := M) g ρα ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) := by
    rw [show (gradSupBound (I := I) (M := M) g ρα *
            Real.sqrt _) *
          (gradSupBound (I := I) (M := M) g ρα *
            Real.sqrt _) =
        gradSupBound (I := I) (M := M) g ρα ^ 2 *
          (Real.sqrt _ * Real.sqrt _) from by ring]
    rw [Real.mul_self_sqrt h_v_self_nn]
  rw [h_lhs_sq] at h_sq
  rw [h_rhs_sq] at h_sq
  exact h_sq

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_gradInnerSmooth_sq_le_gradSupBound_sq_mul_integral
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ ^ 2 ≤
      gradSupBound (I := I) (M := M) g ρα ^ 2 *
        (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
            (gradFun (I := I) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  rw [norm_gradInnerSmooth_sq]
  have hpt : ∀ x : M,
      (g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g v.toFun x)) ^ 2 ≤
      gradSupBound (I := I) (M := M) g ρα ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) :=
    sq_gradInner_le_gradSupBound_sq_mul (I := I) (M := M) g ρα v
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hLHS_int : Integrable (fun x : M =>
      (g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x)) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M =>
        (g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g v.toFun x)) ^ 2) :=
      (gradInnerSmooth_continuous (I := I) (M := M) g ρα v).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS_int : Integrable (fun x : M =>
      g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M =>
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) :=
      gradInnerSmooth_continuous (I := I) (M := M) g
        ⟨v.toFun, v.smooth⟩ v
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS_const_int : Integrable (fun x : M =>
      gradSupBound (I := I) (M := M) g ρα ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hRHS_int.const_mul _
  have h_int_le := integral_mono_ae hLHS_int hRHS_const_int
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at h_int_le
  exact h_int_le

omit [NeZero (Module.finrank ℝ E)] in
lemma integral_inner_grad_self_le_h1_norm_sq
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
    ‖v‖ ^ 2 := by
  rw [SmoothScalar.norm_sq_eq_inner_self]
  unfold smoothScalarH1Inner
  have h_l2_nonneg :=
    SmoothScalar.integral_mul_self_nonneg (I := I) (M := M) (g := g) v
  have h_grad_eq :
      (∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    rfl
  linarith [h_grad_eq]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_gradInnerSmooth_le
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ ≤
      gradSupBound (I := I) (M := M) g ρα * ‖v‖ := by
  have h_sq : ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ ^ 2 ≤
      (gradSupBound (I := I) (M := M) g ρα * ‖v‖) ^ 2 := by
    calc ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ ^ 2
        ≤ gradSupBound (I := I) (M := M) g ρα ^ 2 *
            (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
                (gradFun (I := I) g v.toFun x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g)) :=
          norm_gradInnerSmooth_sq_le_gradSupBound_sq_mul_integral
            (I := I) (M := M) g ρα v
      _ ≤ gradSupBound (I := I) (M := M) g ρα ^ 2 * ‖v‖ ^ 2 := by
          have h_int_le := integral_inner_grad_self_le_h1_norm_sq (g := g) v
          have h_C_sq_nn : 0 ≤ gradSupBound (I := I) (M := M) g ρα ^ 2 := sq_nonneg _
          exact mul_le_mul_of_nonneg_left h_int_le h_C_sq_nn
      _ = (gradSupBound (I := I) (M := M) g ρα * ‖v‖) ^ 2 := by ring
  have h_lhs_nn : 0 ≤ ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ gradSupBound (I := I) (M := M) g ρα * ‖v‖ :=
    mul_nonneg (gradSupBound_nonneg (I := I) (M := M) g ρα) (norm_nonneg _)
  exact abs_le_of_sq_le_sq' h_sq h_rhs_nn |>.2

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmooth_norm_le
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : SmoothScalar g),
      ‖gradInnerSmooth (I := I) (M := M) g ρα v‖ ≤ C * ‖v‖ :=
  ⟨gradSupBound (I := I) (M := M) g ρα,
    gradSupBound_nonneg (I := I) (M := M) g ρα,
    norm_gradInnerSmooth_le (I := I) (M := M) g ρα⟩

noncomputable def gradInnerCLMOnSmooth
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (gradInnerSmoothLin (I := I) (M := M) g ρα).mkContinuous
    (gradSupBound (I := I) (M := M) g ρα)
    (fun v => norm_gradInnerSmooth_le (I := I) (M := M) g ρα v)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerCLMOnSmooth_apply
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    gradInnerCLMOnSmooth (I := I) (M := M) g ρα v =
      gradInnerSmooth (I := I) (M := M) g ρα v := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_toComplL_smoothScalar
    (g : SmoothRiemannianMetric I M) :
    DenseRange (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g) := by
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [NeZero (Module.finrank ℝ E)] in
private lemma isUniformInducing_toComplL_smoothScalar
    (g : SmoothRiemannianMetric I M) :
    IsUniformInducing
      (UniformSpace.Completion.toComplL :
        SmoothScalar g →L[ℝ] H1Compl g) := by
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalar g)

noncomputable def gradInnerCLM
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ContinuousLinearMap.extend (gradInnerCLMOnSmooth (I := I) (M := M) g ρα)
    (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g)

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g ρα
        (smoothToH1Compl (I := I) (M := M) g v) =
      gradInnerSmooth (I := I) (M := M) g ρα v := by
  unfold gradInnerCLM
  have h := ContinuousLinearMap.extend_eq
    (gradInnerCLMOnSmooth (I := I) (M := M) g ρα)
    (e := UniformSpace.Completion.toComplL)
    (denseRange_toComplL_smoothScalar (I := I) (M := M) g)
    (isUniformInducing_toComplL_smoothScalar (I := I) (M := M) g) v
  exact h

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/CLM/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Multiplication/LeibnizSource.lean ======
section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def laplacianOfChartPOU (g : SmoothRiemannianMetric I M) (α : M) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯),
    Δ_g_contMDiff (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma laplacianOfChartPOU_apply
    (g : SmoothRiemannianMetric I M) (α : M) (x : M) :
    (laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x =
      ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x := rfl

noncomputable def leibnizCompensatedSource (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
      (H1ComplToLp (I := I) (M := M) g u_h -
        laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)
    - (2 : ℝ) • gradInnerCLM (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h
    - smoothMulLp (I := I) (M := M) g
        (laplacianOfChartPOU (I := I) (M := M) g α)
        (H1ComplToLp (I := I) (M := M) g u_h)

abbrev fHLeibniz := leibnizCompensatedSource (I := I) (M := M)

omit [NeZero (Module.finrank ℝ E)] in
lemma fHLeibniz_def (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h =
      smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (H1ComplToLp (I := I) (M := M) g u_h -
            laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)
        - (2 : ℝ) • gradInnerCLM (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h
        - smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (H1ComplToLp (I := I) (M := M) g u_h) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem fHLeibniz_smoothToH1Compl (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) :
    leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v)
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)
        - (2 : ℝ) • gradInnerSmooth (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) v
        - smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (smoothToLp (I := I) (M := M) g v) := by
  rw [fHLeibniz_def]
  have h_oneSubLap :
      H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g v) -
        laplacianOp (I := I) (M := M) g
          ⟨smoothToH1Compl (I := I) (M := M) g v,
            smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v⟩ =
      smoothToLp (I := I) (M := M) g v.oneSubLapClassical := by
    rw [H1ComplToLp_smoothToH1Compl, laplacianOp_smoothToH1Compl]
    abel
  rw [h_oneSubLap]
  rw [gradInnerCLM_smoothToH1Compl]
  rw [H1ComplToLp_smoothToH1Compl]

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Multiplication/LeibnizSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientH1LipschitzBound.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace H1ComplGradientH1LipschitzBound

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
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedPartial_eq_fderiv_chartSmoothExt
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushedPartial (I := I) (M := M) g α j v y =
      (fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
        (EuclideanSpace.single j 1) := by
  classical
  unfold chartPushedPartial
  congr 1
  have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hOpen.mem_nhds hy] with z hz
  classical
  rcases hz with ⟨w, hw_target, hwz⟩
  have h_eq : (toEuclidean (E := E)).symm z = w := by
    rw [← hwz]; exact (toEuclidean (E := E)).symm_apply_apply w
  have h_chartPushed : chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun z =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) *
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) := by
    unfold chartPushed
    rfl
  rw [h_chartPushed]
  have h_chartSmoothExt : chartSmoothExt (I := I) (M := M) α
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x) z =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) *
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) := by
    have h_eq_z : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
      rw [h_eq]; exact hw_target
    change (if (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target then
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
      else 0) = _
    rw [ite_eq_left h_eq_z]
  rw [h_chartSmoothExt]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedPartial_aeEq_fderiv_chartSmoothExt
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    chartPushedPartial (I := I) (M := M) g α j v =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => (fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
        (EuclideanSpace.single j 1)) := by
  refine (MeasureTheory.ae_restrict_iff'
    (chartTargetEuclid_measurableSet (I := I) (M := M) α)).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  exact chartPushedPartial_eq_fderiv_chartSmoothExt (I := I) (M := M) g α j v hy

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedPartial_aeEq_fderiv_chartSmoothExt_volume
    (g : SmoothRiemannianMetric I M) (α : M) (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    chartPushedPartial (I := I) (M := M) g α j v =ᵐ[
        (volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => (fderiv ℝ (chartSmoothExt (I := I) (M := M) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
        (EuclideanSpace.single j 1)) := by
  refine (MeasureTheory.ae_restrict_iff'
    (chartTargetEuclid_measurableSet (I := I) (M := M) α)).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  exact chartPushedPartial_eq_fderiv_chartSmoothExt (I := I) (M := M) g α j v hy

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPulledWeightedMeasure_le_smul_volume_on_kPouCompact
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ M_d : ℝ, 0 ≤ M_d ∧
      (chartPulledWeightedMeasure (I := I) g α).restrict
          (kPouCompact (I := I) (M := M) α) ≤
        ENNReal.ofReal M_d •
          (volume : Measure EuclN).restrict (kPouCompact (I := I) (M := M) α) := by
  classical
  obtain ⟨M_d, hM_d_pos, hM_d_bd⟩ :=
    exists_density_sup_on_kPouCompact (I := I) (M := M) g α
  refine ⟨M_d, hM_d_pos.le, ?_⟩
  have hK_meas : MeasurableSet (kPouCompact (I := I) (M := M) α) :=
    (kPouCompact_isCompact (I := I) (M := M) α).measurableSet
  refine Measure.le_iff.2 ?_
  intro A hA
  rw [Measure.smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
  unfold chartPulledWeightedMeasure
  rw [withDensity_apply _ (hA.inter hK_meas)]
  calc ∫⁻ y in A ∩ kPouCompact (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) ∂(volume : Measure EuclN)
      ≤ ∫⁻ _y in A ∩ kPouCompact (I := I) (M := M) α,
          ENNReal.ofReal M_d ∂(volume : Measure EuclN) := by
        refine MeasureTheory.setLIntegral_mono_ae' (hA.inter hK_meas) ?_
        refine Filter.Eventually.of_forall (fun y hy => ?_)
        exact ENNReal.ofReal_le_ofReal (hM_d_bd y hy.2)
    _ = ENNReal.ofReal M_d * (volume : Measure EuclN)
          (A ∩ kPouCompact (I := I) (M := M) α) := by
        rw [MeasureTheory.setLIntegral_const]
    _ = ENNReal.ofReal M_d • (volume : Measure EuclN)
          (A ∩ kPouCompact (I := I) (M := M) α) := by rw [smul_eq_mul]

private noncomputable def chartPulledWeightedConst
    (g : SmoothRiemannianMetric I M) (α : M) : ℝ :=
  Real.sqrt (chartPulledWeightedMeasure_le_smul_volume_on_kPouCompact (I := I) (M := M) g α).choose

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPulledWeightedConst_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) :
    0 ≤ chartPulledWeightedConst (I := I) (M := M) g α := Real.sqrt_nonneg _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma eLpNorm_chartPulledWeighted_le_eLpNorm_volume_of_support_in_kPou
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : EuclN → ℝ} (hf_support : Function.support f ⊆ kPouCompact (I := I) (M := M) α) :
    eLpNorm f 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) ≤
      ENNReal.ofReal (chartPulledWeightedConst (I := I) (M := M) g α) *
        eLpNorm f 2
          ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set M_d_unsqrt : ℝ :=
    (chartPulledWeightedMeasure_le_smul_volume_on_kPouCompact (I := I) (M := M) g α).choose
    with hM_d_unsqrt_def
  have hM_d_nn : 0 ≤ M_d_unsqrt :=
    (chartPulledWeightedMeasure_le_smul_volume_on_kPouCompact (I := I) (M := M) g α).choose_spec.1
  have hM_d_le :
      (chartPulledWeightedMeasure (I := I) g α).restrict
          (kPouCompact (I := I) (M := M) α) ≤
        ENNReal.ofReal M_d_unsqrt •
          (volume : Measure EuclN).restrict (kPouCompact (I := I) (M := M) α) :=
    (chartPulledWeightedMeasure_le_smul_volume_on_kPouCompact (I := I) (M := M) g α).choose_spec.2
  change eLpNorm f 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) ≤
      ENNReal.ofReal (Real.sqrt M_d_unsqrt) *
        eLpNorm f 2
          ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α))
  have hK_sub_ChTE : kPouCompact (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α :=
    kPouCompact_subset_chartTargetEuclid (I := I) (M := M) α
  have h_support_in_ChTE : Function.support f ⊆ chartTargetEuclid (I := I) (M := M) α :=
    hf_support.trans hK_sub_ChTE
  have h_LHS_eq : eLpNorm f 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm f 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (kPouCompact (I := I) (M := M) α)) := by
    have h_target_indicator : (chartTargetEuclid (I := I) (M := M) α).indicator f = f := by
      funext y
      by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
      · simp [Set.indicator_of_mem hy]
      · have hy_zero : f y = 0 := by
          by_contra hy_ne
          exact hy (h_support_in_ChTE hy_ne)
        simp [Set.indicator_of_notMem hy, hy_zero]
    have h_kPou_indicator : (kPouCompact (I := I) (M := M) α).indicator f = f := by
      funext y
      by_cases hy : y ∈ kPouCompact (I := I) (M := M) α
      · simp [Set.indicator_of_mem hy]
      · have hy_zero : f y = 0 := by
          by_contra hy_ne
          exact hy (hf_support hy_ne)
        simp [Set.indicator_of_notMem hy, hy_zero]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict
          (chartTargetEuclid_measurableSet (I := I) (M := M) α).nullMeasurableSet, h_target_indicator]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict
          (kPouCompact_isCompact (I := I) (M := M) α).measurableSet.nullMeasurableSet, h_kPou_indicator]
  have h_RHS_eq : eLpNorm f 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm f 2
        ((volume : Measure EuclN).restrict
          (kPouCompact (I := I) (M := M) α)) := by
    have h_target_indicator : (chartTargetEuclid (I := I) (M := M) α).indicator f = f := by
      funext y
      by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
      · simp [Set.indicator_of_mem hy]
      · have hy_zero : f y = 0 := by
          by_contra hy_ne
          exact hy (h_support_in_ChTE hy_ne)
        simp [Set.indicator_of_notMem hy, hy_zero]
    have h_kPou_indicator : (kPouCompact (I := I) (M := M) α).indicator f = f := by
      funext y
      by_cases hy : y ∈ kPouCompact (I := I) (M := M) α
      · simp [Set.indicator_of_mem hy]
      · have hy_zero : f y = 0 := by
          by_contra hy_ne
          exact hy (hf_support hy_ne)
        simp [Set.indicator_of_notMem hy, hy_zero]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict
          (chartTargetEuclid_measurableSet (I := I) (M := M) α).nullMeasurableSet, h_target_indicator]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict
          (kPouCompact_isCompact (I := I) (M := M) α).measurableSet.nullMeasurableSet, h_kPou_indicator]
  rw [h_LHS_eq, h_RHS_eq]
  have h_mono : eLpNorm f 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (kPouCompact (I := I) (M := M) α)) ≤
      (ENNReal.ofReal M_d_unsqrt) ^ ((1 / (2 : ℝ≥0∞)).toReal) •
        eLpNorm f 2
          ((volume : Measure EuclN).restrict
            (kPouCompact (I := I) (M := M) α)) :=
    eLpNorm_le_of_measure_le_smul hM_d_le
  refine h_mono.trans ?_
  have h_toReal : ((1 / 2 : ℝ≥0∞).toReal : ℝ) = (1 : ℝ) / 2 := by
    rw [show (1 / 2 : ℝ≥0∞) = (1 : ℝ≥0∞) / 2 from rfl]
    simp
  rw [h_toReal]
  have h_pow_eq : ENNReal.ofReal M_d_unsqrt ^ ((1 : ℝ) / 2) =
      ENNReal.ofReal (Real.sqrt M_d_unsqrt) := by
    rw [Real.sqrt_eq_rpow]
    rw [← ENNReal.ofReal_rpow_of_nonneg hM_d_nn (by positivity)]
  rw [h_pow_eq, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma lintegral_enorm_v_toFun_sq_eq
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    ∫⁻ x, ‖v.toFun x‖ₑ ^ (2 : ℝ)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ENNReal.ofReal
        (∫ x, v.toFun x * v.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  classical
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => mul_self_nonneg _))
    (v.continuous_mul v).aestronglyMeasurable]
  rw [ENNReal.ofReal_toReal]
  · refine MeasureTheory.lintegral_congr ?_
    intro x
    have h1 : ‖v.toFun x‖ₑ ^ (2 : ℝ) = (‖v.toFun x‖ₑ)^(2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]
      rw [ENNReal.rpow_natCast]
    rw [h1]
    rw [Real.enorm_eq_ofReal_abs]
    rw [show ((ENNReal.ofReal |v.toFun x|)^2 : ℝ≥0∞) =
        ENNReal.ofReal |v.toFun x| * ENNReal.ofReal |v.toFun x| from sq _]
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [← abs_mul, abs_mul_self]
  · exact (v.integrable_mul v).lintegral_lt_top.ne

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_v_toFun_le_norm
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    eLpNorm v.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal ‖v‖ := by
  classical
  have h_inner_self : @inner ℝ _ _ v v = smoothScalarH1Inner (I := I) (M := M) v v := rfl
  have h_norm_sq : ‖v‖^2 = smoothScalarH1Inner (I := I) (M := M) v v := by
    rw [@norm_sq_eq_re_inner ℝ]
    change @inner ℝ _ _ v v = _
    rw [h_inner_self]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    v.smooth.continuous.aestronglyMeasurable]
  have h_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h_two_toReal]
  rw [lintegral_enorm_v_toFun_sq_eq (I := I) (M := M) v]
  have h_int_nn : 0 ≤ ∫ x, v.toFun x * v.toFun x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := v.integral_mul_self_nonneg
  rw [show ENNReal.ofReal (∫ x, v.toFun x * v.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ ((1 : ℝ) / 2) =
      ENNReal.ofReal (Real.sqrt
        (∫ x, v.toFun x * v.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g))) from by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg h_int_nn (by positivity)]]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_sqrt_sq_le : ∫ x, v.toFun x * v.toFun x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖^2 := by
    rw [h_norm_sq]
    unfold smoothScalarH1Inner
    have h_grad_nn := v.integral_inner_grad_self_nonneg
    linarith
  have h_norm_nn : 0 ≤ ‖v‖ := norm_nonneg _
  rw [show ‖v‖ = Real.sqrt (‖v‖^2) from (Real.sqrt_sq h_norm_nn).symm]
  exact Real.sqrt_le_sqrt h_sqrt_sq_le

omit [NeZero (Module.finrank ℝ E)] in
private lemma lintegral_enorm_sqrt_grad_v_sq_eq
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    ∫⁻ x, ‖Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x))‖ₑ
        ^ (2 : ℝ)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ENNReal.ofReal
        (∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  classical
  have h_inner_nn : ∀ x, 0 ≤ g.inner x (gradFun (I := I) g v.toFun x)
      (gradFun (I := I) g v.toFun x) := by
    intro x
    exact SmoothRiemannianMetric_inner_self_nonneg g x _
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => SmoothRiemannianMetric_inner_self_nonneg g x _))
    (v.continuous_inner_grad v).aestronglyMeasurable]
  rw [ENNReal.ofReal_toReal]
  · refine MeasureTheory.lintegral_congr ?_
    intro x
    have h_grad_eq : ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) = gradFun (I := I) g v.toFun x := by
      exact grad_g_apply (I := I) g ⟨v.toFun, v.smooth⟩ x
    rw [h_grad_eq]
    have h1 : ‖Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x))‖ₑ ^ (2 : ℝ) =
        (‖Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))‖ₑ)^(2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]
      rw [ENNReal.rpow_natCast]
    rw [h1]
    rw [Real.enorm_eq_ofReal_abs]
    have h_sqrt_nn : 0 ≤ Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)) := Real.sqrt_nonneg _
    rw [abs_of_nonneg h_sqrt_nn]
    rw [show ((ENNReal.ofReal
        (Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))))^(2 : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal
          (Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
            (gradFun (I := I) g v.toFun x))) *
          ENNReal.ofReal
            (Real.sqrt (g.inner x (gradFun (I := I) g v.toFun x)
              (gradFun (I := I) g v.toFun x))) from sq _]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.mul_self_sqrt (h_inner_nn x)]
  · exact (v.integrable_inner_grad v).lintegral_lt_top.ne

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_sqrt_grad_v_le_norm
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    eLpNorm (fun x : M => Real.sqrt (g.inner x
        (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x))) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal ‖v‖ := by
  classical
  have h_inner_self : @inner ℝ _ _ v v = smoothScalarH1Inner (I := I) (M := M) v v := rfl
  have h_norm_sq : ‖v‖^2 = smoothScalarH1Inner (I := I) (M := M) v v := by
    rw [@norm_sq_eq_re_inner ℝ]
    change @inner ℝ _ _ v v = _
    rw [h_inner_self]
  have h_inner_grad_cont : Continuous (fun x : M =>
      g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x)) := by
    have h := v.continuous_inner_grad v
    change Continuous (fun x : M =>
      g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x)) at h
    exact h
  have h_sqrt_grad_meas : AEStronglyMeasurable (fun x : M => Real.sqrt
      (g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x)))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (Real.continuous_sqrt.comp h_inner_grad_cont).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    h_sqrt_grad_meas]
  have h_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h_two_toReal]
  rw [lintegral_enorm_sqrt_grad_v_sq_eq (I := I) (M := M) v]
  have h_int_nn : 0 ≤ ∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    v.integral_inner_grad_self_nonneg
  rw [show ENNReal.ofReal (∫ x, g.inner x _ _ ∂_) ^ ((1 : ℝ) / 2) =
      ENNReal.ofReal (Real.sqrt (∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g))) from by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg h_int_nn (by positivity)]]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_sqrt_sq_le : ∫ x, g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖^2 := by
    rw [h_norm_sq]
    unfold smoothScalarH1Inner
    have h_v_nn := v.integral_mul_self_nonneg
    linarith
  have h_norm_nn : 0 ≤ ‖v‖ := norm_nonneg _
  rw [show ‖v‖ = Real.sqrt (‖v‖^2) from (Real.sqrt_sq h_norm_nn).symm]
  exact Real.sqrt_le_sqrt h_sqrt_sq_le

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedPartial_h1_lipschitz
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : SmoothScalar g),
      eLpNorm (chartPushedPartial (I := I) (M := M) g α j v) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal C * (‖v‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C_grad, hC_grad_nn, hC_grad_bd⟩ :=
    eLpNorm_fderiv_chartSmoothExt_apply_le_const_mul (I := I) (M := M) g α
      (p := (2 : ℝ≥0∞)) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  set M_sqrt : ℝ := chartPulledWeightedConst (I := I) (M := M) g α with hM_sqrt_def
  have hM_sqrt_nn : 0 ≤ M_sqrt :=
    chartPulledWeightedConst_nonneg (I := I) (M := M) g α
  set C : ℝ := M_sqrt * 2 * C_grad with hC_def
  have hC_nn : 0 ≤ C := by
    apply mul_nonneg
    · exact mul_nonneg hM_sqrt_nn (by norm_num)
    · exact hC_grad_nn
  refine ⟨C, hC_nn, ?_⟩
  intro v
  have h_aeEq := chartPushedPartial_aeEq_fderiv_chartSmoothExt
    (I := I) (M := M) g α j v
  rw [eLpNorm_congr_ae h_aeEq]
  have h_support : Function.support (fun y : EuclN => (fderiv ℝ
        (chartSmoothExt (I := I) (M := M) α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
        (EuclideanSpace.single j 1)) ⊆ kPouCompact (I := I) (M := M) α := by
    intro y hy
    have hy_ne : (fderiv ℝ
        (chartSmoothExt (I := I) (M := M) α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
        (EuclideanSpace.single j 1) ≠ 0 := hy
    have h_funeq : chartSmoothExt (I := I) (M := M) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x) =
        smoothChartExt (I := I) (M := M) g α v := by
      funext z
      classical
      by_cases hz : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target
      · change (if (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target then
            (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
          else 0) = _
        rw [ite_eq_left hz]
        rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v hz]
      · change (if (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target then
            (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
          else 0) = _
        rw [ite_eq_right hz]
        rw [smoothChartExt_apply_of_notMem_target (I := I) (M := M) g α v hz]
    rw [h_funeq] at hy_ne
    change (smoothChartExtPartial (I := I) (M := M) g α j v y) ≠ 0 at hy_ne
    exact smoothChartExtPartial_tsupport_subset_kPouCompact (I := I) (M := M) g α j v
      (subset_tsupport _ hy_ne)
  have h_density_le := eLpNorm_chartPulledWeighted_le_eLpNorm_volume_of_support_in_kPou
    (I := I) (M := M) g α (f := fun y : EuclN => (fderiv ℝ
      (chartSmoothExt (I := I) (M := M) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
      (EuclideanSpace.single j 1)) h_support
  refine h_density_le.trans ?_
  have h_grad_bd := hC_grad_bd v.smooth j
  have h_v_le := eLpNorm_v_toFun_le_norm (I := I) (M := M) v
  have h_grad_le := eLpNorm_sqrt_grad_v_le_norm (I := I) (M := M) v
  have h_sum_le :
      eLpNorm v.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g) +
        eLpNorm (fun x : M => Real.sqrt
          (g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal ‖v‖ + ENNReal.ofReal ‖v‖ := add_le_add h_v_le h_grad_le
  have h_norm_nn : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
  have h_two_norm : ENNReal.ofReal ‖v‖ + ENNReal.ofReal ‖v‖ = 2 * ENNReal.ofReal ‖v‖ := by
    rw [two_mul]
  calc ENNReal.ofReal M_sqrt *
        eLpNorm (fun y : EuclN => (fderiv ℝ
            (chartSmoothExt (I := I) (M := M) α
              (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x)) y)
            (EuclideanSpace.single j 1)) 2
          ((volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal M_sqrt *
          (ENNReal.ofReal C_grad *
            (eLpNorm v.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g) +
              eLpNorm (fun x : M => Real.sqrt
                (g.inner x (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x))) 2
                (riemannianVolumeMeasure (I := I) (M := M) g))) := by
        gcongr
    _ ≤ ENNReal.ofReal M_sqrt *
          (ENNReal.ofReal C_grad * (ENNReal.ofReal ‖v‖ + ENNReal.ofReal ‖v‖)) := by
        gcongr
    _ = ENNReal.ofReal M_sqrt *
          (ENNReal.ofReal C_grad * (2 * ENNReal.ofReal ‖v‖)) := by rw [h_two_norm]
    _ = ENNReal.ofReal (M_sqrt * 2 * C_grad) * ENNReal.ofReal ‖v‖ := by
        rw [show (M_sqrt * 2 * C_grad : ℝ) = M_sqrt * (C_grad * 2) from by ring]
        rw [ENNReal.ofReal_mul hM_sqrt_nn]
        rw [ENNReal.ofReal_mul hC_grad_nn]
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 from by
          rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from by norm_cast]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]
          rw [ENNReal.ofReal_natCast]]
        ring
    _ = ENNReal.ofReal C * (‖v‖₊ : ℝ≥0∞) := by
        rw [hC_def]
        congr 1
        rw [show ((‖v‖₊ : ℝ≥0∞) : ℝ≥0∞) = ENNReal.ofReal ‖v‖ from by
          rw [ENNReal.ofReal, Real.toNNReal_of_nonneg h_norm_nn]
          rfl]

noncomputable def chartPushedPartialLipschitzCanonical
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    ChartPushedPartialLipschitz (I := I) (M := M) g α j :=
  let h := chartPushedPartial_h1_lipschitz (I := I) (M := M) g α j
  { C := h.choose
    C_nonneg := h.choose_spec.1
    bound := by
      classical
      intro v
      rw [norm_chartPushedPartialLpLin (I := I) (M := M) g α j v]
      have h_bd := h.choose_spec.2 v
      have h_nn := h.choose_spec.1
      have h_norm_nn : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
      have h_lhs_finite : eLpNorm (chartPushedPartial (I := I) (M := M) g α j v) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) ≠ ⊤ :=
        (chartPushedPartial_memLp (I := I) (M := M) g α j v).ne
      have h_rhs_eq : ENNReal.ofReal h.choose * (‖v‖₊ : ℝ≥0∞) =
          ENNReal.ofReal (h.choose * ‖v‖) := by
        rw [show ((‖v‖₊ : ℝ≥0∞) : ℝ≥0∞) = ENNReal.ofReal ‖v‖ from by
          rw [ENNReal.ofReal, Real.toNNReal_of_nonneg h_norm_nn]
          rfl]
        rw [← ENNReal.ofReal_mul h_nn]
      rw [h_rhs_eq] at h_bd
      have h_toReal := (ENNReal.toReal_le_toReal h_lhs_finite ENNReal.ofReal_ne_top).mpr h_bd
      rwa [ENNReal.toReal_ofReal (mul_nonneg h_nn h_norm_nn)] at h_toReal }

end H1ComplGradientH1LipschitzBound
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/GradientH1LipschitzBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/WeakPartialOnVolume.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPushedWeakPartialOnVolume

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
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private noncomputable def extChartAtSymmExt (α : M) : E → M := by
  classical
  exact (extChartAt I α).target.piecewise
    (fun y : E => (extChartAt I α).symm y)
    (fun _ : E => α)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
private lemma extChartAtSymmExt_eq_on_target (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    extChartAtSymmExt (I := I) (M := M) α y = (extChartAt I α).symm y := by
  classical
  change (extChartAt I α).target.piecewise
    (fun y : E => (extChartAt I α).symm y)
    (fun _ : E => α) y = _
  rw [Set.piecewise_eq_of_mem _ _ _ hy]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
private lemma extChartAtSymmExt_measurable (α : M) :
    Measurable (extChartAtSymmExt (I := I) (M := M) α) := by
  classical
  unfold extChartAtSymmExt
  exact ContinuousOn.measurable_piecewise
    (continuousOn_extChartAt_symm (I := I) α)
    continuousOn_const
    (DifferentialGeometry.Integral.Measure.measurableSet_extChartAt_target
      (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma exists_density_inf_pos_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, c ≤ densityOnEuclid (I := I) g α y := by
  classical
  by_cases hKne : K.Nonempty
  · have h_dens_contOn : ContinuousOn (densityOnEuclid (I := I) g α) K :=
      (densityOnEuclid_continuousOn (I := I) g α).mono hK_in
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      hK_compact.exists_isMinOn hKne h_dens_contOn
    have h_pos : 0 < densityOnEuclid (I := I) g α y₀ :=
      densityOnEuclid_pos (I := I) g α (hK_in hy₀_mem)
    refine ⟨densityOnEuclid (I := I) g α y₀, h_pos, fun y hy => hy₀_min hy⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy
    rw [Set.not_nonempty_iff_eq_empty] at hKne
    rw [hKne] at hy
    exact absurd hy (Set.notMem_empty y)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma volume_restrict_le_smul_chartPulledWeightedMeasure_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ c : ℝ, 0 < c ∧
      (volume : Measure EuclN).restrict K ≤
        ENNReal.ofReal (c⁻¹) •
          (chartPulledWeightedMeasure (I := I) g α).restrict K := by
  classical
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_density_inf_pos_on_compact (I := I) (M := M) g α hK_compact hK_in
  refine ⟨c, hc_pos, ?_⟩
  have hK_meas : MeasurableSet K := hK_compact.measurableSet
  refine Measure.le_iff.2 ?_
  intro A hA
  rw [Measure.smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
  unfold chartPulledWeightedMeasure
  rw [withDensity_apply _ (hA.inter hK_meas)]
  have hc_ne_zero : c ≠ 0 := ne_of_gt hc_pos
  have h_lower :
      ENNReal.ofReal c * (volume : Measure EuclN) (A ∩ K) ≤
        ∫⁻ y in A ∩ K, ENNReal.ofReal (densityOnEuclid (I := I) g α y)
          ∂(volume : Measure EuclN) := by
    have h_const :
        ENNReal.ofReal c * (volume : Measure EuclN) (A ∩ K) =
          ∫⁻ _y in A ∩ K, ENNReal.ofReal c ∂(volume : Measure EuclN) := by
      rw [MeasureTheory.setLIntegral_const]
    rw [h_const]
    refine MeasureTheory.setLIntegral_mono_ae' (hA.inter hK_meas) ?_
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    exact ENNReal.ofReal_le_ofReal (hc_le y hy.2)
  have h_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have h_inv_mul_eq : ENNReal.ofReal (c⁻¹) * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt h_inv_pos),
        inv_mul_cancel₀ hc_ne_zero, ENNReal.ofReal_one]
  calc (volume : Measure EuclN) (A ∩ K)
      = 1 * (volume : Measure EuclN) (A ∩ K) := (one_mul _).symm
    _ = (ENNReal.ofReal (c⁻¹) * ENNReal.ofReal c) *
          (volume : Measure EuclN) (A ∩ K) := by rw [h_inv_mul_eq]
    _ = ENNReal.ofReal (c⁻¹) *
          (ENNReal.ofReal c * (volume : Measure EuclN) (A ∩ K)) := by
        rw [mul_assoc]
    _ ≤ ENNReal.ofReal (c⁻¹) *
          ∫⁻ y in A ∩ K, ENNReal.ofReal (densityOnEuclid (I := I) g α y)
            ∂(volume : Measure EuclN) := by gcongr

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
theorem eLpNorm_volume_restrict_le_eLpNorm_chartPulledWeighted_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclN → ℝ),
      eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
        ENNReal.ofReal C *
          eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨c, hc_pos, h_vol_le⟩ :=
    volume_restrict_le_smul_chartPulledWeightedMeasure_on_compact
      (I := I) (M := M) g α hK_compact hK_in
  refine ⟨Real.sqrt (c⁻¹), Real.sqrt_pos.mpr (inv_pos.mpr hc_pos), ?_⟩
  intro f
  have h_step1 :
      eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
        eLpNorm f 2 (ENNReal.ofReal (c⁻¹) •
          (chartPulledWeightedMeasure (I := I) g α).restrict K) :=
    eLpNorm_mono_measure f h_vol_le
  have hK_in_open :
      (chartPulledWeightedMeasure (I := I) g α).restrict K ≤
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α) :=
    Measure.restrict_mono hK_in (le_refl _)
  have h_mono_target :
      eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict K) ≤
        eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
    eLpNorm_mono_measure f hK_in_open
  by_cases hK_top : eLpNorm f 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict K) = ⊤
  · have htarget_top : eLpNorm f 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) = ⊤ := by
      apply top_unique
      simpa [hK_top] using h_mono_target
    rw [htarget_top]
    have hcoef : ENNReal.ofReal (Real.sqrt (c⁻¹)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr
        (Real.sqrt_pos.mpr (inv_pos.mpr hc_pos)))
    rw [ENNReal.mul_top hcoef]
    exact le_top
  · have hf_meas_K : AEStronglyMeasurable f
        ((chartPulledWeightedMeasure (I := I) g α).restrict K) :=
      aestronglyMeasurable_of_eLpNorm_ne_top hK_top
    have h_smul_eq :
        eLpNorm f 2 (ENNReal.ofReal (c⁻¹) •
            (chartPulledWeightedMeasure (I := I) g α).restrict K) =
          ENNReal.ofReal (c⁻¹) ^ ((1 : ℝ) / 2) •
            eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict K) := by
      have h_toReal : ((1 / 2 : ℝ≥0∞).toReal : ℝ) = (1 : ℝ) / 2 := by
        rw [show (1 / 2 : ℝ≥0∞) = (1 : ℝ≥0∞) / 2 from rfl]
        simp
      rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        f (ENNReal.ofReal (c⁻¹)) hf_meas_K]
      rw [h_toReal]
    rw [h_smul_eq] at h_step1
    have h_pow_eq : ENNReal.ofReal (c⁻¹) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal (Real.sqrt (c⁻¹)) := by
      rw [Real.sqrt_eq_rpow]
      rw [← ENNReal.ofReal_rpow_of_nonneg (le_of_lt (inv_pos.mpr hc_pos))
        (by positivity)]
    refine h_step1.trans ?_
    rw [h_pow_eq, smul_eq_mul]
    exact mul_le_mul' (le_refl _) h_mono_target

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedWeakPartialLp_smoothToH1Compl_eq_partial
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    ((chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
        (smoothToH1Compl (I := I) (M := M) g v)) : EuclN → ℝ) =ᵐ[
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedPartial (I := I) (M := M) g α j v := by
  have h_identity := chartPushedWeakPartialLp_smoothToH1Compl
    (I := I) (M := M) g α j
    (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) v
  rw [h_identity]
  unfold chartPushedPartialLp
  exact MeasureTheory.MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma memLp_of_chartPulledWeighted_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {f : EuclN → ℝ}
    (hf_memLp : MemLp f 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) :
    MemLp f 2 ((volume : Measure EuclN).restrict K) := by
  obtain ⟨C, _hC_pos, hC_bd⟩ :=
    eLpNorm_volume_restrict_le_eLpNorm_chartPulledWeighted_compact
      (I := I) (M := M) g α hK_compact hK_in
  refine lt_of_le_of_lt (hC_bd f) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_memLp

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedWeakPartialLp_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (u_h : H1Compl g)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (((chartPushedWeakPartialLp (I := I) (M := M) g α j
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
     ) : EuclN → ℝ))
      2 ((volume : Measure EuclN).restrict K) := by
  classical
  have hf_memLp_weighted := MeasureTheory.Lp.memLp
    (chartPushedWeakPartialLp (I := I) (M := M) g α j
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h)
  exact memLp_of_chartPulledWeighted_on_compact (I := I) (M := M) g α
    hK_compact hK_in hf_memLp_weighted

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_smoothApprox_seq
    (g : SmoothRiemannianMetric I M) (u_h : H1Compl g) :
    ∃ v : ℕ → SmoothScalar g,
      Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
        atTop (𝓝 u_h) := by
  classical
  have h_dense : DenseRange (smoothToH1Compl (I := I) (M := M) g) := by
    unfold smoothToH1Compl
    rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
        ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
        UniformSpace.Completion.coe_toComplL]
    exact UniformSpace.Completion.denseRange_coe
  have h_in_closure : u_h ∈ closure
      (Set.range (smoothToH1Compl (I := I) (M := M) g)) := by
    rw [h_dense.closure_range]
    trivial
  rw [mem_closure_iff_seq_limit] at h_in_closure
  obtain ⟨xs, hxs_in_range, hxs_tendsto⟩ := h_in_closure
  choose v hv using fun n => hxs_in_range n
  refine ⟨v, ?_⟩
  have h_eq : (fun n => smoothToH1Compl (I := I) (M := M) g (v n)) = xs := by
    funext n; exact hv n
  rw [h_eq]
  exact hxs_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_lp_tendsto_of_smoothApprox
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n)) atTop (𝓝 u_h)) :
    Tendsto (fun n => eLpNorm
      (fun y =>
        chartPushed (I := I) (M := M) (chartAtlasPOU I M) α (v n).toFun y -
          chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            (((H1ComplToLp (I := I) (M := M) g u_h)) : M → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
  classical
  have h_lp_tendsto : Tendsto (fun n =>
      smoothToLp (I := I) (M := M) g (v n)) atTop
      (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) := by
    have h_compose : Tendsto (fun n => H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g (v n))) atTop
        (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) :=
      ((H1ComplToLp (I := I) (M := M) g).continuous.tendsto _).comp h_tendsto
    have h_eq : (fun n => H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g (v n))) =
        (fun n => smoothToLp (I := I) (M := M) g (v n)) := by
      funext n
      exact H1ComplToLp_smoothToH1Compl (I := I) (M := M) g (v n)
    rw [← h_eq]; exact h_compose
  have h_norm_tendsto : Tendsto (fun n =>
        ‖smoothToLp (I := I) (M := M) g (v n) -
          H1ComplToLp (I := I) (M := M) g u_h‖) atTop (𝓝 0) := by
    have h_sub : Tendsto (fun n => smoothToLp (I := I) (M := M) g (v n) -
        H1ComplToLp (I := I) (M := M) g u_h) atTop (𝓝 0) := by
      have := h_lp_tendsto.sub
        (tendsto_const_nhds (x := H1ComplToLp (I := I) (M := M) g u_h))
      simpa using this
    have hnorm := (continuous_norm.tendsto (0 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))).comp h_sub
    rw [norm_zero] at hnorm
    exact hnorm.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h_lp_eLpNorm_tendsto :
      Tendsto (fun n => eLpNorm
        (((smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
    have h_eLpNorm_eq : ∀ n,
        eLpNorm (((smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) 2
          (riemannianVolumeMeasure (I := I) (M := M) g) =
          ENNReal.ofReal ‖smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h‖ := by
      intro n
      rw [Lp.norm_def]
      have h_sub_aeEq := MeasureTheory.Lp.coeFn_sub
        (smoothToLp (I := I) (M := M) g (v n))
        (H1ComplToLp (I := I) (M := M) g u_h)
      have h_eLp_congr := MeasureTheory.eLpNorm_congr_ae h_sub_aeEq (p := 2)
      rw [← h_eLp_congr]
      rw [ENNReal.ofReal_toReal
        ((Lp.memLp (smoothToLp (I := I) (M := M) g (v n) -
          H1ComplToLp (I := I) (M := M) g u_h)).eLpNorm_lt_top.ne)]
    have h_ofReal_tendsto :
        Tendsto (fun n => ENNReal.ofReal ‖smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h‖) atTop (𝓝 0) := by
      have h_comp := (ENNReal.continuous_ofReal.tendsto 0).comp h_norm_tendsto
      simp only [Function.comp_def, ENNReal.ofReal_zero] at h_comp
      exact h_comp
    have h_funeq : (fun n => eLpNorm
        (((smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)) =
        (fun n => ENNReal.ofReal ‖smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h‖) := funext h_eLpNorm_eq
    rw [h_funeq]; exact h_ofReal_tendsto
  set u_lim : M → ℝ := ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
    with hu_lim_def
  have hu_lim_meas : Measurable u_lim := (Lp.stronglyMeasurable _).measurable
  have hu_meas : ∀ n, Measurable (v n).toFun := fun n =>
    (v n).smooth.continuous.measurable
  have h_aeEq_diff : ∀ n,
      (((smoothToLp (I := I) (M := M) g (v n) -
          H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      fun x => (v n).toFun x - u_lim x := by
    intro n
    have h_sub_coeFn := MeasureTheory.Lp.coeFn_sub
      (smoothToLp (I := I) (M := M) g (v n))
      (H1ComplToLp (I := I) (M := M) g u_h)
    have h_smooth_coeFn : ((smoothToLp (I := I) (M := M) g (v n)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] (v n).toFun :=
      MeasureTheory.MemLp.coeFn_toLp (v n).memLp_two
    have h_step1 : (fun x => ((smoothToLp (I := I) (M := M) g (v n)) : M → ℝ) x -
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) x) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
        fun x => (v n).toFun x - u_lim x := by
      filter_upwards [h_smooth_coeFn] with x hx
      show ((smoothToLp (I := I) (M := M) g (v n)) : M → ℝ) x -
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) x =
        (v n).toFun x - u_lim x
      rw [hx]
    have h_pi_form : (((smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
        fun x => ((smoothToLp (I := I) (M := M) g (v n)) : M → ℝ) x -
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) x := by
      filter_upwards [h_sub_coeFn] with x hx
      rfl
    exact h_pi_form.trans h_step1
  have h_diff_tendsto :
      Tendsto (fun n => eLpNorm (fun x => (v n).toFun x - u_lim x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
    have h_funeq : (fun n => eLpNorm
        (((smoothToLp (I := I) (M := M) g (v n) -
            H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)) =
        (fun n => eLpNorm (fun x => (v n).toFun x - u_lim x) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)) := by
      funext n
      exact MeasureTheory.eLpNorm_congr_ae (h_aeEq_diff n)
    rw [← h_funeq]; exact h_lp_eLpNorm_tendsto
  exact chartPushed_tendsto_chartPulledWeightedMeasure (I := I) (M := M) g α
    hu_meas hu_lim_meas h_diff_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedWeakPartial_lp_tendsto_of_smoothApprox
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    {u_h : H1Compl g} {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n)) atTop (𝓝 u_h)) :
    Tendsto (fun n => eLpNorm
      (fun y =>
        chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
            u_h) : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
  classical
  have h_cwpL_tendsto : Tendsto (fun n => chartPushedWeakPartialLp
        (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
        (smoothToH1Compl (I := I) (M := M) g (v n))) atTop
      (𝓝 (chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h)) := by
    have h_cont :
        Continuous (chartPushedWeakPartialLp (I := I) (M := M) g α j
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)) :=
      chartPushedWeakPartialLp_continuous (I := I) (M := M) g α j _
    exact (h_cont.tendsto _).comp h_tendsto
  have h_smoothCase : ∀ n, chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
        (smoothToH1Compl (I := I) (M := M) g (v n)) =
        chartPushedPartialLp (I := I) (M := M) g α j (v n)
          (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) := fun n =>
    chartPushedWeakPartialLp_smoothToH1Compl (I := I) (M := M) g α j _ (v n)
  rw [show (fun n => chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
        (smoothToH1Compl (I := I) (M := M) g (v n))) =
      (fun n => chartPushedPartialLp (I := I) (M := M) g α j (v n)
        (chartPushedPartial_memLp (I := I) (M := M) g α j (v n))) from
      funext h_smoothCase] at h_cwpL_tendsto
  have h_norm_tendsto :
      Tendsto (fun n => ‖chartPushedPartialLp (I := I) (M := M) g α j (v n)
          (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
        chartPushedWeakPartialLp (I := I) (M := M) g α j
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h‖)
      atTop (𝓝 0) := by
    have h_sub : Tendsto (fun n => chartPushedPartialLp
          (I := I) (M := M) g α j (v n)
          (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
        chartPushedWeakPartialLp (I := I) (M := M) g α j
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h)
        atTop (𝓝 0) := by
      have := h_cwpL_tendsto.sub
        (tendsto_const_nhds (x := chartPushedWeakPartialLp
          (I := I) (M := M) g α j
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h))
      simpa using this
    have hnorm := (continuous_norm.tendsto (0 :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)))).comp h_sub
    rw [norm_zero] at hnorm
    exact hnorm.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h_eLpNorm_eq : ∀ n,
      eLpNorm (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
         ) : EuclN → ℝ)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) =
      ENNReal.ofReal ‖chartPushedPartialLp (I := I) (M := M) g α j (v n)
          (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
        chartPushedWeakPartialLp (I := I) (M := M) g α j
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h‖ := by
    intro n
    rw [Lp.norm_def]
    have h_sub_aeEq := MeasureTheory.Lp.coeFn_sub
      (chartPushedPartialLp (I := I) (M := M) g α j (v n)
        (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)))
      (chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h)
    have h_eLp_congr := MeasureTheory.eLpNorm_congr_ae h_sub_aeEq (p := 2)
    rw [← h_eLp_congr]
    rw [ENNReal.ofReal_toReal
      ((Lp.memLp (chartPushedPartialLp (I := I) (M := M) g α j (v n)
        (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
        chartPushedWeakPartialLp (I := I) (M := M) g α j
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
          u_h)).eLpNorm_lt_top.ne)]
  have h_lp_eLpNorm_tendsto :
      Tendsto (fun n =>
        eLpNorm (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
         ) : EuclN → ℝ)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
    have h_comp := (ENNReal.continuous_ofReal.tendsto 0).comp h_norm_tendsto
    simp only [Function.comp_def, ENNReal.ofReal_zero] at h_comp
    have h_funeq : (fun n =>
        eLpNorm (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
         ) : EuclN → ℝ)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) =
        (fun n => ENNReal.ofReal ‖chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h‖) :=
      funext h_eLpNorm_eq
    rw [h_funeq]; exact h_comp
  have h_aeEq_diff : ∀ n,
      (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
       ) : EuclN → ℝ)) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y := by
    intro n
    have h_sub_coeFn := MeasureTheory.Lp.coeFn_sub
      (chartPushedPartialLp (I := I) (M := M) g α j (v n)
        (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)))
      (chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h)
    have h_partialLp_coeFn :
        (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n))
         ) : EuclN → ℝ)) =ᵐ[
            (chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α)]
          chartPushedPartial (I := I) (M := M) g α j (v n) := by
      unfold chartPushedPartialLp
      exact MeasureTheory.MemLp.coeFn_toLp _
    have h_step1 : (fun y => ((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n))
           ) : EuclN → ℝ) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y := by
      filter_upwards [h_partialLp_coeFn] with y hy
      show ((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n))
           ) : EuclN → ℝ) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y =
        chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y
      rw [hy]
    have h_pi_form : (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
         ) : EuclN → ℝ)) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        fun y => ((chartPushedPartialLp (I := I) (M := M) g α j (v n)
              (chartPushedPartial_memLp (I := I) (M := M) g α j (v n))
           ) : EuclN → ℝ) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y := by
      filter_upwards [h_sub_coeFn] with y hy
      rfl
    exact h_pi_form.trans h_step1
  have h_eLpNorm_funeq : ∀ n,
      eLpNorm (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
         ) : EuclN → ℝ)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) =
      eLpNorm
        (fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := fun n =>
    MeasureTheory.eLpNorm_congr_ae (h_aeEq_diff n)
  have h_funeq2 : (fun n =>
        eLpNorm (((chartPushedPartialLp (I := I) (M := M) g α j (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α j (v n)) -
          chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
         ) : EuclN → ℝ)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) =
      (fun n => eLpNorm
        (fun y => chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
           ) : EuclN → ℝ) y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) :=
    funext h_eLpNorm_funeq
  rw [← h_funeq2]; exact h_lp_eLpNorm_tendsto

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushed_eqOn_chartTarget_smoothChartExt
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    Set.EqOn (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
      (smoothChartExt (I := I) (M := M) g α v)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  classical
  have h_toE_symm_in : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rcases hy with ⟨w, hw_target, hwy⟩
    have h_eq : (toEuclidean (E := E)).symm y = w := by
      rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
    rw [h_eq]; exact hw_target
  rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v h_toE_symm_in]
  unfold chartPushed
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma hasWeakPartialDeriv_chartPushedPartial_smooth
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g)
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    (hΩ_in : Ω ⊆ chartTargetEuclid (I := I) (M := M) α) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (chartPushedPartial (I := I) (M := M) g α j v)
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun) Ω := by
  classical
  intro φ hφ_smooth hφ_support hφ_sub
  have h_chartTarget_eqOn := chartPushed_eqOn_chartTarget_smoothChartExt (I := I) (M := M) g α v
  have h_eq_on : Set.EqOn (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
      (smoothChartExt (I := I) (M := M) g α v) Ω :=
    h_chartTarget_eqOn.mono hΩ_in
  have h_partial_eq_on : Set.EqOn (chartPushedPartial (I := I) (M := M) g α j v)
      (smoothChartExtPartial (I := I) (M := M) g α j v) Ω := by
    intro y hy
    exact chartPushedPartial_eq_smoothChartExtPartial_on_target
      (I := I) (M := M) g α j v (hΩ_in hy)
  have h_smooth_contDiff : ContDiff ℝ ∞ (smoothChartExt (I := I) (M := M) g α v) :=
    smoothChartExt_contDiff (I := I) (M := M) g α v
  have h_smooth_C1 : ContDiff ℝ 1 (smoothChartExt (I := I) (M := M) g α v) :=
    h_smooth_contDiff.of_le (by norm_cast)
  have h_weak_smooth :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
        (fun y => (fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y)
          (EuclideanSpace.single j 1))
        (smoothChartExt (I := I) (M := M) g α v) Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ_open h_smooth_C1
  have h_identity := h_weak_smooth φ hφ_smooth hφ_support hφ_sub
  have h_LHS_eq :
      ∫ x in Ω, chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun x *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        ∫ x in Ω, smoothChartExt (I := I) (M := M) g α v x *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
    apply setIntegral_congr_fun hΩ_open.measurableSet
    intro x hx
    simp only
    rw [h_eq_on hx]
  have h_RHS_eq :
      ∫ x in Ω, chartPushedPartial (I := I) (M := M) g α j v x * φ x =
        ∫ x in Ω, smoothChartExtPartial (I := I) (M := M) g α j v x * φ x := by
    apply setIntegral_congr_fun hΩ_open.measurableSet
    intro x hx
    simp only
    rw [h_partial_eq_on hx]
  change ∫ x in Ω, chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun x *
        (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
      -∫ x in Ω, chartPushedPartial (I := I) (M := M) g α j v x * φ x
  rw [h_LHS_eq, h_RHS_eq]
  unfold smoothChartExtPartial
  exact h_identity

omit [NeZero (Module.finrank ℝ E)] in
theorem hasWeakPartialDeriv_chartPushedWeakPartialLp_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (u_h : H1Compl g)
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hΩ_in_K : Ω ⊆ K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (((chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
       ) : EuclN → ℝ))
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) Ω := by
  classical
  obtain ⟨v, h_tendsto⟩ :=
    exists_smoothApprox_seq (I := I) (M := M) g u_h
  obtain ⟨C_vol, _hC_vol_pos, hC_vol_bd⟩ :=
    eLpNorm_volume_restrict_le_eLpNorm_chartPulledWeighted_compact
      (I := I) (M := M) g α hK_compact hK_in
  have h_vol_Ω_le_K : (volume : Measure EuclN).restrict Ω ≤
      (volume : Measure EuclN).restrict K :=
    Measure.restrict_mono hΩ_in_K (le_refl _)
  have hC_vol_Ω : ∀ (f : EuclN → ℝ),
      eLpNorm f 2 ((volume : Measure EuclN).restrict Ω) ≤
        ENNReal.ofReal C_vol *
          eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := fun f =>
    (eLpNorm_mono_measure f h_vol_Ω_le_K).trans (hC_vol_bd f)
  have h_func_tendsto :=
    chartPushed_lp_tendsto_of_smoothApprox (I := I) (M := M) g α h_tendsto
  have h_partial_tendsto :=
    chartPushedWeakPartial_lp_tendsto_of_smoothApprox
      (I := I) (M := M) g α j h_tendsto
  have h_func_tendsto_vol :
      Tendsto (fun n => eLpNorm
        (fun y =>
          chartPushed (I := I) (M := M) (chartAtlasPOU I M) α (v n).toFun y -
            chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) y) 2
        ((volume : Measure EuclN).restrict Ω))
      atTop (𝓝 0) := by
    have h_const_mul_tendsto :
        Tendsto (fun n => ENNReal.ofReal C_vol *
          eLpNorm
            (fun y =>
              chartPushed (I := I) (M := M) (chartAtlasPOU I M) α (v n).toFun y -
                chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
                  ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) y) 2
            ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C_vol)
        (b := 0) h_func_tendsto
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h_const_mul_tendsto
      (fun _ => zero_le) (fun n => hC_vol_Ω _)
  have h_partial_tendsto_vol :
      Tendsto (fun n => eLpNorm
        (fun y =>
          chartPushedPartial (I := I) (M := M) g α j (v n) y -
            ((chartPushedWeakPartialLp (I := I) (M := M) g α j
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
              u_h) : EuclN → ℝ) y) 2
        ((volume : Measure EuclN).restrict Ω))
      atTop (𝓝 0) := by
    have h_const_mul_tendsto :
        Tendsto (fun n => ENNReal.ofReal C_vol *
          eLpNorm
            (fun y =>
              chartPushedPartial (I := I) (M := M) g α j (v n) y -
                ((chartPushedWeakPartialLp (I := I) (M := M) g α j
                  (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
                  u_h) : EuclN → ℝ) y) 2
              ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C_vol)
        (b := 0) h_partial_tendsto
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h_const_mul_tendsto
      (fun _ => zero_le) (fun n => hC_vol_Ω _)
  set u_n_chart : ℕ → EuclN → ℝ := fun n =>
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α (v n).toFun
    with hu_n_chart_def
  set u_lim_chart : EuclN → ℝ :=
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
      ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
    with hu_lim_chart_def
  set g_n_chart : ℕ → EuclN → ℝ :=
    fun n => chartPushedPartial (I := I) (M := M) g α j (v n)
    with hg_n_chart_def
  set g_lim_chart : EuclN → ℝ :=
    ((chartPushedWeakPartialLp (I := I) (M := M) g α j
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
     ) : EuclN → ℝ)
    with hg_lim_chart_def
  have hu_n_aestrong_w : ∀ n,
      AEStronglyMeasurable (u_n_chart n)
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    intro n
    exact aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_of_lt (chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
        (I := I) (M := M) g α (v n).smooth.continuous.measurable
        (v n).memLp_two))
  have hu_lim_aestrong_w :
      AEStronglyMeasurable u_lim_chart
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
    exact aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_of_lt (chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
        (I := I) (M := M) g α ((Lp.stronglyMeasurable _).measurable)
        (Lp.memLp _)))
  have hu_n_memLp_w : ∀ n,
      MemLp (u_n_chart n) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := fun n =>
    chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
      (I := I) (M := M) g α (v n).smooth.continuous.measurable
      (v n).memLp_two
  have hu_lim_memLp_w :
      MemLp u_lim_chart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
    chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
      (I := I) (M := M) g α ((Lp.stronglyMeasurable _).measurable) (Lp.memLp _)
  have hg_n_memLp_w : ∀ n,
      MemLp (g_n_chart n) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := fun n =>
    chartPushedPartial_memLp (I := I) (M := M) g α j (v n)
  have hg_lim_memLp_w :
      MemLp g_lim_chart 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
    MeasureTheory.Lp.memLp _
  have hu_n_aestrong : ∀ n,
      AEStronglyMeasurable (u_n_chart n) ((volume : Measure EuclN).restrict Ω) := by
    intro n
    have h_w : AEStronglyMeasurable (u_n_chart n)
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt (hu_n_memLp_w n))
    set ψ : EuclN → ℝ := fun y =>
        ((chartAtlasPOU I M α : M → ℝ)
          (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y))) *
        (v n).toFun (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y))
      with hψ_def
    have hψ_meas : Measurable ψ := by
      refine Measurable.mul ?_ ?_
      · exact ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous.measurable).comp
          ((extChartAtSymmExt_measurable (I := I) (M := M) α).comp
            (toEuclidean (E := E)).symm.continuous.measurable)
      · exact ((v n).smooth.continuous.measurable).comp
          ((extChartAtSymmExt_measurable (I := I) (M := M) α).comp
            (toEuclidean (E := E)).symm.continuous.measurable)
    have h_ψ_eq : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        ψ y = u_n_chart n y := by
      intro y hy
      have h_toE_symm_in : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
        rcases hy with ⟨w, hw_target, hwy⟩
        have h_eq : (toEuclidean (E := E)).symm y = w := by
          rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
        rw [h_eq]; exact hw_target
      change ((chartAtlasPOU I M α : M → ℝ)
          (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y))) *
        (v n).toFun (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y)) =
        u_n_chart n y
      rw [extChartAtSymmExt_eq_on_target (I := I) (M := M) α h_toE_symm_in]
      rfl
    have h_aeEq : u_n_chart n =ᵐ[(volume : Measure EuclN).restrict Ω] ψ := by
      refine (MeasureTheory.ae_restrict_iff' hΩ_open.measurableSet).mpr ?_
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact (h_ψ_eq y (hK_in (hΩ_in_K hy))).symm
    exact hψ_meas.aestronglyMeasurable.congr h_aeEq.symm
  have hu_lim_aestrong :
      AEStronglyMeasurable u_lim_chart ((volume : Measure EuclN).restrict Ω) := by
    set u_lim_M : M → ℝ := ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)
      with hu_lim_M_def
    have hu_lim_M_meas : Measurable u_lim_M :=
      (Lp.stronglyMeasurable _).measurable
    set ψ : EuclN → ℝ := fun y =>
        ((chartAtlasPOU I M α : M → ℝ)
          (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y))) *
        u_lim_M (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y))
      with hψ_def
    have hψ_meas : Measurable ψ := by
      refine Measurable.mul ?_ ?_
      · exact ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous.measurable).comp
          ((extChartAtSymmExt_measurable (I := I) (M := M) α).comp
            (toEuclidean (E := E)).symm.continuous.measurable)
      · exact hu_lim_M_meas.comp
          ((extChartAtSymmExt_measurable (I := I) (M := M) α).comp
            (toEuclidean (E := E)).symm.continuous.measurable)
    have h_ψ_eq : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        ψ y = u_lim_chart y := by
      intro y hy
      have h_toE_symm_in : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
        rcases hy with ⟨w, hw_target, hwy⟩
        have h_eq : (toEuclidean (E := E)).symm y = w := by
          rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
        rw [h_eq]; exact hw_target
      change ((chartAtlasPOU I M α : M → ℝ)
          (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y))) *
        u_lim_M (extChartAtSymmExt (I := I) (M := M) α ((toEuclidean (E := E)).symm y)) =
        u_lim_chart y
      rw [extChartAtSymmExt_eq_on_target (I := I) (M := M) α h_toE_symm_in]
      rfl
    have h_aeEq : u_lim_chart =ᵐ[(volume : Measure EuclN).restrict Ω] ψ := by
      refine (MeasureTheory.ae_restrict_iff' hΩ_open.measurableSet).mpr ?_
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact (h_ψ_eq y (hK_in (hΩ_in_K hy))).symm
    exact hψ_meas.aestronglyMeasurable.congr h_aeEq.symm
  have hg_n_aestrong : ∀ n,
      AEStronglyMeasurable (g_n_chart n) ((volume : Measure EuclN).restrict Ω) := by
    intro n
    have h_smooth_strong : StronglyMeasurable
        (smoothChartExtPartial (I := I) (M := M) g α j (v n)) :=
      (smoothChartExtPartial_continuous (I := I) (M := M) g α j (v n)).stronglyMeasurable
    have h_aeEq : g_n_chart n =ᵐ[(volume : Measure EuclN).restrict Ω]
        smoothChartExtPartial (I := I) (M := M) g α j (v n) := by
      refine (MeasureTheory.ae_restrict_iff' hΩ_open.measurableSet).mpr ?_
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact chartPushedPartial_eq_smoothChartExtPartial_on_target
        (I := I) (M := M) g α j (v n) (hΩ_in_K hy |> hK_in)
    exact h_smooth_strong.aestronglyMeasurable.congr h_aeEq.symm
  have hg_lim_aestrong :
      AEStronglyMeasurable g_lim_chart ((volume : Measure EuclN).restrict Ω) :=
    (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hu_n_memLp : ∀ n, MemLp (u_n_chart n) 2 ((volume : Measure EuclN).restrict Ω) := by
    intro n
    refine lt_of_le_of_lt (hC_vol_Ω _) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu_n_memLp_w n)
  have hu_lim_memLp : MemLp u_lim_chart 2 ((volume : Measure EuclN).restrict Ω) := by
    refine lt_of_le_of_lt (hC_vol_Ω _) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_lim_memLp_w
  have hg_n_memLp : ∀ n, MemLp (g_n_chart n) 2 ((volume : Measure EuclN).restrict Ω) := by
    intro n
    refine lt_of_le_of_lt (hC_vol_Ω _) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg_n_memLp_w n)
  have hg_lim_memLp : MemLp g_lim_chart 2 ((volume : Measure EuclN).restrict Ω) := by
    refine lt_of_le_of_lt (hC_vol_Ω _) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lim_memLp_w
  have h_weak_n : ∀ n,
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
        (g_n_chart n) (u_n_chart n) Ω := by
    intro n
    change DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (chartPushedPartial (I := I) (M := M) g α j (v n))
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α (v n).toFun) Ω
    refine hasWeakPartialDeriv_chartPushedPartial_smooth
      (I := I) (M := M) g α j (v n) hΩ_open ?_
    exact hΩ_in_K.trans hK_in
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_tendsto_eLpNorm
    (d := Module.finrank ℝ E)
    (p := 2) (by norm_num) j
    (u_n := u_n_chart) (g_n := g_n_chart)
    (u := u_lim_chart) (g := g_lim_chart)
    hu_n_memLp hg_n_memLp hu_lim_memLp hg_lim_memLp h_weak_n
    h_func_tendsto_vol h_partial_tendsto_vol

end ChartPushedWeakPartialOnVolume
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/WeakPartialOnVolume.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/SmoothApproximation.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainVariationalLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearSmooth
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def pouScalar
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x
  smooth :=
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff).mul v.smooth

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouScalar_toFun
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) :
    (pouScalar (I := I) (M := M) α v).toFun =
      fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouScalar_hasCompactSupport
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) :
    HasCompactSupport (pouScalar (I := I) (M := M) α v).toFun :=
  HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouScalar_tsupport_subset_chartSource
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) :
    tsupport (pouScalar (I := I) (M := M) α v).toFun ⊆ (chartAt H α).source := by
  rw [pouScalar_toFun]
  classical
  have h_support_sub : Function.support
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v.toFun x) ⊆
        Function.support fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra hρ_zero
    apply hx
    simp only [Function.mem_support, not_not] at hρ_zero
    rw [hρ_zero]; ring
  have h_tsupp_sub :
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          v.toFun x) ⊆
        tsupport fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
    closure_mono h_support_sub
  exact h_tsupp_sub.trans
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPullback_pouScalar_eq_chartPushed
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPullback (I := I) α (pouScalar (I := I) (M := M) α v).toFun y =
      chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun y := by
  rw [chartPullback_apply_of_mem (I := I) α _ hy]
  rfl

private theorem smooth_principal_identity
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (_hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          chartPushedPartial (I := I) (M := M) g α i v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN) =
    -∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
          (pouScalar (I := I) (M := M) α v).smooth⟩)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        ψ y
      ∂(volume : Measure EuclN) := by
  classical
  set f : M → ℝ := (pouScalar (I := I) (M := M) α v).toFun with hf_def
  have hf_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := (pouScalar (I := I) (M := M) α v).smooth
  have hf_cs : HasCompactSupport f :=
    pouScalar_hasCompactSupport (I := I) (M := M) α v
  have hf_support : tsupport f ⊆ (chartAt H α).source :=
    pouScalar_tsupport_subset_chartSource (I := I) (M := M) α v
  obtain ⟨B, hB_match, hB_c, hB_solv⟩ :=
    chart_pulled_smooth_weak_solution (I := I) (M := M) g α hf_smooth hf_cs hf_support
  obtain ⟨_hB_cd, hB_solv⟩ := hB_solv
  have h_bilin : B.bilin (chartPullback (I := I) α f) ψ =
      ∫ y in (Set.univ : Set EuclN),
        negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y :=
    hB_solv ψ hψ hψ_cs (Set.subset_univ _)
  rw [MeasureTheory.setIntegral_univ] at h_bilin
  set K_main : Set EuclN :=
    euclideanChartImageOfTsupport (I := I) (M := M) α f with hK_main_def
  have hK_main_subset_target :
      K_main ⊆ chartTargetEuclid (I := I) (M := M) α :=
    euclideanChartImageOfTsupport_subset_chartTargetEuclid (I := I) (M := M) α hf_support
  have h_bilin_univ : B.bilin (chartPullback (I := I) α f) ψ =
      ∫ y, B.principalIntegrand (chartPullback (I := I) α f) ψ y := by
    unfold SmoothEllipticBilinearForm.bilin
    rw [MeasureTheory.setIntegral_univ]
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun y => ?_))
    change B.principalIntegrand (chartPullback (I := I) α f) ψ y +
        B.c y * chartPullback (I := I) α f y * ψ y =
      B.principalIntegrand (chartPullback (I := I) α f) ψ y
    rw [hB_c]; simp
  rw [h_bilin_univ] at h_bilin
  have h_chartPull_tsupp_in_K_main :
      tsupport (chartPullback (I := I) α f) ⊆ K_main :=
    chartPullback_tsupport_subset (I := I) α hf_cs hf_support
  have h_principal_zero_off_K_main : ∀ y, y ∉ K_main →
      B.principalIntegrand (chartPullback (I := I) α f) ψ y = 0 := by
    intro y hy_not_K
    have hy_not_support : y ∉ tsupport (chartPullback (I := I) α f) := fun h =>
      hy_not_K (h_chartPull_tsupp_in_K_main h)
    have h_compl_open : IsOpen (tsupport (chartPullback (I := I) α f))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    have h_ev : chartPullback (I := I) α f =ᶠ[𝓝 y]
        (fun _ : EuclN => (0 : ℝ)) := by
      filter_upwards [h_compl_open.mem_nhds hy_not_support] with z hz
      by_contra hne
      exact hz (subset_tsupport _ hne)
    have h_fderiv_zero : fderiv ℝ (chartPullback (I := I) α f) y = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq h_ev]
      exact fderiv_const_apply _
    unfold SmoothEllipticBilinearForm.principalIntegrand
    refine Finset.sum_eq_zero ?_
    intro i _
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [h_fderiv_zero]
    change B.a y i j * (0 : EuclN →L[ℝ] ℝ) (EuclideanSpace.single i 1) *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0
    rw [zero_apply]; ring
  have h_negDens_zero_off : ∀ y, y ∉ chartTargetEuclid (I := I) (M := M) α →
      negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y = 0 := by
    intro y hy
    rw [negDensityLaplacianPullback_apply_of_notMem (I := I) g hf_smooth α hy]
    ring
  have h_chartTarget_meas :
      MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_LHS_set : ∫ y, B.principalIntegrand (chartPullback (I := I) α f) ψ y =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        B.principalIntegrand (chartPullback (I := I) α f) ψ y := by
    rw [← MeasureTheory.integral_indicator h_chartTarget_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      change B.principalIntegrand (chartPullback (I := I) α f) ψ y = 0
      exact h_principal_zero_off_K_main y
        (fun h => hy (hK_main_subset_target h))
  have h_RHS_set :
      ∫ y, negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y := by
    rw [← MeasureTheory.integral_indicator h_chartTarget_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      change negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y = 0
      exact h_negDens_zero_off y hy
  have h_principalIntegrand_eq :
      ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        B.principalIntegrand (chartPullback (I := I) α f) ψ y =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i v y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1) := by
    intro y hy
    by_cases hy_K : y ∈ K_main
    · unfold SmoothEllipticBilinearForm.principalIntegrand
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hB_match y hy_K i j]
      have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_ev :
          chartPullback (I := I) α f =ᶠ[𝓝 y]
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun) := by
        filter_upwards [hOpen.mem_nhds hy] with z hz
        exact chartPullback_pouScalar_eq_chartPushed (I := I) (M := M) α v hz
      have h_fderiv :
          fderiv ℝ (chartPullback (I := I) α f) y =
            fderiv ℝ (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun) y :=
        Filter.EventuallyEq.fderiv_eq h_ev
      rw [h_fderiv]
      change weightedInvGramOnEuclid g α i j y *
          (fderiv ℝ _ y) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1) =
        weightedInvGramOnEuclid g α i j y *
          chartPushedPartial g α i v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
      rw [chartPushedPartial_def]
    · have h_principal_zero :
          B.principalIntegrand (chartPullback (I := I) α f) ψ y = 0 :=
        h_principal_zero_off_K_main y hy_K
      rw [h_principal_zero]
      have hy_not_support : y ∉ tsupport (chartPullback (I := I) α f) := fun h =>
        hy_K (h_chartPull_tsupp_in_K_main h)
      have h_compl_open : IsOpen (tsupport (chartPullback (I := I) α f))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have h_ev : chartPullback (I := I) α f =ᶠ[𝓝 y]
          (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [h_compl_open.mem_nhds hy_not_support] with z hz
        by_contra hne
        exact hz (subset_tsupport _ hne)
      have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_ev2 :
          chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun =ᶠ[𝓝 y]
            (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [hOpen.mem_nhds hy, h_compl_open.mem_nhds hy_not_support] with z hz_T hz_support
        have h_pull_zero : chartPullback (I := I) α f z = 0 := by
          by_contra hne
          exact hz_support (subset_tsupport _ hne)
        have h_eq := chartPullback_pouScalar_eq_chartPushed (I := I) (M := M) α v hz_T
        rw [← h_eq]; exact h_pull_zero
      have h_fderiv_zero :
          fderiv ℝ (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun) y = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq h_ev2]
        exact fderiv_const_apply _
      refine (Finset.sum_eq_zero ?_).symm
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      change weightedInvGramOnEuclid g α i j y *
          chartPushedPartial g α i v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0
      rw [chartPushedPartial_def]
      rw [h_fderiv_zero]
      change weightedInvGramOnEuclid g α i j y *
          (0 : EuclN →L[ℝ] ℝ) (EuclideanSpace.single i 1) *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0
      rw [zero_apply]; ring
  have h_negDens_eq :
      ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y =
        - (densityOnEuclid (I := I) g α y *
          (ΔG (I := I) g ⟨_, hf_smooth⟩)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y) := by
    intro y hy
    rw [negDensityLaplacianPullback_apply_of_mem (I := I) g hf_smooth α hy]
    ring
  have h_LHS_final :
      ∫ y, B.principalIntegrand (chartPullback (I := I) α f) ψ y =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i v y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1) := by
    rw [h_LHS_set]
    apply MeasureTheory.setIntegral_congr_fun h_chartTarget_meas
    exact h_principalIntegrand_eq
  have h_RHS_final :
      ∫ y, negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y =
      -∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (ΔG (I := I) g ⟨_, hf_smooth⟩)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y := by
    rw [h_RHS_set]
    rw [show (∫ y in chartTargetEuclid (I := I) (M := M) α,
              negDensityLaplacianPullback (I := I) g hf_smooth α y * ψ y) =
            ∫ y in chartTargetEuclid (I := I) (M := M) α,
              -(densityOnEuclid (I := I) g α y *
                (ΔG (I := I) g ⟨_, hf_smooth⟩)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
                ψ y) from ?_]
    · rw [MeasureTheory.integral_neg]
    · apply MeasureTheory.setIntegral_congr_fun h_chartTarget_meas
      intro y hy
      exact h_negDens_eq y hy
  rw [← h_LHS_final, h_bilin, h_RHS_final]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushed_v_eq_chartPullback_pouScalar_on_chartTarget
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun y =
      chartPullback (I := I) α (pouScalar (I := I) (M := M) α v).toFun y :=
  (chartPullback_pouScalar_eq_chartPushed (I := I) (M := M) α v hy).symm

omit [NeZero (Module.finrank ℝ E)] in
lemma pouScalar_oneSubLapClassical_eq
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g) :
    (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun =
      (pouScalar (I := I) (M := M) α v).toFun -
        ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
          (pouScalar (I := I) (M := M) α v).smooth⟩ := rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma integrable_density_pull_mul_test
    {g : SmoothRiemannianMetric I M} (α : M)
    {h : M → ℝ} (hh_cont : Continuous h)
    {ψ : EuclN → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    IntegrableOn (fun y : EuclN =>
      densityOnEuclid (I := I) g α y *
        h ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y)
      (chartTargetEuclid (I := I) (M := M) α) volume := by
  classical
  have h_density_cont : ContinuousOn (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (densityOnEuclid_contDiffOn (I := I) g α).continuousOn
  have h_symm_cont : ContinuousOn (fun y : EuclN =>
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (contMDiffOn_chart_symm (I := I) (M := M) α).continuousOn
  have h_pull_h_cont : ContinuousOn (fun y : EuclN =>
      h ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
      (chartTargetEuclid (I := I) (M := M) α) :=
    hh_cont.continuousOn.comp h_symm_cont (Set.mapsTo_univ _ _)
  have hcontOn : ContinuousOn (fun y : EuclN =>
      densityOnEuclid (I := I) g α y *
        h ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine (h_density_cont.mul h_pull_h_cont).mul ?_
    exact hψ_cont.continuousOn
  have h_chartTarget_meas :
      MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_global_cont : Continuous (fun y : EuclN =>
      (chartTargetEuclid (I := I) (M := M) α).indicator
        (fun z => densityOnEuclid (I := I) g α z *
          h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport ψ
    · have hyT : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
      have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_ev_indicator :
          (fun y => (chartTargetEuclid (I := I) (M := M) α).indicator
              (fun z => densityOnEuclid (I := I) g α z *
                h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) y) =ᶠ[𝓝 y]
            (fun z => densityOnEuclid (I := I) g α z *
              h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) := by
        filter_upwards [hOpen.mem_nhds hyT] with z hz
        exact Set.indicator_of_mem hz _
      refine ContinuousAt.congr ?_ h_ev_indicator.symm
      exact hcontOn.continuousAt (hOpen.mem_nhds hyT)
    · have hOpen_compl : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
      have h_ev_indicator :
          (fun y => (chartTargetEuclid (I := I) (M := M) α).indicator
              (fun z => densityOnEuclid (I := I) g α z *
                h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) y) =ᶠ[𝓝 y]
            (fun _ => (0 : ℝ)) := by
        filter_upwards [hOpen_compl.mem_nhds hy] with z hz
        have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzT : z ∈ chartTargetEuclid (I := I) (M := M) α
        · rw [Set.indicator_of_mem hzT]
          change densityOnEuclid (I := I) g α z *
              h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z = 0
          rw [hψ_z]; ring
        · rw [Set.indicator_of_notMem hzT]
      refine ContinuousAt.congr ?_ h_ev_indicator.symm
      exact continuousAt_const
  have h_support_in_tsupp : Function.support
      (fun y : EuclN =>
        (chartTargetEuclid (I := I) (M := M) α).indicator
          (fun z => densityOnEuclid (I := I) g α z *
            h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) y) ⊆
        tsupport ψ := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyψ
    apply hy
    have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyψ
    by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [Set.indicator_of_mem hyT]
      change densityOnEuclid (I := I) g α y *
          h ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y = 0
      rw [hψ_y]; ring
    · rw [Set.indicator_of_notMem hyT]
  have h_int_global : Integrable
      (fun y : EuclN =>
        (chartTargetEuclid (I := I) (M := M) α).indicator
          (fun z => densityOnEuclid (I := I) g α z *
            h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) y)
      volume := by
    apply h_global_cont.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro hψ_cs ?_
    intro y hy
    by_contra hne
    have hy_support : y ∈ Function.support _ := hne
    exact hy (h_support_in_tsupp hy_support)
  rw [MeasureTheory.IntegrableOn]
  rw [show Integrable (fun y : EuclN => densityOnEuclid (I := I) g α y *
        h ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y)
        (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) =
      Integrable (fun y : EuclN =>
        (chartTargetEuclid (I := I) (M := M) α).indicator
          (fun z => densityOnEuclid (I := I) g α z *
            h ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * ψ z) y)
        volume from ?_]
  · exact h_int_global
  · rw [MeasureTheory.integrable_indicator_iff h_chartTarget_meas]
    rfl

private theorem smooth_variational_identity
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          chartPushedPartial (I := I) (M := M) g α i v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        ((pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        ψ y
      ∂(volume : Measure EuclN) := by
  classical
  have h_principal :=
    smooth_principal_identity (I := I) (M := M) α v hψ hψ_cs hψ_support
  set f_pou : M → ℝ := (pouScalar (I := I) (M := M) α v).toFun with hf_pou_def
  set H : M → ℝ := f_pou -
      ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
        (pouScalar (I := I) (M := M) α v).smooth⟩ with hH_def
  have h_chartTarget_meas :
      MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_u_mass_eq :
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun y * ψ y) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          f_pou ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y :=
    rfl
  rw [h_u_mass_eq, h_principal]
  have h_density_cont : ContinuousOn (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (densityOnEuclid_contDiffOn (I := I) g α).continuousOn
  have hψ_cont : Continuous ψ := hψ.continuous
  have h_symm_cont : ContinuousOn (fun y : EuclN =>
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (contMDiffOn_chart_symm (I := I) (M := M) α).continuousOn
  have hf_pou_cont : Continuous f_pou :=
    (pouScalar (I := I) (M := M) α v).smooth.continuous
  have h_pull_f_cont :
      ContinuousOn (fun y : EuclN =>
        f_pou ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) :=
    hf_pou_cont.continuousOn.comp h_symm_cont (Set.mapsTo_univ _ _)
  have h_Δ_cont : Continuous
      (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
        (pouScalar (I := I) (M := M) α v).smooth⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
      (pouScalar (I := I) (M := M) α v).smooth⟩).continuous
  have h_pull_Δ_cont :
      ContinuousOn (fun y : EuclN =>
        (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
          (pouScalar (I := I) (M := M) α v).smooth⟩)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_Δ_cont.continuousOn.comp h_symm_cont (Set.mapsTo_univ _ _)
  have hint_f : IntegrableOn (fun y : EuclN =>
      densityOnEuclid (I := I) g α y *
        f_pou ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y)
      (chartTargetEuclid (I := I) (M := M) α) volume :=
    integrable_density_pull_mul_test (I := I) (M := M) α
      hf_pou_cont hψ_cont hψ_cs hψ_support
  have hint_Δ : IntegrableOn (fun y : EuclN =>
      densityOnEuclid (I := I) g α y *
        (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
          (pouScalar (I := I) (M := M) α v).smooth⟩)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y)
      (chartTargetEuclid (I := I) (M := M) α) volume :=
    integrable_density_pull_mul_test (I := I) (M := M) α
      h_Δ_cont hψ_cont hψ_cs hψ_support
  have h_RHS_split : ∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        ψ y =
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          f_pou ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y) -
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
            (pouScalar (I := I) (M := M) α v).smooth⟩)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y := by
    rw [← MeasureTheory.integral_sub hint_f hint_Δ]
    apply MeasureTheory.setIntegral_congr_fun h_chartTarget_meas
    intro y _hy
    change densityOnEuclid (I := I) g α y *
        (f_pou ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) -
          (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
            (pouScalar (I := I) (M := M) α v).smooth⟩)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) * ψ y =
      densityOnEuclid (I := I) g α y *
        f_pou ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y -
      densityOnEuclid (I := I) g α y *
        (ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
          (pouScalar (I := I) (M := M) α v).smooth⟩)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y
    ring
  rw [h_RHS_split]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma exists_bound_for_invGram_mul_fderiv_psi
    {g : SmoothRiemannianMetric I M} (α : M) (i j : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : EuclN,
      |invGramOnEuclid (I := I) g α i j y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)| ≤ M := by
  classical
  have h_invGram_contOn : ContinuousOn
      (fun y : EuclN => invGramOnEuclid (I := I) g α i j y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (invGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_invGram_contOn_support : ContinuousOn
      (fun y : EuclN => invGramOnEuclid (I := I) g α i j y)
      (tsupport ψ) :=
    h_invGram_contOn.mono hψ_support
  have h_fderiv_cont : Continuous
      (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) := by
    have h1 : Continuous (fderiv ℝ ψ) :=
      hψ_cd.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have h_prod_contOn : ContinuousOn
      (fun y : EuclN => invGramOnEuclid (I := I) g α i j y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      (tsupport ψ) :=
    h_invGram_contOn_support.mul h_fderiv_cont.continuousOn
  obtain ⟨M, _hM⟩ := (hψ_cs : IsCompact (tsupport ψ)).bddAbove_image h_prod_contOn.abs
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ tsupport ψ
  · have : |invGramOnEuclid (I := I) g α i j y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)| ≤ M := by
      apply _hM
      exact ⟨y, hy, rfl⟩
    exact this.trans (le_max_left _ _)
  · have hy_not : y ∉ Function.support (fderiv ℝ ψ) := by
      intro h
      apply hy
      have h_support : Function.support (fderiv ℝ ψ) ⊆ tsupport ψ := support_fderiv_subset ℝ
      exact h_support h
    have h_fderiv_zero : fderiv ℝ ψ y = 0 := Function.notMem_support.mp hy_not
    have h_zero : (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0 := by
      rw [h_fderiv_zero]
      change (0 : EuclN →L[ℝ] ℝ) (EuclideanSpace.single j 1) = 0
      rw [zero_apply]
    rw [h_zero, mul_zero, abs_zero]
    exact le_max_right _ _

private lemma tendsto_inner_integral
    {β : Type*} [MeasurableSpace β] {μ : Measure β}
    (m : Lp ℝ 2 μ)
    {g : ℕ → Lp ℝ 2 μ} {g_lim : Lp ℝ 2 μ}
    (h_tendsto : Tendsto (fun n => ‖g n - g_lim‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, (m : β → ℝ) a * (g n : β → ℝ) a ∂μ)
      atTop (𝓝 (∫ a, (m : β → ℝ) a * (g_lim : β → ℝ) a ∂μ)) := by
  classical
  have h_dist_tendsto : Tendsto (fun n => dist (g n) g_lim) atTop (𝓝 0) := by
    have h_eq : (fun n => dist (g n) g_lim) = (fun n => ‖g n - g_lim‖) := by
      funext n; rw [dist_eq_norm]
    rw [h_eq]; exact h_tendsto
  have h_g_tendsto : Tendsto g atTop (𝓝 g_lim) :=
    tendsto_iff_dist_tendsto_zero.mpr h_dist_tendsto
  have h_inner_eq : ∀ (f : Lp ℝ 2 μ),
      ∫ a, (m : β → ℝ) a * (f : β → ℝ) a ∂μ = ⟪m, f⟫_ℝ := by
    intro f
    rw [L2.inner_def (𝕜 := ℝ) m f]
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall (fun a => ?_)
    change (m : β → ℝ) a * (f : β → ℝ) a = @inner ℝ _ _ ((m : β → ℝ) a) ((f : β → ℝ) a)
    rw [show @inner ℝ _ _ ((m : β → ℝ) a) ((f : β → ℝ) a) =
        (f : β → ℝ) a * (m : β → ℝ) a from RCLike.inner_apply _ _]
    ring
  rw [h_inner_eq g_lim]
  have h_funeq : (fun n => ∫ a, (m : β → ℝ) a * (g n : β → ℝ) a ∂μ) =
      (fun n => ⟪m, g n⟫_ℝ) := funext (fun n => h_inner_eq (g n))
  rw [h_funeq]
  have h_pair_tendsto :
      Tendsto (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ => ⟪p.1, p.2⟫_ℝ)
        (𝓝 (m, g_lim)) (𝓝 ⟪m, g_lim⟫_ℝ) :=
    continuous_inner.tendsto (m, g_lim)
  have h_input_tendsto :
      Tendsto (fun n => (m, g n)) atTop (𝓝 (m, g_lim)) :=
    Filter.Tendsto.prodMk_nhds tendsto_const_nhds h_g_tendsto
  have h_comp := h_pair_tendsto.comp h_input_tendsto
  exact h_comp.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem laplacianDomain_variational_identity_smooth_case
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          chartPushedPartial (I := I) (M := M) g α i v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        ((pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        ψ y
      ∂(volume : Measure EuclN) :=
  smooth_variational_identity (I := I) (M := M) α v hψ hψ_cs hψ_support

end LaplacianDomainVariationalLimit
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/SmoothApproximation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/ArbitraryTest.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainVariationalLimitGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
theorem gradFun_smul_smooth_eq_pointwise
    (g : SmoothRiemannianMetric I M)
    {φ v : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (x : M) :
    gradFun (I := I) g (fun y : M => φ y * v y) x =
      φ x • gradFun (I := I) g v x + v x • gradFun (I := I) g φ x := by
  classical
  have hρ_md := hφ.mdifferentiable (by simp) x
  have hu_md := hv.mdifferentiable (by simp) x
  apply DifferentialGeometry.Geometry.Operator.metricFlatLinear_injective
    (I := I) g x
  ext w
  change g.inner x
      (gradFun (I := I) g (fun y : M => φ y * v y) x) w =
    g.inner x (φ x • gradFun (I := I) g v x + v x • gradFun (I := I) g φ x) w
  rw [inner_gradFun (I := I) g _ x w]
  have h_fun_eq : (fun y : M => φ y * v y) = φ * v := by funext y; rfl
  set d_φ : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) φ x with hd_φ_def
  set d_v : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) v x with hd_v_def
  have h_mfderiv_mul : mfderiv I 𝓘(ℝ, ℝ) (fun y : M => φ y * v y) x w =
      φ x * d_v w + v x * d_φ w := by
    rw [h_fun_eq]
    have h_φ_at : HasMFDerivAt I 𝓘(ℝ, ℝ) φ x d_φ := hρ_md.hasMFDerivAt
    have h_v_at : HasMFDerivAt I 𝓘(ℝ, ℝ) v x d_v := hu_md.hasMFDerivAt
    have hAt : HasMFDerivAt I 𝓘(ℝ, ℝ) (φ * v) x
        ((φ x • d_v + v x • d_φ : TangentSpace I x →L[ℝ] ℝ)) :=
      h_φ_at.mul h_v_at
    rw [hAt.mfderiv]
    change ((φ x • d_v + v x • d_φ : TangentSpace I x →L[ℝ] ℝ)) w =
        φ x * d_v w + v x * d_φ w
    rw [add_apply, smul_apply,
        smul_apply]
    simp [smul_eq_mul]
  rw [h_mfderiv_mul]
  symm
  have h_add : (g.inner x)
      (φ x • gradFun (I := I) g v x +
       v x • gradFun (I := I) g φ x) =
      (g.inner x) (φ x • gradFun (I := I) g v x) +
      (g.inner x) (v x • gradFun (I := I) g φ x) :=
    (g.inner x).map_add _ _
  change ((g.inner x)
      (φ x • gradFun (I := I) g v x +
       v x • gradFun (I := I) g φ x)) w =
    φ x * d_v w + v x * d_φ w
  rw [h_add]
  rw [show (((g.inner x) (φ x • gradFun (I := I) g v x)) +
      ((g.inner x) (v x • gradFun (I := I) g φ x))) w =
      ((g.inner x) (φ x • gradFun (I := I) g v x)) w +
      ((g.inner x) (v x • gradFun (I := I) g φ x)) w from rfl]
  rw [(g.inner x).map_smul, (g.inner x).map_smul]
  rw [show (φ x • (g.inner x) (gradFun (I := I) g v x)) w =
      φ x • ((g.inner x) (gradFun (I := I) g v x)) w from rfl]
  rw [show (v x • (g.inner x) (gradFun (I := I) g φ x)) w =
      v x • ((g.inner x) (gradFun (I := I) g φ x)) w from rfl]
  simp only [smul_eq_mul]
  rw [show ((g.inner x) (gradFun (I := I) g v x)) w = d_v w from by
    rw [hd_v_def]
    exact inner_gradFun (I := I) g v x w]
  rw [show ((g.inner x) (gradFun (I := I) g φ x)) w = d_φ w from by
    rw [hd_φ_def]
    exact inner_gradFun (I := I) g φ x w]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma grad_g_smul_smooth_section_eq
    (g : SmoothRiemannianMetric I M)
    {φ v : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) :
    (gradG (I := I) g
        (⟨φ * v, hφ.mul hv⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      smoothSmul (I := I) φ hφ
          (gradG (I := I) g (⟨v, hv⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) +
        smoothSmul (I := I) v hv
          (gradG (I := I) g (⟨φ, hφ⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
  let φvMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨φ * v, hφ.mul hv⟩
  let vMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v, hv⟩
  let φMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨φ, hφ⟩
  change (gradG (I := I) g φvMap :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
    smoothSmul (I := I) φ hφ
        (gradG (I := I) g vMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) +
      smoothSmul (I := I) v hv
        (gradG (I := I) g φMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  ext x
  rw [ContMDiffSection.coe_add]
  rw [grad_g_apply]
  change gradFun (I := I) g (fun y : M => φ y * v y) x =
    (smoothSmul (I := I) φ hφ
        (gradG (I := I) g vMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)) x +
      (smoothSmul (I := I) v hv
        (gradG (I := I) g φMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)) x
  rw [smoothSmul_apply, smoothSmul_apply]
  simp only [grad_g_apply]
  exact gradFun_smul_smooth_eq_pointwise (I := I) (M := M) g hφ hv x

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma tangentSectionAction_grad_g_eq_inner_grad
    (g : SmoothRiemannianMetric I M)
    {φ v : M → ℝ}
    (_hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (x : M) :
    tangentSectionAction (I := I)
        (gradG (I := I) g (⟨v, hv⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) φ x =
      g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v x) := by
  let vMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v, hv⟩
  change tangentSectionAction (I := I)
      (gradG (I := I) g vMap :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) φ x = _
  unfold tangentSectionAction
  rw [show ((gradG (I := I) g vMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        gradFun (I := I) g v x from
      grad_g_apply (I := I) g vMap x]
  exact (inner_gradFun (I := I) g φ x _).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [T2Space M] in
theorem Δ_g_smul_eq
    (g : SmoothRiemannianMetric I M)
    {φ v : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (x : M) :
    ΔG (I := I) g
        (⟨φ * v, hφ.mul hv⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) x =
      φ x * ΔG (I := I) g
        (⟨v, hv⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) x +
        2 * g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v x) +
        v x * ΔG (I := I) g
          (⟨φ, hφ⟩ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) x := by
  classical
  let φvMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨φ * v, hφ.mul hv⟩
  let vMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v, hv⟩
  let φMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨φ, hφ⟩
  change ΔG (I := I) g φvMap x =
    φ x * ΔG (I := I) g vMap x +
      2 * g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v x) +
      v x * ΔG (I := I) g φMap x
  rw [Δ_g_def]
  rw [grad_g_smul_smooth_section_eq (I := I) (M := M) g hφ hv]
  rw [divergence_g_add (I := I) g]
  rw [divergence_g_smoothSmul (I := I) g φ hφ _ x]
  rw [divergence_g_smoothSmul (I := I) g v hv _ x]
  rw [tangentSectionAction_grad_g_eq_inner_grad (I := I) (M := M) g hφ hv x]
  rw [tangentSectionAction_grad_g_eq_inner_grad (I := I) (M := M) g hv hφ x]
  rw [show divergenceG (I := I) g
          (gradG (I := I) g vMap) x =
        ΔG (I := I) g vMap x from
      (Δ_g_def (I := I) g vMap x).symm,
      show divergenceG (I := I) g
          (gradG (I := I) g φMap) x =
        ΔG (I := I) g φMap x from
      (Δ_g_def (I := I) g φMap x).symm]
  have h_symm : g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g φ x) =
      g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v x) :=
    g.symm x _ _
  rw [h_symm]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem pouScalar_oneSubLapClassical_pointwise_leibniz
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) (x : M) :
    (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun x =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          v.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
          (gradFun (I := I) g v.toFun x) -
        v.toFun x *
          ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x := by
  classical
  set ρα : M → ℝ := ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hρα_def
  set V : M → ℝ := v.toFun with hV_def
  have hρα_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρα :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have hV_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ V := v.smooth
  have h_pou_toFun :
      (pouScalar (I := I) (M := M) α v).toFun =
        fun y : M => ρα y * V y := rfl
  change (pouScalar (I := I) (M := M) α v).toFun x -
      ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
        (pouScalar (I := I) (M := M) α v).smooth⟩ x =
    ρα x * v.oneSubLapClassical.toFun x -
      2 * g.inner x (gradFun (I := I) g
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
        (gradFun (I := I) g v.toFun x) -
      v.toFun x *
        ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x
  have h_lap_eq : ΔG (I := I) g ⟨(pouScalar (I := I) (M := M) α v).toFun,
    (pouScalar (I := I) (M := M) α v).smooth⟩ x =
        ΔG (I := I) g ⟨ρα * V, hρα_smooth.mul hV_smooth⟩ x := rfl
  rw [h_lap_eq]
  rw [Δ_g_smul_eq (I := I) (M := M) g hρα_smooth hV_smooth x]
  rw [h_pou_toFun]
  change ρα x * V x -
      (ρα x * ΔG (I := I) g ⟨_, hV_smooth⟩ x +
        2 * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g V x) +
        V x * ΔG (I := I) g ⟨_, hρα_smooth⟩ x) =
    ρα x * (V x - ΔG (I := I) g ⟨v.toFun, v.smooth⟩ x) -
      2 * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g V x) -
      V x * ΔG (I := I) g ⟨_, hρα_smooth⟩ x
  have h_lap_v_eq :
      ΔG (I := I) g ⟨v.toFun, v.smooth⟩ x = ΔG (I := I) g ⟨_, hV_smooth⟩ x := rfl
  rw [h_lap_v_eq]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma fHLeibniz_smoothCase_coeFn_aeEq
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    ((leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)
          : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
        : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          v.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
          (gradFun (I := I) g v.toFun x) -
        v.toFun x *
          ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) := by
  classical
  rw [fHLeibniz_smoothToH1Compl (I := I) (M := M) g α v]
  set ρα : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α with hρα_def
  set ρα_fun : M → ℝ := (ρα : M → ℝ) with hρα_fun_def
  set Δρα : C^∞⟮I, M; ℝ⟯ := laplacianOfChartPOU (I := I) (M := M) g α
    with hΔρα_def
  have h_sub1 := MeasureTheory.Lp.coeFn_sub
      ((smoothMulLp (I := I) (M := M) g ρα
          (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)
        - (2 : ℝ) • gradInnerSmooth (I := I) (M := M) g ρα v))
      (smoothMulLp (I := I) (M := M) g Δρα
          (smoothToLp (I := I) (M := M) g v))
  have h_sub2 := MeasureTheory.Lp.coeFn_sub
      (smoothMulLp (I := I) (M := M) g ρα
        (smoothToLp (I := I) (M := M) g v.oneSubLapClassical))
      ((2 : ℝ) • gradInnerSmooth (I := I) (M := M) g ρα v)
  have h_mul1 := smoothMulLp_apply_coeFn (I := I) (M := M) g ρα
    (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)
  have h_mul2 := smoothMulLp_apply_coeFn (I := I) (M := M) g Δρα
    (smoothToLp (I := I) (M := M) g v)
  have h_smul := MeasureTheory.Lp.coeFn_smul (2 : ℝ)
    (gradInnerSmooth (I := I) (M := M) g ρα v)
  have h_grad := gradInnerSmooth_coeFn (I := I) (M := M) g ρα v
  have h_smoothToLp1 :
      ((smoothToLp (I := I) (M := M) g v.oneSubLapClassical
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp v.oneSubLapClassical.memLp_two
  have h_smoothToLp2 :
      ((smoothToLp (I := I) (M := M) g v
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  filter_upwards [h_sub1, h_sub2, h_mul1, h_mul2, h_smul, h_grad, h_smoothToLp1,
    h_smoothToLp2] with x hx1 hx2 hx_mul1 hx_mul2 hx_smul hx_grad hx_lp1 hx_lp2
  rw [hx1]
  change ((smoothMulLp (I := I) (M := M) g ρα
            (smoothToLp (I := I) (M := M) g v.oneSubLapClassical) -
          (2 : ℝ) • gradInnerSmooth (I := I) (M := M) g ρα v
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        ((smoothMulLp (I := I) (M := M) g Δρα
            (smoothToLp (I := I) (M := M) g v)
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x =
      ρα_fun x * v.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) -
        v.toFun x *
          ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x
  rw [hx2]
  change ((smoothMulLp (I := I) (M := M) g ρα
            (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        (((2 : ℝ) • gradInnerSmooth (I := I) (M := M) g ρα v
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        ((smoothMulLp (I := I) (M := M) g Δρα
            (smoothToLp (I := I) (M := M) g v)
         : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x =
      ρα_fun x * v.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) -
        v.toFun x *
          ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x
  rw [hx_mul1, hx_mul2, hx_smul]
  change ρα_fun x * ((smoothToLp (I := I) (M := M) g v.oneSubLapClassical
            : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x -
        ((2 : ℝ) • ((gradInnerSmooth (I := I) (M := M) g ρα v
            : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)) x -
        (Δρα : M → ℝ) x *
          ((smoothToLp (I := I) (M := M) g v
            : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x =
      ρα_fun x * v.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) -
        v.toFun x *
          ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x
  rw [show ((2 : ℝ) • ((gradInnerSmooth (I := I) (M := M) g ρα v
            : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)) x =
      (2 : ℝ) • ((gradInnerSmooth (I := I) (M := M) g ρα v
            : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x from rfl]
  rw [hx_grad, hx_lp1, hx_lp2]
  change ρα_fun x * v.oneSubLapClassical.toFun x -
        (2 : ℝ) • g.inner x (gradFun (I := I) g ρα x)
          (gradFun (I := I) g v.toFun x) -
        ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * v.toFun x =
      ρα_fun x * v.oneSubLapClassical.toFun x -
        2 * g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x) -
        v.toFun x *
          ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x
  rw [smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem pouScalar_oneSubLap_aeEq_fHLeibniz_smooth
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      ((leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)
          : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
        : M → ℝ) := by
  classical
  have h := fHLeibniz_smoothCase_coeFn_aeEq (I := I) (M := M) g α v
  have h_pointwise : ∀ x : M,
      (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun x =
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            v.oneSubLapClassical.toFun x -
          2 * g.inner x (gradFun (I := I) g
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
            (gradFun (I := I) g v.toFun x) -
          v.toFun x *
            ΔG (I := I) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x :=
    pouScalar_oneSubLapClassical_pointwise_leibniz (I := I) (M := M) g α v
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall h_pointwise) ?_
  exact h.symm

end LaplacianDomainVariationalLimitGeneral
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/ArbitraryTest.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/PulledIntegralContinuity.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPulledIntegralContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private def chartSourcePreimage (α : M) (θ : EuclN → ℝ) : Set M :=
  (fun y : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ''
    (tsupport θ)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartSourcePreimage_isCompact
    (α : M) {θ : EuclN → ℝ} (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    IsCompact (chartSourcePreimage (I := I) (M := M) α θ) := by
  classical
  unfold chartSourcePreimage
  exact (hθ_cs : IsCompact (tsupport θ)).image_of_continuousOn
    ((continuousOn_symm_toEuclideanSymm (I := I) (M := M) α).mono hθ_support)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartSourcePreimage_subset_chartSource
    (α : M) {θ : EuclN → ℝ}
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    chartSourcePreimage (I := I) (M := M) α θ ⊆ (chartAt H α).source := by
  classical
  unfold chartSourcePreimage
  intro x hx
  rcases hx with ⟨y, hy_support, hxy⟩
  rw [← hxy]
  exact symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α (hθ_support hy_support)

noncomputable def chartPulledIntegralWeight
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) : M → ℝ := by
  classical
  exact fun x : M =>
    if hx : x ∈ (chartAt H α).source then
      θ ((toEuclidean (E := E)) ((extChartAt I α) x)) / chartDensity g α x
    else 0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma chartPulledIntegralWeight_apply_of_mem
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartPulledIntegralWeight (I := I) (M := M) g α θ x =
      θ ((toEuclidean (E := E)) ((extChartAt I α) x)) / chartDensity g α x := by
  classical
  unfold chartPulledIntegralWeight
  exact dite_eq_left hx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPulledIntegralWeight_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) {x : M}
    (hx : x ∉ (chartAt H α).source) :
    chartPulledIntegralWeight (I := I) (M := M) g α θ x = 0 := by
  classical
  unfold chartPulledIntegralWeight
  exact dite_eq_right hx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPulledIntegralWeight_apply_zero_off_preimage
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ} {x : M}
    (hx_source : x ∈ (chartAt H α).source)
    (hx_off : x ∉ chartSourcePreimage (I := I) (M := M) α θ) :
    chartPulledIntegralWeight (I := I) (M := M) g α θ x = 0 := by
  classical
  rw [chartPulledIntegralWeight_apply_of_mem (I := I) (M := M) g α θ hx_source]
  have hTx_not_in : (toEuclidean (E := E)) ((extChartAt I α) x) ∉ tsupport θ := by
    intro h_in
    apply hx_off
    refine ⟨(toEuclidean (E := E)) ((extChartAt I α) x), h_in, ?_⟩
    change (extChartAt I α).symm
        ((toEuclidean (E := E)).symm ((toEuclidean (E := E))
          ((extChartAt I α) x))) = x
    have hsymm_inv : (toEuclidean (E := E)).symm ((toEuclidean (E := E))
        ((extChartAt I α) x)) = (extChartAt I α) x :=
      (toEuclidean (E := E)).symm_apply_apply _
    rw [hsymm_inv]
    have hxE : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact hx_source
    exact (extChartAt I α).left_inv hxE
  have hθ_zero : θ ((toEuclidean (E := E)) ((extChartAt I α) x)) = 0 :=
    image_eq_zero_of_notMem_tsupport hTx_not_in
  rw [hθ_zero, zero_div]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPulledIntegralWeight_support_subset
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) :
    Function.support (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
      chartSourcePreimage (I := I) (M := M) α θ := by
  classical
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hx_source : x ∈ (chartAt H α).source
  · by_contra hx_not
    have h_zero := chartPulledIntegralWeight_apply_zero_off_preimage
      (I := I) (M := M) g α (θ := θ) hx_source hx_not
    exact hx h_zero
  · have h_zero := chartPulledIntegralWeight_apply_of_notMem
      (I := I) (M := M) g α θ hx_source
    exact (hx h_zero).elim

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma chartPulledIntegralWeight_tsupport_subset
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ}
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
      chartSourcePreimage (I := I) (M := M) α θ := by
  classical
  refine closure_minimal
    (chartPulledIntegralWeight_support_subset (I := I) (M := M) g α θ) ?_
  exact (chartSourcePreimage_isCompact (I := I) (M := M) α hθ_cs hθ_support).isClosed

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma chartPulledIntegralWeight_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ}
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    HasCompactSupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) :=
  HasCompactSupport.of_support_subset_isCompact
    (chartSourcePreimage_isCompact (I := I) (M := M) α hθ_cs hθ_support)
    (chartPulledIntegralWeight_support_subset (I := I) (M := M) g α θ)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma chartPulledIntegralWeight_tsupport_subset_chartSource
    (g : SmoothRiemannianMetric I M) (α : M) {θ : EuclN → ℝ}
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
      (chartAt H α).source :=
  (chartPulledIntegralWeight_tsupport_subset (I := I) (M := M) g α
      hθ_cs hθ_support).trans
    (chartSourcePreimage_subset_chartSource (I := I) (M := M) α hθ_support)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chart_map_continuousOn (α : M) :
    ContinuousOn (fun x : M => (toEuclidean (E := E)) ((extChartAt I α) x))
      (chartAt H α).source := by
  have h_ext : ContinuousOn (extChartAt I α) (chartAt H α).source := by
    have h_source : (chartAt H α).source = (extChartAt I α).source :=
      (DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M) α).symm
    rw [h_source]; exact continuousOn_extChartAt α
  exact (toEuclidean (E := E)).continuous.continuousOn.comp h_ext (Set.mapsTo_univ _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPulledIntegralWeight_continuousOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) :
    ContinuousOn (chartPulledIntegralWeight (I := I) (M := M) g α θ)
      (chartAt H α).source := by
  classical
  have h_eq : EqOn (chartPulledIntegralWeight (I := I) (M := M) g α θ)
      (fun x : M => θ ((toEuclidean (E := E)) ((extChartAt I α) x)) /
        chartDensity g α x)
      (chartAt H α).source := by
    intro x hx
    exact chartPulledIntegralWeight_apply_of_mem (I := I) (M := M) g α θ hx
  refine ContinuousOn.congr ?_ h_eq
  have h_num_cont : ContinuousOn (fun x : M =>
      θ ((toEuclidean (E := E)) ((extChartAt I α) x))) (chartAt H α).source :=
    hθ_cont.continuousOn.comp (chart_map_continuousOn (I := I) (M := M) α)
      (Set.mapsTo_univ _ _)
  have h_dens_cont : ContinuousOn (chartDensity g α) (chartAt H α).source := by
    rw [show (chartAt H α).source =
        (trivializationAt E (TangentSpace I) α).baseSet from
      (DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
        (I := I) (M := M) α).symm]
    exact DifferentialGeometry.Integral.Measure.chartDensity_continuousOn
      (I := I) (M := M) g α
  have h_dens_ne_zero : ∀ x ∈ (chartAt H α).source, chartDensity g α x ≠ 0 := by
    intro x hx
    have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
        (I := I) (M := M)]
      exact hx
    exact (DifferentialGeometry.Integral.Measure.chartDensity_pos
      (I := I) g α hx_base).ne'
  exact h_num_cont.div h_dens_cont h_dens_ne_zero

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
lemma chartPulledIntegralWeight_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (chartPulledIntegralWeight (I := I) (M := M) g α θ) := by
  classical
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx_in : x ∈ (chartAt H α).source
  · have h_open : IsOpen ((chartAt H α).source) := (chartAt H α).open_source
    have h_contOn := chartPulledIntegralWeight_continuousOn_chartSource
      (I := I) (M := M) g α (θ := θ) hθ_cont
    exact h_contOn.continuousAt (h_open.mem_nhds hx_in)
  · have h_support_sub : tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) ⊆
        (chartAt H α).source :=
      chartPulledIntegralWeight_tsupport_subset_chartSource
        (I := I) (M := M) g α hθ_cs hθ_support
    have hx_not_support : x ∉ tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ) :=
      fun h_in => hx_in (h_support_sub h_in)
    have h_compl_open : IsOpen
        (tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    have h_zero : EqOn (chartPulledIntegralWeight (I := I) (M := M) g α θ)
        (fun _ => (0 : ℝ))
        (tsupport (chartPulledIntegralWeight (I := I) (M := M) g α θ))ᶜ := by
      intro y hy
      have hy_off : y ∉ Function.support
          (chartPulledIntegralWeight (I := I) (M := M) g α θ) := by
        intro h_support
        exact hy (subset_tsupport _ h_support)
      exact Function.notMem_support.mp hy_off
    have h_ev : (chartPulledIntegralWeight (I := I) (M := M) g α θ) =ᶠ[𝓝 x]
        (fun _ : M => (0 : ℝ)) := by
      filter_upwards [h_compl_open.mem_nhds hx_not_support] with y hy
      exact h_zero hy
    refine ContinuousAt.congr ?_ h_ev.symm
    exact continuousAt_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPulledIntegralWeight_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (chartPulledIntegralWeight (I := I) (M := M) g α θ) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (chartPulledIntegralWeight_continuous (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def chartPulledIntegralWeightLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (chartPulledIntegralWeight_memLp (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support).toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma weight_smul_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : M → ℝ} (hv_cont : Continuous v) :
    Continuous (fun x : M => chartPulledIntegralWeight (I := I) (M := M) g α θ x *
      v x) :=
  (chartPulledIntegralWeight_continuous (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support).mul hv_cont

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma weight_smul_tsupport_subset_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : M → ℝ) :
    tsupport (fun x : M => chartPulledIntegralWeight (I := I) (M := M) g α θ x *
      v x) ⊆ (chartAt H α).source := by
  classical
  have h_support_sub : Function.support
      (fun x : M => chartPulledIntegralWeight (I := I) (M := M) g α θ x *
        v x) ⊆
      Function.support (chartPulledIntegralWeight (I := I) (M := M) g α θ) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra h_w
    apply hx
    have h_w_zero : chartPulledIntegralWeight (I := I) (M := M) g α θ x = 0 :=
      Function.notMem_support.mp h_w
    rw [h_w_zero, zero_mul]
  refine (closure_mono h_support_sub).trans ?_
  exact chartPulledIntegralWeight_tsupport_subset_chartSource
    (I := I) (M := M) g α hθ_cs hθ_support

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma density_mul_weight_eq_theta
    (g : SmoothRiemannianMetric I M) (α : M) (θ : EuclN → ℝ) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartDensity g α x * chartPulledIntegralWeight (I := I) (M := M) g α θ x =
      θ ((toEuclidean (E := E)) ((extChartAt I α) x)) := by
  classical
  rw [chartPulledIntegralWeight_apply_of_mem (I := I) (M := M) g α θ hx]
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
      (I := I) (M := M)]
    exact hx
  have h_dens_pos : 0 < chartDensity g α x :=
    DifferentialGeometry.Integral.Measure.chartDensity_pos (I := I) g α hx_base
  field_simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma integral_weight_smul_eq_chartPulled
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : M → ℝ} (hv_cont : Continuous v) :
    ∫ x, chartPulledIntegralWeight (I := I) (M := M) g α θ x * v x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        v ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * θ y
        ∂(volume : Measure EuclN) := by
  classical
  set f : M → ℝ := fun x : M =>
    chartPulledIntegralWeight (I := I) (M := M) g α θ x * v x with hf_def
  have hf_cont : Continuous f :=
    weight_smul_continuous (I := I) (M := M) g α hθ_cont hθ_cs hθ_support hv_cont
  have hf_support : tsupport f ⊆ (chartAt H α).source :=
    weight_smul_tsupport_subset_chartSource (I := I) (M := M) g α hθ_cs hθ_support v
  have h_main := integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    (I := I) (M := M) g α (f := f) hf_cont hf_support
  rw [h_main]
  rw [DifferentialGeometry.Integral.Measure.map_toEuclidean_modelHaar_eq_volume]
  refine MeasureTheory.setIntegral_congr_fun
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet ?_
  intro y hy
  have hy_source : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have h_density_eq : densityOnEuclid (I := I) g α y =
      chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have h_inv1 : (extChartAt I α) ((extChartAt I α).symm
      ((toEuclidean (E := E)).symm y)) = (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  have h_inv2 : (toEuclidean (E := E)) ((toEuclidean (E := E)).symm y) = y :=
    (toEuclidean (E := E)).apply_symm_apply y
  have h_pw := density_mul_weight_eq_theta (I := I) (M := M) g α θ hy_source
  have h_pw' : chartDensity g α ((extChartAt I α).symm
      ((toEuclidean (E := E)).symm y)) *
      chartPulledIntegralWeight (I := I) (M := M) g α θ
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = θ y := by
    rw [h_pw]
    rw [h_inv1, h_inv2]
  change densityOnEuclid (I := I) g α y *
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
    v ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * θ y
  rw [h_density_eq]
  rw [hf_def]
  rw [show chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
      (chartPulledIntegralWeight (I := I) (M := M) g α θ
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        v ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      (chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        chartPulledIntegralWeight (I := I) (M := M) g α θ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        v ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) from by ring]
  rw [h_pw']
  ring

noncomputable def chartPulledIntegralCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ :=
  (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ)
    (chartPulledIntegralWeightLp (I := I) (M := M) g α hθ_cont hθ_cs hθ_support)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledIntegralCLM_norm_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support‖ ≤ C := by
  refine ⟨‖chartPulledIntegralWeightLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support‖, norm_nonneg _, ?_⟩
  unfold chartPulledIntegralCLM
  exact le_of_eq (innerSL_apply_norm (𝕜 := ℝ)
    (chartPulledIntegralWeightLp (I := I) (M := M) g α hθ_cont hθ_cs hθ_support))

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_smoothToLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g v) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          θ y ∂(volume : Measure EuclN) := by
  classical
  unfold chartPulledIntegralCLM
  rw [innerSL_apply_apply]
  rw [L2.inner_def
    (chartPulledIntegralWeightLp (I := I) (M := M) g α hθ_cont hθ_cs hθ_support)
    (smoothToLp (I := I) (M := M) g v)]
  have hae_w : (chartPulledIntegralWeightLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support : Lp ℝ 2 _) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      chartPulledIntegralWeight (I := I) (M := M) g α θ :=
    MemLp.coeFn_toLp (chartPulledIntegralWeight_memLp
      (I := I) (M := M) g α hθ_cont hθ_cs hθ_support)
  have hae_v : (smoothToLp (I := I) (M := M) g v : Lp ℝ 2 _) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  have h_int_eq : ∫ a, @inner ℝ _ _
        ((chartPulledIntegralWeightLp (I := I) (M := M) g α
          hθ_cont hθ_cs hθ_support : Lp ℝ 2 _) a)
        ((smoothToLp (I := I) (M := M) g v : Lp ℝ 2 _) a)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ a, chartPulledIntegralWeight (I := I) (M := M) g α θ a * v.toFun a
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae_w, hae_v] with a hwa hva
    rw [hwa, hva]
    rw [show @inner ℝ _ _ (chartPulledIntegralWeight (I := I) (M := M) g α θ a)
          (v.toFun a) =
        v.toFun a * chartPulledIntegralWeight (I := I) (M := M) g α θ a from
      RCLike.inner_apply _ _]
    ring
  rw [h_int_eq]
  exact integral_weight_smul_eq_chartPulled (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support v.smooth.continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledIntegralCLM_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support) :=
  (chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support).continuous

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chartPulledIntegralCLM_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {F : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {F_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto F atTop (𝓝 F_lim)) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support (F n)) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support F_lim)) :=
  ((chartPulledIntegralCLM_continuous (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support).tendsto _).comp h_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_tendsto_of_smoothToLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    {F_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto (fun n => smoothToLp (I := I) (M := M) g (v n))
      atTop (𝓝 F_lim)) :
    Tendsto (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (v n).toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          θ y ∂(volume : Measure EuclN)) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support F_lim)) := by
  have h_smooth_formula : (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (v n).toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          θ y ∂(volume : Measure EuclN)) =
      (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
          hθ_cont hθ_cs hθ_support (smoothToLp (I := I) (M := M) g (v n))) := by
    funext n
    exact (chartPulledIntegralCLM_smoothToLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support (v n)).symm
  rw [h_smooth_formula]
  exact chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support h_tendsto

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    smoothToLp (I := I) (M := M) g
        (pouScalar (I := I) (M := M) α v).oneSubLapClassical =
      leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g v)
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) := by
  classical
  apply MeasureTheory.Lp.ext
  have h_lhs_aeeq : (smoothToLp (I := I) (M := M) g
      (pouScalar (I := I) (M := M) α v).oneSubLapClassical : Lp ℝ 2 _) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp (pouScalar (I := I) (M := M) α v).oneSubLapClassical.memLp_two
  have h_rhs_aeeq : (pouScalar (I := I) (M := M) α v).oneSubLapClassical.toFun =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      ((leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)
          : Lp ℝ 2 _) : M → ℝ) :=
    pouScalar_oneSubLap_aeEq_fHLeibniz_smooth (I := I) (M := M) g α v
  exact h_lhs_aeeq.trans h_rhs_aeeq

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_pouScalar_oneSubLap_eq_fHLeibniz_smooth
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α v).oneSubLapClassical) =
      chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g v)
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)) := by
  rw [smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz (I := I) (M := M) g α v]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_RHS_tendsto_of_fHLeibniz_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    (h_fHLeibniz_tendsto :
      Tendsto (fun n => leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))
        atTop (𝓝 (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  classical
  have h_eq_n : ∀ n,
      smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical =
      leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g (v n))
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)) :=
    fun n => smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz
      (I := I) (M := M) g α (v n)
  have h_funeq : (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support
      (smoothToLp (I := I) (M := M) g
        (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical)) =
    fun n => chartPulledIntegralCLM (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support
      (leibnizCompensatedSource (I := I) (M := M) g α
        (smoothToH1Compl (I := I) (M := M) g (v n))
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n))) := by
    funext n
    rw [h_eq_n n]
  rw [h_funeq]
  exact chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
    hθ_cont hθ_cs hθ_support h_fHLeibniz_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_integral_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    (h_fHLeibniz_tendsto :
      Tendsto (fun n => leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))
        atTop (𝓝 (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) :
    Tendsto (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (θ := fun y => densityOnEuclid (I := I) g α y * ψ y)
        (by
          refine continuous_iff_continuousAt.mpr fun y => ?_
          by_cases hy : y ∈ tsupport ψ
          · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
            have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
              Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
            have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
              ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
                (hOpen.mem_nhds hy_T)
            exact h_dens.mul hψ.continuous.continuousAt
          · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
            have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
                (fun _ => (0 : ℝ)) := by
              filter_upwards [h_compl_open.mem_nhds hy] with z hz
              have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
              rw [hψ_z, mul_zero]
            refine ContinuousAt.congr ?_ h_ev.symm
            exact continuousAt_const)
        (by
          refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
          have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [hψ_y, mul_zero])
        (by
          refine subset_trans (closure_mono ?_) hψ_support
          intro y hy
          rw [Function.mem_support] at hy
          by_contra hyψ
          apply hy
          have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
          rw [hψ_y, mul_zero])
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  classical
  set θ : EuclN → ℝ := fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y with hθ_def
  have hθ_cont : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport ψ
    · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
      have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
        ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
          (hOpen.mem_nhds hy_T)
      exact h_dens.mul hψ.continuous.continuousAt
    · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
      have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [h_compl_open.mem_nhds hy] with z hz
        have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hψ_z, mul_zero]
      refine ContinuousAt.congr ?_ h_ev.symm
      exact continuousAt_const
  have hθ_cs : HasCompactSupport θ :=
    HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => by
      have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      change densityOnEuclid (I := I) g α y * ψ y = 0
      rw [hψ_y, mul_zero])
  have hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α := by
    refine subset_trans (closure_mono ?_) hψ_support
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyψ
    apply hy
    have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
    change densityOnEuclid (I := I) g α y * ψ y = 0
    rw [hψ_y, mul_zero]
  have h_eq_smooth : ∀ n,
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN) =
      chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical) := by
    intro n
    rw [chartPulledIntegralCLM_smoothToLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support
      (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical]
    refine MeasureTheory.setIntegral_congr_fun
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α).measurableSet ?_
    intro y _hy
    change densityOnEuclid (I := I) g α y *
        ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        ψ y =
      ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
        (densityOnEuclid (I := I) g α y * ψ y)
    ring
  rw [show (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN)) =
        (fun n => chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
          (smoothToLp (I := I) (M := M) g
            (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical)) from
      funext h_eq_smooth]
  exact chartPulledIntegralCLM_RHS_tendsto_of_fHLeibniz_tendsto
    (I := I) (M := M) g α u_h hu_h hθ_cont hθ_cs hθ_support h_fHLeibniz_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomain_variational_identity_partial
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl g) (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {v : ℕ → SmoothScalar g}
    (h_fHLeibniz_tendsto :
      Tendsto (fun n => leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))
        atTop (𝓝 (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) :
    Tendsto (fun n => ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (θ := fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y)
        (by
          refine continuous_iff_continuousAt.mpr fun y => ?_
          by_cases hy : y ∈ tsupport ψ
          · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
            have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
              Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
            have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
              ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
                (hOpen.mem_nhds hy_T)
            exact h_dens.mul hψ.continuous.continuousAt
          · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
            have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
                (fun _ => (0 : ℝ)) := by
              filter_upwards [h_compl_open.mem_nhds hy] with z hz
              have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
              rw [hψ_z, mul_zero]
            refine ContinuousAt.congr ?_ h_ev.symm
            exact continuousAt_const)
        (by
          refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
          have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
          rw [hψ_y, mul_zero])
        (by
          refine subset_trans (closure_mono ?_) hψ_support
          intro y hy
          rw [Function.mem_support] at hy
          by_contra hyψ
          apply hy
          have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
          rw [hψ_y, mul_zero])
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  exact rhs_integral_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (I := I) (M := M) g α u_h hu_h hψ hψ_cs hψ_support h_fHLeibniz_tendsto

end ChartPulledIntegralContinuity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/PulledIntegralContinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/Identity.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainVariationalIdentity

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
open DifferentialGeometry.Analysis.Laplacian.ChartPulledIntegralContinuity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
lemma densityPsi_cont
    {g : SmoothRiemannianMetric I M} {α : M}
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y) := by
  classical
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ tsupport ψ
  · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
    have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
      Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
    have h_dens : ContinuousAt (densityOnEuclid (I := I) g α) y :=
      ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).continuousAt
        (hOpen.mem_nhds hy_T)
    exact h_dens.mul hψ.continuous.continuousAt
  · have h_compl_open : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport _).isOpen_compl
    have h_ev : (fun y => densityOnEuclid (I := I) g α y * ψ y) =ᶠ[𝓝 y]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [h_compl_open.mem_nhds hy] with z hz
      have hψ_z : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [hψ_z, mul_zero]
    refine ContinuousAt.congr ?_ h_ev.symm
    exact continuousAt_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma densityPsi_cs
    {g : SmoothRiemannianMetric I M} {α : M}
    {ψ : EuclN → ℝ} (hψ_cs : HasCompactSupport ψ) :
    HasCompactSupport (fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y) := by
  refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
  have hψ_y : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
  change densityOnEuclid (I := I) g α y * ψ y = 0
  rw [hψ_y, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma densityPsi_support
    {g : SmoothRiemannianMetric I M} {α : M}
    {ψ : EuclN → ℝ}
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  refine subset_trans (closure_mono ?_) hψ_support
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyψ
  apply hy
  have hψ_y : ψ y = 0 := Function.notMem_support.mp hyψ
  change densityOnEuclid (I := I) g α y * ψ y = 0
  rw [hψ_y, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothToLp_tendsto_H1ComplToLp_of_h1_tendsto
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl g} {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n => smoothToLp (I := I) (M := M) g (v n)) atTop
      (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) := by
  classical
  have h_compose : Tendsto (fun n => H1ComplToLp (I := I) (M := M) g
      (smoothToH1Compl (I := I) (M := M) g (v n))) atTop
      (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) :=
    ((H1ComplToLp (I := I) (M := M) g).continuous.tendsto _).comp h_tendsto
  have h_eq : (fun n => H1ComplToLp (I := I) (M := M) g
      (smoothToH1Compl (I := I) (M := M) g (v n))) =
      (fun n => smoothToLp (I := I) (M := M) g (v n)) := by
    funext n
    exact H1ComplToLp_smoothToH1Compl (I := I) (M := M) g (v n)
  rw [← h_eq]; exact h_compose

private noncomputable def gradInnerSmoothScalar
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) : SmoothScalar g where
  toFun := fun x : M => g.inner x (gradFun (I := I) g ρα x)
    (gradFun (I := I) g v.toFun x)
  smooth := by
    let vMap : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v.toFun, v.smooth⟩
    have h := contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g
      (gradG (I := I) g ρα) (gradG (I := I) g vMap)
    refine h.congr (fun x => ?_)
    change g.inner x ((gradG (I := I) g ρα :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g vMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      g.inner x (gradFun (I := I) g ρα x) (gradFun (I := I) g v.toFun x)
    rw [grad_g_apply, grad_g_apply]
    rfl

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma gradInnerSmoothScalar_toFun
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    (gradInnerSmoothScalar (I := I) (M := M) g ρα v).toFun =
      fun x : M => g.inner x (gradFun (I := I) g ρα x)
        (gradFun (I := I) g v.toFun x) := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma gradInnerSmooth_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerSmooth (I := I) (M := M) g ρα v =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothScalar (I := I) (M := M) g ρα v) := by
  classical
  apply MeasureTheory.Lp.ext
  have h_grad := gradInnerSmooth_coeFn (I := I) (M := M) g ρα v
  have h_lp_h : ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothScalar (I := I) (M := M) g ρα v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (gradInnerSmoothScalar (I := I) (M := M) g ρα v).toFun :=
    MemLp.coeFn_toLp (gradInnerSmoothScalar (I := I) (M := M) g ρα v).memLp_two
  filter_upwards [h_grad, h_lp_h] with x hx_grad hx_lp_h
  rw [hx_grad, hx_lp_h]
  rfl

private noncomputable def rhoOneSubLapSmoothScalar
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x : M => (ρα : M → ℝ) x * v.oneSubLapClassical.toFun x
  smooth := ρα.contMDiff.mul v.oneSubLapClassical.smooth

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulLp_oneSubLap_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (ρα : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulLp (I := I) (M := M) g ρα
        (smoothToLp (I := I) (M := M) g v.oneSubLapClassical) =
      smoothToLp (I := I) (M := M) g
        (rhoOneSubLapSmoothScalar (I := I) (M := M) g ρα v) := by
  classical
  apply MeasureTheory.Lp.ext
  have h_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g ρα
    (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)
  have h_lp1 : ((smoothToLp (I := I) (M := M) g v.oneSubLapClassical
        : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp v.oneSubLapClassical.memLp_two
  have h_lp_h : ((smoothToLp (I := I) (M := M) g
        (rhoOneSubLapSmoothScalar (I := I) (M := M) g ρα v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (rhoOneSubLapSmoothScalar (I := I) (M := M) g ρα v).toFun :=
    MemLp.coeFn_toLp (rhoOneSubLapSmoothScalar (I := I) (M := M) g ρα v).memLp_two
  refine h_mul.trans ?_
  filter_upwards [h_lp1, h_lp_h] with x hx_lp1 hx_lp_h
  change (ρα : M → ℝ) x * ((smoothToLp (I := I) (M := M) g v.oneSubLapClassical
        : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x =
    ((smoothToLp (I := I) (M := M) g
        (rhoOneSubLapSmoothScalar (I := I) (M := M) g ρα v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
  rw [hx_lp1, hx_lp_h]
  rfl

private noncomputable def laplacianRhoMulSmoothScalar
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x : M =>
    (laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x * v.toFun x
  smooth :=
    (laplacianOfChartPOU (I := I) (M := M) g α).contMDiff.mul v.smooth

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulLp_laplacianRho_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    smoothMulLp (I := I) (M := M) g (laplacianOfChartPOU (I := I) (M := M) g α)
        (smoothToLp (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (laplacianRhoMulSmoothScalar (I := I) (M := M) g α v) := by
  classical
  apply MeasureTheory.Lp.ext
  have h_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g
    (laplacianOfChartPOU (I := I) (M := M) g α)
    (smoothToLp (I := I) (M := M) g v)
  have h_lp1 : ((smoothToLp (I := I) (M := M) g v
        : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  have h_lp_h : ((smoothToLp (I := I) (M := M) g
        (laplacianRhoMulSmoothScalar (I := I) (M := M) g α v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (laplacianRhoMulSmoothScalar (I := I) (M := M) g α v).toFun :=
    MemLp.coeFn_toLp (laplacianRhoMulSmoothScalar (I := I) (M := M) g α v).memLp_two
  refine h_mul.trans ?_
  filter_upwards [h_lp1, h_lp_h] with x hx_lp1 hx_lp_h
  change (laplacianOfChartPOU (I := I) (M := M) g α : M → ℝ) x *
      ((smoothToLp (I := I) (M := M) g v
        : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x =
    ((smoothToLp (I := I) (M := M) g
        (laplacianRhoMulSmoothScalar (I := I) (M := M) g α v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
  rw [hx_lp1, hx_lp_h]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPulledIntegralCLM_gradInnerSmooth_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g}
    {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (gradInnerSmooth (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n))) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (gradInnerCLM (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h))) := by
  classical
  have h_eq_n : ∀ n,
      gradInnerSmooth (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n) =
        gradInnerCLM (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToH1Compl (I := I) (M := M) g (v n)) :=
    fun n => (gradInnerCLM_smoothToH1Compl (I := I) (M := M) g _ (v n)).symm
  have h_funeq : (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (gradInnerSmooth (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n))) =
      (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (gradInnerCLM (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToH1Compl (I := I) (M := M) g (v n)))) := by
    funext n; rw [h_eq_n n]
  rw [h_funeq]
  exact chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
    (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
    (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
    (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
    (((gradInnerCLM (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)).continuous.tendsto _).comp h_tendsto)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPulledIntegralCLM_smoothMulLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g}
    {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (smoothToLp (I := I) (M := M) g (v n)))) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (H1ComplToLp (I := I) (M := M) g u_h)))) := by
  classical
  have h_lp_tendsto : Tendsto (fun n => smoothToLp (I := I) (M := M) g (v n))
      atTop (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) :=
    smoothToLp_tendsto_H1ComplToLp_of_h1_tendsto (I := I) (M := M) g h_tendsto
  have h_smoothMul_tendsto : Tendsto (fun n =>
      smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (smoothToLp (I := I) (M := M) g (v n))) atTop
      (𝓝 (smoothMulLp (I := I) (M := M) g
        (laplacianOfChartPOU (I := I) (M := M) g α)
        (H1ComplToLp (I := I) (M := M) g u_h))) :=
    ((smoothMulLp (I := I) (M := M) g
        (laplacianOfChartPOU (I := I) (M := M) g α)).continuous.tendsto _).comp
      h_lp_tendsto
  exact chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
    (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
    (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
    (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
    h_smoothMul_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPulledIntegralCLM_smoothToLp_eq_lpInner
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ} (hθ_cont : Continuous θ) (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (h_smooth : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
        (smoothToLp (I := I) (M := M) g h_smooth) =
      ⟪chartPulledIntegralWeightLp (I := I) (M := M) g α hθ_cont hθ_cs hθ_support,
        smoothToLp (I := I) (M := M) g h_smooth⟫_ℝ := by
  unfold chartPulledIntegralCLM
  rw [innerSL_apply_apply]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPulledIntegralCLM_smoothMulLp_oneSubLap_eq_lpInner
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToLp (I := I) (M := M) g v.oneSubLapClassical)) =
      ⟪chartPulledIntegralWeightLp (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support),
        smoothToLp (I := I) (M := M) g
          (rhoOneSubLapSmoothScalar (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) v)⟫_ℝ := by
  rw [smoothMulLp_oneSubLap_eq_smoothToLp]
  exact chartPulledIntegralCLM_smoothToLp_eq_lpInner (I := I) (M := M) g α
    (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
    (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
    (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
    (rhoOneSubLapSmoothScalar (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) v)

omit [NeZero (Module.finrank ℝ E)] in
private lemma h1Inner_smoothToH1Compl_eq_lpInner_oneSubLap_of_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (w : SmoothScalar g) :
    ⟪u_h, smoothToH1Compl (I := I) (M := M) g w⟫_ℝ =
      ⟪smoothToLp (I := I) (M := M) g w,
        H1ComplToLp (I := I) (M := M) g u_h -
          laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩⟫_ℝ := by
  classical
  set f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_h⟩
  have h_u_eq : (⟨u_h, hu_h⟩ : laplacianDomain (I := I) (M := M) g).val =
      resolvent (I := I) (M := M) g f :=
    (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g ⟨u_h, hu_h⟩).symm
  have h_res := resolvent_inner_eq_lpFunctional (I := I) (M := M) g f
    (smoothToH1Compl (I := I) (M := M) g w)
  have h_subst : ⟪u_h, smoothToH1Compl (I := I) (M := M) g w⟫_ℝ =
      ⟪resolvent (I := I) (M := M) g f,
        smoothToH1Compl (I := I) (M := M) g w⟫_ℝ := by
    rw [show u_h = (⟨u_h, hu_h⟩ : laplacianDomain (I := I) (M := M) g).val from rfl,
      h_u_eq]
  rw [h_subst, h_res]
  rw [H1ComplToLp_smoothToH1Compl]
  have h_f_eq : f = H1ComplToLp (I := I) (M := M) g u_h -
      laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩ := by
    have h_lap_apply :=
      laplacianOp_apply (I := I) (M := M) g ⟨u_h, hu_h⟩
    rw [h_lap_apply]
    abel
  rw [← h_f_eq]

private noncomputable def rhoChartWeightSmoothScalarOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ}
    (_hθ_cont : Continuous θ)
    (hθ_contDiffOn : ContDiffOn ℝ ∞ θ (chartTargetEuclid (I := I) (M := M) α))
    (_hθ_cs : HasCompactSupport θ)
    (_hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    SmoothScalar g where
  toFun := fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
      chartPulledIntegralWeight (I := I) (M := M) g α θ x
  smooth := by
    classical
    intro x
    set ρα_smooth : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α
    set ρα : M → ℝ := (ρα_smooth : M → ℝ)
    have hρα_subord :
        tsupport (fun y : M => (ρα_smooth : M → ℝ) y) ⊆ (chartAt H α).source :=
      DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
    by_cases hxsrc : x ∈ (chartAt H α).source
    · have h_open : IsOpen ((chartAt H α).source) := (chartAt H α).open_source
      have h_nhds : (chartAt H α).source ∈ 𝓝 x := h_open.mem_nhds hxsrc
      have h_eq_evt : (fun y : M => ρα y *
          chartPulledIntegralWeight (I := I) (M := M) g α θ y) =ᶠ[𝓝 x]
          fun y : M => ρα y *
            (θ ((toEuclidean (E := E)) ((extChartAt I α) y)) /
              chartDensity g α y) := by
        filter_upwards [h_nhds] with y hy
        rw [chartPulledIntegralWeight_apply_of_mem
          (I := I) (M := M) g α θ hy]
      refine (ContMDiffAt.congr_of_eventuallyEq ?_ h_eq_evt)
      have hρα_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρα x := ρα_smooth.contMDiff x
      have h_ext_on : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α)
          (chartAt H α).source :=
        contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)
      have h_eucl_contDiff : ContDiff ℝ (⊤ : ℕ∞)
          ((toEuclidean : E ≃L[ℝ] EuclN) : E → EuclN) :=
        (toEuclidean : E ≃L[ℝ] EuclN).contDiff
      have h_eucl_contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclN) ∞
          ((toEuclidean : E ≃L[ℝ] EuclN) : E → EuclN) :=
        (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mpr h_eucl_contDiff
      have h_extChart_at : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) x :=
        (h_ext_on x hxsrc).contMDiffAt (h_open.mem_nhds hxsrc)
      have h_chartMap_contMDiffAt :
          ContMDiffAt I 𝓘(ℝ, EuclN) ∞
            (fun y : M => (toEuclidean (E := E)) ((extChartAt I α) y)) x :=
        h_eucl_contMDiff.contMDiffAt.comp x h_extChart_at
      have hxtarget : (toEuclidean (E := E)) ((extChartAt I α) x) ∈
          chartTargetEuclid (I := I) (M := M) α := by
        refine ⟨(extChartAt I α) x, ?_, rfl⟩
        have hxE : x ∈ (extChartAt I α).source := by
          rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
            (I := I) (M := M)]
          exact hxsrc
        exact (extChartAt I α).map_source hxE
      have h_target_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
        Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
      have hθ_mdOn : ContMDiffOn 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞ θ
          (chartTargetEuclid (I := I) (M := M) α) :=
        (contMDiffOn_iff_contDiffOn).mpr hθ_contDiffOn
      have hθ_at : ContMDiffAt 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞ θ
          ((toEuclidean (E := E)) ((extChartAt I α) x)) :=
        (hθ_mdOn _ hxtarget).contMDiffAt (h_target_open.mem_nhds hxtarget)
      have h_theta_comp_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun y : M => θ ((toEuclidean (E := E)) ((extChartAt I α) y))) x :=
        hθ_at.comp x h_chartMap_contMDiffAt
      have h_dens_contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartDensity g α)
          (chartAt H α).source := by
        rw [show (chartAt H α).source =
            (trivializationAt E (TangentSpace I) α).baseSet from
          (DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
            (I := I) (M := M) α).symm]
        exact DifferentialGeometry.Integral.Measure.chartDensity_contMDiffOn
          (I := I) g α
      have h_dens_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (chartDensity g α) x :=
        (h_dens_contMDiffOn x hxsrc).contMDiffAt (h_open.mem_nhds hxsrc)
      have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
          (I := I) (M := M)]
        exact hxsrc
      have h_dens_pos : 0 < chartDensity g α x :=
        DifferentialGeometry.Integral.Measure.chartDensity_pos (I := I) g α hxbase
      have h_dens_ne_zero : chartDensity g α x ≠ 0 := h_dens_pos.ne'
      exact hρα_at.mul (h_theta_comp_at.div₀ h_dens_at h_dens_ne_zero)
    · have hx_off : x ∉ tsupport (fun y : M => ρα y) := fun h => hxsrc (hρα_subord h)
      have h_compl_open : IsOpen ((tsupport (fun y : M => ρα y))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl
      have h_eq_evt : (fun y : M => ρα y *
          chartPulledIntegralWeight (I := I) (M := M) g α θ y) =ᶠ[𝓝 x]
          (fun _ : M => (0 : ℝ)) := by
        filter_upwards [h_compl_open.mem_nhds hx_off] with y hy_off
        have hρα_zero : ρα y = 0 := image_eq_zero_of_notMem_tsupport hy_off
        rw [hρα_zero, zero_mul]
      refine (ContMDiffAt.congr_of_eventuallyEq ?_ h_eq_evt)
      exact contMDiffAt_const

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma rhoChartWeightSmoothScalarOn_toFun
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ}
    (hθ_cont : Continuous θ)
    (hθ_contDiffOn : ContDiffOn ℝ ∞ θ (chartTargetEuclid (I := I) (M := M) α))
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (rhoChartWeightSmoothScalarOn (I := I) (M := M) g α
        hθ_cont hθ_contDiffOn hθ_cs hθ_support).toFun =
      fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        chartPulledIntegralWeight (I := I) (M := M) g α θ x := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulLp_chartWeight_eq_smoothToLp_rhoWeightOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {θ : EuclN → ℝ}
    (hθ_cont : Continuous θ)
    (hθ_contDiffOn : ContDiffOn ℝ ∞ θ (chartTargetEuclid (I := I) (M := M) α))
    (hθ_cs : HasCompactSupport θ)
    (hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (chartPulledIntegralWeightLp (I := I) (M := M) g α
          hθ_cont hθ_cs hθ_support) =
      smoothToLp (I := I) (M := M) g
        (rhoChartWeightSmoothScalarOn (I := I) (M := M) g α
          hθ_cont hθ_contDiffOn hθ_cs hθ_support) := by
  classical
  apply MeasureTheory.Lp.ext
  have h_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
    (chartPulledIntegralWeightLp (I := I) (M := M) g α
      hθ_cont hθ_cs hθ_support)
  have h_w_coe : (chartPulledIntegralWeightLp (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      chartPulledIntegralWeight (I := I) (M := M) g α θ :=
    MemLp.coeFn_toLp (chartPulledIntegralWeight_memLp
      (I := I) (M := M) g α hθ_cont hθ_cs hθ_support)
  have h_rhs_coe : ((smoothToLp (I := I) (M := M) g
        (rhoChartWeightSmoothScalarOn (I := I) (M := M) g α
          hθ_cont hθ_contDiffOn hθ_cs hθ_support) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (rhoChartWeightSmoothScalarOn
        (I := I) (M := M) g α hθ_cont hθ_contDiffOn hθ_cs hθ_support).toFun :=
    MemLp.coeFn_toLp (rhoChartWeightSmoothScalarOn (I := I) (M := M) g α
      hθ_cont hθ_contDiffOn hθ_cs hθ_support).memLp_two
  refine h_mul.trans ?_
  filter_upwards [h_w_coe, h_rhs_coe] with x hx_w hx_rhs
  change ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
      ((chartPulledIntegralWeightLp (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x =
    ((smoothToLp (I := I) (M := M) g
        (rhoChartWeightSmoothScalarOn (I := I) (M := M) g α
          hθ_cont hθ_contDiffOn hθ_cs hθ_support) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
  rw [hx_w, hx_rhs]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma densityPsi_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiffOn ℝ ∞ (fun y : EuclN => densityOnEuclid (I := I) g α y * ψ y)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (densityOnEuclid_contDiffOn (I := I) g α).mul hψ.contDiffOn

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPulledIntegralCLM_smoothMulLp_oneSubLap_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n => chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical))) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (H1ComplToLp (I := I) (M := M) g u_h -
            laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)))) := by
  classical
  set θ : EuclN → ℝ := fun y : EuclN =>
    densityOnEuclid (I := I) g α y * ψ y with hθ_def
  have hθ_cont : Continuous θ :=
    densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support
  have hθ_cs : HasCompactSupport θ :=
    densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs
  have hθ_support : tsupport θ ⊆ chartTargetEuclid (I := I) (M := M) α :=
    densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support
  have hθ_contDiffOn : ContDiffOn ℝ ∞ θ
      (chartTargetEuclid (I := I) (M := M) α) :=
    densityPsi_contDiffOn (I := I) (M := M) g α hψ
  let w_smooth : SmoothScalar g :=
    rhoChartWeightSmoothScalarOn (I := I) (M := M) g α
      hθ_cont hθ_contDiffOn hθ_cs hθ_support
  have h_clm_eq_inner_n : ∀ n,
      chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
          (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) =
        ⟪chartPulledIntegralWeightLp (I := I) (M := M) g α
            hθ_cont hθ_cs hθ_support,
          smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)⟫_ℝ := by
    intro n
    unfold chartPulledIntegralCLM
    rw [innerSL_apply_apply]
  have h_inner_assoc_n : ∀ n,
      ⟪chartPulledIntegralWeightLp (I := I) (M := M) g α
          hθ_cont hθ_cs hθ_support,
        smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)⟫_ℝ =
      ⟪smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (chartPulledIntegralWeightLp (I := I) (M := M) g α
            hθ_cont hθ_cs hθ_support),
        smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical⟫_ℝ := by
    intro n
    rw [L2.inner_def, L2.inner_def]
    have h_lhs_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
      (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)
    have h_rhs_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
      (chartPulledIntegralWeightLp (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support)
    refine integral_congr_ae ?_
    filter_upwards [h_lhs_mul, h_rhs_mul] with x hx_lhs hx_rhs
    have h_inner_lhs : ⟪((chartPulledIntegralWeightLp (I := I) (M := M) g α
            hθ_cont hθ_cs hθ_support :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x,
          ((smoothMulLp (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x⟫_ℝ =
        ((smoothMulLp (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
          ((chartPulledIntegralWeightLp (I := I) (M := M) g α
              hθ_cont hθ_cs hθ_support :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x :=
        rfl
    have h_inner_rhs : ⟪((smoothMulLp (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (chartPulledIntegralWeightLp (I := I) (M := M) g α
                hθ_cont hθ_cs hθ_support) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x,
          ((smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x⟫_ℝ =
        ((smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
          ((smoothMulLp (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (chartPulledIntegralWeightLp (I := I) (M := M) g α
                hθ_cont hθ_cs hθ_support) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x :=
        rfl
    rw [h_inner_lhs, h_inner_rhs, hx_lhs, hx_rhs]
    ring
  have h_smooth_replace_n : ∀ n,
      ⟪smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (chartPulledIntegralWeightLp (I := I) (M := M) g α
            hθ_cont hθ_cs hθ_support),
        smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical⟫_ℝ =
      ⟪smoothToLp (I := I) (M := M) g w_smooth,
        smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical⟫_ℝ := by
    intro n
    rw [smoothMulLp_chartWeight_eq_smoothToLp_rhoWeightOn (I := I) (M := M) g α
      hθ_cont hθ_contDiffOn hθ_cs hθ_support]
  have h_bridge_n : ∀ n,
      ⟪smoothToLp (I := I) (M := M) g w_smooth,
        smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical⟫_ℝ =
      smoothScalarH1Inner (I := I) (M := M) (v n) w_smooth := by
    intro n
    have h := smoothScalarH1Inner_eq_lpInner_oneSubLap (v n) w_smooth
    rw [h, real_inner_comm]
  have h_h1_n : ∀ n,
      smoothScalarH1Inner (I := I) (M := M) (v n) w_smooth =
      ⟪smoothToH1Compl (I := I) (M := M) g (v n),
        smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ :=
    fun n => (inner_smoothToH1Compl_smoothToH1Compl (v n) w_smooth).symm
  have h_per_n : ∀ n,
      chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
          (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) =
        ⟪smoothToH1Compl (I := I) (M := M) g (v n),
          smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ := by
    intro n
    rw [h_clm_eq_inner_n n, h_inner_assoc_n n, h_smooth_replace_n n,
      h_bridge_n n, h_h1_n n]
  have h_lim_lhs : Tendsto (fun n =>
        ⟪smoothToH1Compl (I := I) (M := M) g (v n),
          smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ) atTop
      (𝓝 ⟪u_h, smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ) := by
    have h_inner_y_cont : Continuous fun u : H1Compl g =>
        ⟪smoothToH1Compl (I := I) (M := M) g w_smooth, u⟫_ℝ :=
      (innerSL ℝ (smoothToH1Compl (I := I) (M := M) g w_smooth)).continuous
    have h_swap_fn : (fun n =>
        ⟪smoothToH1Compl (I := I) (M := M) g (v n),
          smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ) =
        (fun n =>
          ⟪smoothToH1Compl (I := I) (M := M) g w_smooth,
            smoothToH1Compl (I := I) (M := M) g (v n)⟫_ℝ) := by
      funext n; exact real_inner_comm _ _
    have h_swap_lim :
        ⟪u_h, smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ =
        ⟪smoothToH1Compl (I := I) (M := M) g w_smooth, u_h⟫_ℝ :=
      real_inner_comm _ _
    rw [h_swap_fn, h_swap_lim]
    exact (h_inner_y_cont.tendsto _).comp h_tendsto
  have h_res :
      ⟪u_h, smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ =
        ⟪smoothToLp (I := I) (M := M) g w_smooth,
          H1ComplToLp (I := I) (M := M) g u_h -
            laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩⟫_ℝ :=
    h1Inner_smoothToH1Compl_eq_lpInner_oneSubLap_of_laplacianDomain
      (I := I) (M := M) g hu_h w_smooth
  have h_target_eq :
      ⟪smoothToLp (I := I) (M := M) g w_smooth,
        H1ComplToLp (I := I) (M := M) g u_h -
          laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩⟫_ℝ =
        chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
          (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (H1ComplToLp (I := I) (M := M) g u_h -
              laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) := by
    rw [← smoothMulLp_chartWeight_eq_smoothToLp_rhoWeightOn (I := I) (M := M) g α
      hθ_cont hθ_contDiffOn hθ_cs hθ_support]
    have h_assoc :
        ⟪smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (chartPulledIntegralWeightLp (I := I) (M := M) g α
              hθ_cont hθ_cs hθ_support),
          H1ComplToLp (I := I) (M := M) g u_h -
            laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩⟫_ℝ =
        ⟪chartPulledIntegralWeightLp (I := I) (M := M) g α
            hθ_cont hθ_cs hθ_support,
          smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (H1ComplToLp (I := I) (M := M) g u_h -
              laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      have h_lhs_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (chartPulledIntegralWeightLp (I := I) (M := M) g α
          hθ_cont hθ_cs hθ_support)
      have h_rhs_mul := smoothMulLp_apply_coeFn (I := I) (M := M) g
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (H1ComplToLp (I := I) (M := M) g u_h -
          laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)
      refine integral_congr_ae ?_
      filter_upwards [h_lhs_mul, h_rhs_mul] with x hx_lhs hx_rhs
      have h_inner_lhs :
          ⟪((smoothMulLp (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (chartPulledIntegralWeightLp (I := I) (M := M) g α
                  hθ_cont hθ_cs hθ_support) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x,
            ((H1ComplToLp (I := I) (M := M) g u_h -
                laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩ :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x⟫_ℝ =
          ((H1ComplToLp (I := I) (M := M) g u_h -
                laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩ :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            ((smoothMulLp (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (chartPulledIntegralWeightLp (I := I) (M := M) g α
                  hθ_cont hθ_cs hθ_support) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x :=
        rfl
      have h_inner_rhs :
          ⟪((chartPulledIntegralWeightLp (I := I) (M := M) g α
                hθ_cont hθ_cs hθ_support :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x,
            ((smoothMulLp (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (H1ComplToLp (I := I) (M := M) g u_h -
                  laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x⟫_ℝ =
          ((smoothMulLp (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (H1ComplToLp (I := I) (M := M) g u_h -
                  laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            ((chartPulledIntegralWeightLp (I := I) (M := M) g α
                hθ_cont hθ_cs hθ_support :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x :=
        rfl
      rw [h_inner_lhs, h_inner_rhs, hx_lhs, hx_rhs]
      ring
    rw [h_assoc]
    unfold chartPulledIntegralCLM
    rw [innerSL_apply_apply]
  rw [show (fun n : ℕ => chartPulledIntegralCLM (I := I) (M := M) g α
        hθ_cont hθ_cs hθ_support
        (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical))) =
      fun n : ℕ =>
        ⟪smoothToH1Compl (I := I) (M := M) g (v n),
          smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ from
      funext h_per_n]
  rw [show chartPulledIntegralCLM (I := I) (M := M) g α hθ_cont hθ_cs hθ_support
      (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
        (H1ComplToLp (I := I) (M := M) g u_h -
          laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) =
      ⟪u_h, smoothToH1Compl (I := I) (M := M) g w_smooth⟫_ℝ from ?_]
  · exact h_lim_lhs
  · rw [h_res, h_target_eq]

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomain_variational_identity_clm_form
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
          (H1ComplToLp (I := I) (M := M) g u_h -
            laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) -
      (2 : ℝ) *
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (gradInnerCLM (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
      chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothMulLp (I := I) (M := M) g
          (laplacianOfChartPOU (I := I) (M := M) g α)
          (H1ComplToLp (I := I) (M := M) g u_h)) =
    chartPulledIntegralCLM (I := I) (M := M) g α
      (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
      (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
      (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) := by
  classical
  obtain ⟨v, h_v_tendsto⟩ :=
    exists_smooth_approx_seq (I := I) (M := M) g u_h
  have h_lim_1 := chartPulledIntegralCLM_smoothMulLp_oneSubLap_tendsto
    (I := I) (M := M) g α hψ hψ_cs hψ_support hu_h h_v_tendsto
  have h_lim_2 := chartPulledIntegralCLM_gradInnerSmooth_tendsto
    (I := I) (M := M) g α hψ hψ_cs hψ_support h_v_tendsto
  have h_lim_3 := chartPulledIntegralCLM_smoothMulLp_tendsto
    (I := I) (M := M) g α hψ hψ_cs hψ_support h_v_tendsto
  have h_lhs_lim : Tendsto (fun n =>
      chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothMulLp (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) -
        (2 : ℝ) *
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (gradInnerSmooth (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n)) -
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (smoothToLp (I := I) (M := M) g (v n)))) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (H1ComplToLp (I := I) (M := M) g u_h -
                laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerCLM (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (H1ComplToLp (I := I) (M := M) g u_h)))) := by
    refine (h_lim_1.sub ?_).sub h_lim_3
    exact (tendsto_const_nhds.mul h_lim_2 : Tendsto _ _ _)
  have h_smooth_eq_n : ∀ n,
      chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothMulLp (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) -
        (2 : ℝ) *
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (gradInnerSmooth (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n)) -
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (smoothToLp (I := I) (M := M) g (v n))) =
      chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n))) := by
    intro n
    rw [fHLeibniz_smoothToH1Compl (I := I) (M := M) g α (v n)]
    simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
      smul_eq_mul]
  have h_lhs_smooth_form : Tendsto (fun n =>
      chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n))))
      atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (H1ComplToLp (I := I) (M := M) g u_h -
                laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerCLM (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (H1ComplToLp (I := I) (M := M) g u_h)))) := by
    have h_fun_eq : (fun n =>
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (leibnizCompensatedSource (I := I) (M := M) g α
            (smoothToH1Compl (I := I) (M := M) g (v n))
            (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)))) =
        (fun n =>
          chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (smoothMulLp (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
                (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) -
            (2 : ℝ) *
              chartPulledIntegralCLM (I := I) (M := M) g α
                (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
                (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
                (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
                (gradInnerSmooth (I := I) (M := M) g
                  (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n)) -
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (smoothMulLp (I := I) (M := M) g
                (laplacianOfChartPOU (I := I) (M := M) g α)
                (smoothToLp (I := I) (M := M) g (v n)))) := by
      funext n
      exact (h_smooth_eq_n n).symm
    rw [h_fun_eq]
    exact h_lhs_lim
  have h_rhs_eq : chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) =
      chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothMulLp (I := I) (M := M) g
            (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
            (H1ComplToLp (I := I) (M := M) g u_h -
              laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) -
        (2 : ℝ) *
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (gradInnerCLM (I := I) (M := M) g
              (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothMulLp (I := I) (M := M) g
            (laplacianOfChartPOU (I := I) (M := M) g α)
            (H1ComplToLp (I := I) (M := M) g u_h)) := by
    rw [fHLeibniz_def]
    simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
      smul_eq_mul]
  exact h_rhs_eq.symm

end LaplacianDomainVariationalIdentity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/Identity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/IntegralIdentity.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainVariationalIdentityIntegralForm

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
open DifferentialGeometry.Analysis.Laplacian.ChartPulledIntegralContinuity
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitz
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPulledWeightedMeasure_lt_top_of_compact_subset
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (chartPulledWeightedMeasure (I := I) g α) K < ⊤ := by
  classical
  by_cases hKne : K.Nonempty
  · have h_dens_contOn : ContinuousOn (densityOnEuclid (I := I) g α) K :=
      (densityOnEuclid_continuousOn (I := I) g α).mono hK_in
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      hK_compact.exists_isMaxOn hKne h_dens_contOn
    set M_d : ℝ := densityOnEuclid (I := I) g α y₀ with hM_d_def
    have hM_d_bd : ∀ y ∈ K, densityOnEuclid (I := I) g α y ≤ M_d := fun y hy =>
      hy₀_max hy
    unfold chartPulledWeightedMeasure
    rw [withDensity_apply _ hK_compact.measurableSet]
    have h_int_bd :
        (∫⁻ y in K, ENNReal.ofReal (densityOnEuclid (I := I) g α y)
          ∂(volume : Measure EuclN)) ≤
          ENNReal.ofReal M_d * (volume : Measure EuclN) K := by
      calc (∫⁻ y in K, ENNReal.ofReal (densityOnEuclid (I := I) g α y)
            ∂(volume : Measure EuclN))
          ≤ ∫⁻ _y in K, ENNReal.ofReal M_d ∂(volume : Measure EuclN) := by
            refine MeasureTheory.setLIntegral_mono_ae' hK_compact.measurableSet ?_
            refine Filter.Eventually.of_forall (fun y hy => ?_)
            exact ENNReal.ofReal_le_ofReal (hM_d_bd y hy)
        _ = ENNReal.ofReal M_d * (volume : Measure EuclN) K := by
            rw [MeasureTheory.setLIntegral_const]
    refine lt_of_le_of_lt h_int_bd ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_compact.measure_lt_top
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    rw [hKne, measure_empty]
    exact ENNReal.zero_lt_top

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPulledWeightedMeasure_restrict_lt_top_of_compact_subset
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) K < ⊤ := by
  rw [Measure.restrict_apply hK_compact.measurableSet]
  refine lt_of_le_of_lt
    (measure_mono (Set.inter_subset_left)) ?_
  exact chartPulledWeightedMeasure_lt_top_of_compact_subset
    (I := I) (M := M) g α hK_compact hK_in

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : EuclN → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp f 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨C, hC_bd⟩ : ∃ C : ℝ, ∀ y : EuclN, ‖f y‖ ≤ C :=
    hf_cont.bounded_above_of_compact_support hf_cs
  have h_aestrong : AEStronglyMeasurable f
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    hf_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have h_top : MemLp f ⊤
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    memLp_top_of_bound h_aestrong C (Filter.Eventually.of_forall hC_bd)
  have h_zero_off : ∀ y, y ∉ tsupport f → f y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport hy
  have h_support_finite : ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) (tsupport f) ≠ ⊤ :=
    (chartPulledWeightedMeasure_restrict_lt_top_of_compact_subset
      (I := I) (M := M) g α hf_cs hf_support).ne
  refine h_top.mono_exponent_of_measure_support_ne_top h_zero_off h_support_finite ?_
  exact le_top

private def principalMultiplier
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (ψ : EuclN → ℝ) : EuclN → ℝ :=
  fun y =>
    ∑ j : Fin (Module.finrank ℝ E),
      invGramOnEuclid (I := I) g α i j y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    {y : EuclN} (hy : y ∉ tsupport ψ) :
    principalMultiplier (I := I) (M := M) g α i ψ y = 0 := by
  classical
  unfold principalMultiplier
  have h_fder_zero : ∀ j : Fin (Module.finrank ℝ E),
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0 := by
    intro j
    have h_compl_open : IsOpen ((tsupport ψ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    have h_ev : ψ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [h_compl_open.mem_nhds hy] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have h_fder_eq : fderiv ℝ ψ y = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) y :=
      Filter.EventuallyEq.fderiv_eq h_ev
    rw [h_fder_eq]
    have h_const_zero : (fun _ : EuclN => (0 : ℝ)) =
        (Function.const EuclN (0 : ℝ)) := rfl
    rw [h_const_zero, fderiv_const]
    rfl
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [h_fder_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContinuousOn (principalMultiplier (I := I) (M := M) g α i ψ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold principalMultiplier
  refine continuousOn_finsetSum _ fun j _ => ?_
  have h_inv : ContinuousOn (invGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (invGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have hψ1 : ContDiff ℝ (1 : ℕ∞) ψ := hψ.of_le (by
      have h1 : (1 : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
      exact_mod_cast h1)
  have h_fder : Continuous (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    (hψ1.continuous_fderiv (by norm_cast)).clm_apply continuous_const
  exact h_inv.mul h_fder.continuousOn

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma principalMultiplier_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (principalMultiplier (I := I) (M := M) g α i ψ) := by
  classical
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ tsupport ψ
  · have hy_T : y ∈ chartTargetEuclid (I := I) (M := M) α := hψ_support hy
    have hOpen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
      Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
    exact (principalMultiplier_continuousOn (I := I) (M := M) g α i hψ).continuousAt
      (hOpen.mem_nhds hy_T)
  · have h_compl_open : IsOpen ((tsupport ψ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    have h_ev : (principalMultiplier (I := I) (M := M) g α i ψ) =ᶠ[𝓝 y]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [h_compl_open.mem_nhds hy] with z hz
      exact principalMultiplier_eq_zero_off_tsupport (I := I) (M := M) g α i hz
    refine ContinuousAt.congr ?_ h_ev.symm
    exact continuousAt_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ_cs : HasCompactSupport ψ) :
    HasCompactSupport (principalMultiplier (I := I) (M := M) g α i ψ) := by
  classical
  refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
  exact principalMultiplier_eq_zero_off_tsupport (I := I) (M := M) g α i hy

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_tsupport_subset
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (principalMultiplier (I := I) (M := M) g α i ψ) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  refine subset_trans ?_ hψ_support
  refine (closure_minimal ?_ (isClosed_tsupport _))
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyψ
  exact hy (principalMultiplier_eq_zero_off_tsupport (I := I) (M := M) g α i hyψ)

private noncomputable def principalMultiplierLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  (continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (I := I) (M := M) g α
    (principalMultiplier_continuous (I := I) (M := M) g α i hψ hψ_support)
    (principalMultiplier_hasCompactSupport (I := I) (M := M) g α i hψ_cs)
    (principalMultiplier_tsupport_subset (I := I) (M := M) g α i hψ_support)).toLp _

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma principalMultiplierLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      principalMultiplier (I := I) (M := M) g α i ψ := by
  unfold principalMultiplierLp
  exact MemLp.coeFn_toLp _

private noncomputable def massMultiplierLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  (continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (I := I) (M := M) g α hψ.continuous hψ_cs hψ_support).toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma massMultiplierLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ((massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      ψ := by
  unfold massMultiplierLp
  exact MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma densityOnEuclid_aemeasurable_restrict_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M) :
    AEMeasurable (fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
  exact (densityOnEuclid_continuousOn (I := I) g α).aemeasurable
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma densityOnEuclid_lt_top_ae_restrict_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      ENNReal.ofReal (densityOnEuclid (I := I) g α y) < ⊤ :=
  Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
lemma setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (g : SmoothRiemannianMetric I M) (α : M) (f : EuclN → ℝ) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α, f y
        ∂(chartPulledWeightedMeasure (I := I) g α) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * f y ∂(volume : Measure EuclN) := by
  classical
  have h_target_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  unfold chartPulledWeightedMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (densityOnEuclid_aemeasurable_restrict_chartTarget (I := I) (M := M) g α)
      (densityOnEuclid_lt_top_ae_restrict_chartTarget (I := I) (M := M) g α)
      f h_target_meas]
  refine MeasureTheory.setIntegral_congr_fun h_target_meas (fun y hy => ?_)
  have hy_pos : 0 < densityOnEuclid (I := I) g α y :=
    densityOnEuclid_pos (I := I) g α hy
  have : (ENNReal.ofReal (densityOnEuclid (I := I) g α y)).toReal =
      densityOnEuclid (I := I) g α y :=
    ENNReal.toReal_ofReal hy_pos.le
  rw [show (ENNReal.ofReal (densityOnEuclid (I := I) g α y)).toReal • f y =
      (ENNReal.ofReal (densityOnEuclid (I := I) g α y)).toReal * f y from rfl]
  rw [this]

omit [NeZero (Module.finrank ℝ E)] in
private lemma smooth_lhs_principal_per_i_integral_eq_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (v : SmoothScalar g) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i v y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN) =
      ∫ y, principalMultiplier (I := I) (M := M) g α i ψ y *
          chartPushedPartial (I := I) (M := M) g α i v y
        ∂((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_meas_chartTarget : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_pointwise : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      (∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i v y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) =
        densityOnEuclid (I := I) g α y *
          (principalMultiplier (I := I) (M := M) g α i ψ y *
            chartPushedPartial (I := I) (M := M) g α i v y) := by
    intro y _hy
    unfold principalMultiplier
    have h_w : ∀ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y =
          densityOnEuclid (I := I) g α y * invGramOnEuclid (I := I) g α i j y :=
      fun j => rfl
    have h_each : ∀ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i v y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1) =
          densityOnEuclid (I := I) g α y *
            (invGramOnEuclid (I := I) g α i j y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) *
            chartPushedPartial (I := I) (M := M) g α i v y := by
      intro j
      rw [h_w j]
      ring
    rw [Finset.sum_congr rfl (fun j _ => h_each j)]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [MeasureTheory.setIntegral_congr_fun h_meas_chartTarget h_pointwise]
  rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (I := I) (M := M) g α
    (fun y => principalMultiplier (I := I) (M := M) g α i ψ y *
      chartPushedPartial (I := I) (M := M) g α i v y)]

omit [NeZero (Module.finrank ℝ E)] in
private lemma smooth_lhs_principal_per_i_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i v y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN) =
      ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedPartialLp (I := I) (M := M) g α i v
          (chartPushedPartial_memLp (I := I) (M := M) g α i v)⟫_ℝ := by
  classical
  rw [smooth_lhs_principal_per_i_integral_eq_weighted (I := I) (M := M) g α i hψ v]
  rw [L2.inner_def (𝕜 := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  have h_P := principalMultiplierLp_coeFn (I := I) (M := M) g α i hψ hψ_cs hψ_support
  have h_C : ((chartPushedPartialLp (I := I) (M := M) g α i v
        (chartPushedPartial_memLp (I := I) (M := M) g α i v) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedPartial (I := I) (M := M) g α i v := by
    unfold chartPushedPartialLp
    exact MemLp.coeFn_toLp _
  filter_upwards [h_P, h_C] with y h_Py h_Cy
  rw [show @inner ℝ _ _
      (((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y)
      (((chartPushedPartialLp (I := I) (M := M) g α i v
          (chartPushedPartial_memLp (I := I) (M := M) g α i v) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) =
      (((chartPushedPartialLp (I := I) (M := M) g α i v
          (chartPushedPartial_memLp (I := I) (M := M) g α i v) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) *
      (((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) from rfl]
  rw [h_Py, h_Cy]
  ring

noncomputable def chartPushedLpFromLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  (chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
    (I := I) (M := M) g α
    (Lp.stronglyMeasurable u).measurable
    (Lp.memLp u)).toLp _

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedLpFromLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ((chartPushedLpFromLp (I := I) (M := M) g α u :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α (u : M → ℝ) := by
  unfold chartPushedLpFromLp
  exact MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedLpFromLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {u : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {u_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto u atTop (𝓝 u_lim)) :
    Tendsto (fun n => chartPushedLpFromLp (I := I) (M := M) g α (u n))
      atTop (𝓝 (chartPushedLpFromLp (I := I) (M := M) g α u_lim)) := by
  classical
  have h_norm_tendsto :
      Tendsto (fun n => ‖u n - u_lim‖) atTop (𝓝 0) := by
    have h_sub : Tendsto (fun n => u n - u_lim) atTop (𝓝 0) := by
      have := h_tendsto.sub (tendsto_const_nhds (x := u_lim))
      simpa using this
    change Tendsto
      ((fun a : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => ‖a‖) ∘
        fun n => u n - u_lim) atTop (nhds 0)
    simpa only [norm_zero] using
      (continuous_norm.tendsto (0 :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))).comp h_sub
  have h_eLpNorm_eq : ∀ n,
      eLpNorm (((u n - u_lim) : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) =
      ENNReal.ofReal ‖u n - u_lim‖ := by
    intro n
    rw [Lp.norm_def]
    rw [ENNReal.ofReal_toReal
      ((Lp.memLp (u n - u_lim)).eLpNorm_lt_top.ne)]
  have h_eLpNorm_tendsto :
      Tendsto (fun n => eLpNorm (((u n - u_lim) : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
    have h_funeq : (fun n =>
        eLpNorm (((u n - u_lim) : Lp ℝ 2 _) : M → ℝ) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)) =
        (fun n => ENNReal.ofReal ‖u n - u_lim‖) := funext h_eLpNorm_eq
    rw [h_funeq]
    have h_comp := (ENNReal.continuous_ofReal.tendsto 0).comp h_norm_tendsto
    simp only [Function.comp_def, ENNReal.ofReal_zero] at h_comp
    exact h_comp
  have h_aeEq : ∀ n, (((u n - u_lim) : Lp ℝ 2 _) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x => ((u n : Lp ℝ 2 _) : M → ℝ) x -
        ((u_lim : Lp ℝ 2 _) : M → ℝ) x) := by
    intro n
    have := MeasureTheory.Lp.coeFn_sub (u n) u_lim
    filter_upwards [this] with x hx
    exact hx
  have h_diff_tendsto :
      Tendsto (fun n => eLpNorm
        (fun x => ((u n : Lp ℝ 2 _) : M → ℝ) x - ((u_lim : Lp ℝ 2 _) : M → ℝ) x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
    have h_funeq : (fun n => eLpNorm
        (fun x => ((u n : Lp ℝ 2 _) : M → ℝ) x - ((u_lim : Lp ℝ 2 _) : M → ℝ) x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) =
      (fun n => eLpNorm (((u n - u_lim) : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) := by
      funext n
      exact MeasureTheory.eLpNorm_congr_ae (h_aeEq n).symm
    rw [h_funeq]
    exact h_eLpNorm_tendsto
  have hu_meas : ∀ n, Measurable ((u n : Lp ℝ 2 _) : M → ℝ) := fun n =>
    (Lp.stronglyMeasurable (u n)).measurable
  have hu_lim_meas : Measurable ((u_lim : Lp ℝ 2 _) : M → ℝ) :=
    (Lp.stronglyMeasurable u_lim).measurable
  have h_chartPushed_eLp_tendsto :=
    chartPushed_tendsto_chartPulledWeightedMeasure (I := I) (M := M) g α
      hu_meas hu_lim_meas h_diff_tendsto
  rw [tendsto_iff_dist_tendsto_zero]
  have h_dist_eq : ∀ n,
      dist (chartPushedLpFromLp (I := I) (M := M) g α (u n))
          (chartPushedLpFromLp (I := I) (M := M) g α u_lim) =
        ENNReal.toReal (eLpNorm (fun y =>
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α ((u n : Lp ℝ 2 _) : M → ℝ) y -
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α ((u_lim : Lp ℝ 2 _) : M → ℝ) y) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) := by
    intro n
    rw [dist_eq_norm, Lp.norm_def]
    have h_sub_aeEq := MeasureTheory.Lp.coeFn_sub
      (chartPushedLpFromLp (I := I) (M := M) g α (u n))
      (chartPushedLpFromLp (I := I) (M := M) g α u_lim)
    have h_coe_n := chartPushedLpFromLp_coeFn (I := I) (M := M) g α (u n)
    have h_coe_lim := chartPushedLpFromLp_coeFn (I := I) (M := M) g α u_lim
    have h_diff_ae : (((chartPushedLpFromLp (I := I) (M := M) g α (u n) -
            chartPushedLpFromLp (I := I) (M := M) g α u_lim) :
            Lp ℝ 2 _) : EuclN → ℝ) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)]
        (fun y =>
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α ((u n : Lp ℝ 2 _) : M → ℝ) y -
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α ((u_lim : Lp ℝ 2 _) : M → ℝ) y) := by
      filter_upwards [h_sub_aeEq, h_coe_n, h_coe_lim] with y hy_sub hy_n hy_lim
      rw [hy_sub, Pi.sub_apply, hy_n, hy_lim]
    rw [MeasureTheory.eLpNorm_congr_ae h_diff_ae]
  rw [show (fun n =>
      dist (chartPushedLpFromLp (I := I) (M := M) g α (u n))
        (chartPushedLpFromLp (I := I) (M := M) g α u_lim)) =
    (fun n => ENNReal.toReal (eLpNorm (fun y =>
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α ((u n : Lp ℝ 2 _) : M → ℝ) y -
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α ((u_lim : Lp ℝ 2 _) : M → ℝ) y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)))) from funext h_dist_eq]
  have h_toReal_tendsto :
      Tendsto (fun n => ENNReal.toReal (eLpNorm (fun y =>
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α ((u n : Lp ℝ 2 _) : M → ℝ) y -
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α ((u_lim : Lp ℝ 2 _) : M → ℝ) y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)))) atTop (𝓝 0) := by
    have h_comp := (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ⊤)).comp
      h_chartPushed_eLp_tendsto
    change Tendsto (ENNReal.toReal ∘ fun n => eLpNorm (fun y =>
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α ((u n : Lp ℝ 2 _) : M → ℝ) y -
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α ((u_lim : Lp ℝ 2 _) : M → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) atTop (nhds 0)
    exact h_comp
  exact h_toReal_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma smooth_lhs_mass_integral_eq_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) (ψ : EuclN → ℝ) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α v.toFun y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y,
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α v.toFun y * ψ y
        ∂((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_meas_chartTarget : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  rw [show ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α v.toFun y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α v.toFun y * ψ y)
        ∂(volume : Measure EuclN) from by
      refine MeasureTheory.setIntegral_congr_fun h_meas_chartTarget (fun y _hy => ?_)
      ring]
  rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (I := I) (M := M) g α
    (fun y =>
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α v.toFun y * ψ y)]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedLpFromLp_smoothToLp_aeEq
    (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) :
    ((chartPushedLpFromLp (I := I) (M := M) g α
        (smoothToLp (I := I) (M := M) g v) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α v.toFun := by
  classical
  have h_lp_coeFn := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
    (smoothToLp (I := I) (M := M) g v)
  have h_smooth_coe : ((smoothToLp (I := I) (M := M) g v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  refine h_lp_coeFn.trans ?_
  have h_meas_lp_coe : Measurable
      ((smoothToLp (I := I) (M := M) g v : Lp ℝ 2 _) : M → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have h_meas_v : Measurable v.toFun := v.smooth.continuous.measurable
  have h_zero_μg : eLpNorm
        (fun x : M => ((smoothToLp (I := I) (M := M) g v :
              Lp ℝ 2 _) : M → ℝ) x - v.toFun x) 2
          (riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    refine (MeasureTheory.eLpNorm_eq_zero_iff
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr ?_
    filter_upwards [h_smooth_coe] with x hx
    change ((smoothToLp (I := I) (M := M) g v : Lp ℝ 2 _) : M → ℝ) x - v.toFun x = 0
    rw [hx, sub_self]
  obtain ⟨C, _hC_pos, hC_bnd⟩ :=
    eLpNorm_chartPushed_chartPulledWeightedMeasure_restrict_le (I := I) (M := M) g α
      (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h_sub_meas : Measurable
      (fun x : M => ((smoothToLp (I := I) (M := M) g v :
            Lp ℝ 2 _) : M → ℝ) x - v.toFun x) :=
    h_meas_lp_coe.sub h_meas_v
  have h_diff_bound := hC_bnd h_sub_meas
  have h_chart_diff :
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          (fun x : M => ((smoothToLp (I := I) (M := M) g v :
                Lp ℝ 2 _) : M → ℝ) x - v.toFun x) =
        (fun y =>
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α (((smoothToLp (I := I) (M := M) g v :
                Lp ℝ 2 _) : M → ℝ)) y -
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α v.toFun y) := by
    funext y
    unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
    ring
  rw [h_chart_diff] at h_diff_bound
  rw [h_zero_μg, mul_zero] at h_diff_bound
  have h_chart_eLpNorm_zero : eLpNorm
      (fun y =>
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α (((smoothToLp (I := I) (M := M) g v :
              Lp ℝ 2 _) : M → ℝ)) y -
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α v.toFun y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) = 0 :=
    le_antisymm h_diff_bound (zero_le)
  have h_aeEq_zero := (MeasureTheory.eLpNorm_eq_zero_iff
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h_chart_eLpNorm_zero
  filter_upwards [h_aeEq_zero] with y hy
  have hy' : DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α (((smoothToLp (I := I) (M := M) g v :
          Lp ℝ 2 _) : M → ℝ)) y -
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α v.toFun y = 0 := hy
  linarith

omit [NeZero (Module.finrank ℝ E)] in
private lemma smooth_lhs_mass_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (v : SmoothScalar g) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α v.toFun y * ψ y
        ∂(volume : Measure EuclN) =
      ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
        chartPushedLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g v)⟫_ℝ := by
  classical
  rw [smooth_lhs_mass_integral_eq_weighted (I := I) (M := M) g α v ψ]
  rw [L2.inner_def (𝕜 := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  have h_ψ := massMultiplierLp_coeFn (I := I) (M := M) g α hψ hψ_cs hψ_support
  have h_C := chartPushedLpFromLp_smoothToLp_aeEq (I := I) (M := M) g α v
  filter_upwards [h_ψ, h_C] with y h_ψy h_Cy
  rw [show @inner ℝ _ _
      (((massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y)
      (((chartPushedLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g v) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) =
      (((chartPushedLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g v) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) *
      (((massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) from rfl]
  rw [h_ψy, h_Cy]

omit [NeZero (Module.finrank ℝ E)] in
private lemma smooth_lhs_principal_per_i_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g}
    {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) atTop
      (𝓝 ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ) := by
  classical
  have h_per_n : ∀ n,
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
          chartPushedPartialLp (I := I) (M := M) g α i (v n)
            (chartPushedPartial_memLp (I := I) (M := M) g α i (v n))⟫_ℝ := fun n =>
    smooth_lhs_principal_per_i_eq_inner (I := I) (M := M) g α i hψ hψ_cs hψ_support (v n)
  have h_smooth_case_eq : ∀ n,
      chartPushedPartialLp (I := I) (M := M) g α i (v n)
          (chartPushedPartial_memLp (I := I) (M := M) g α i (v n)) =
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i)
          (smoothToH1Compl (I := I) (M := M) g (v n)) :=
    fun n => (chartPushedWeakPartialLp_smoothToH1Compl
      (I := I) (M := M) g α i
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) (v n)).symm
  have h_cwpL_tendsto : Tendsto (fun n => chartPushedWeakPartialLp
        (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i)
        (smoothToH1Compl (I := I) (M := M) g (v n))) atTop
      (𝓝 (chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h)) :=
    ((chartPushedWeakPartialLp_continuous
      (I := I) (M := M) g α i _).tendsto _).comp h_tendsto
  have h_inner_tendsto : Tendsto (fun n =>
        ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
          chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i)
            (smoothToH1Compl (I := I) (M := M) g (v n))⟫_ℝ) atTop
      (𝓝 ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds h_cwpL_tendsto
  rw [show (fun n =>
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) =
    (fun n =>
      ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i)
          (smoothToH1Compl (I := I) (M := M) g (v n))⟫_ℝ) from by
    funext n
    rw [h_per_n n, h_smooth_case_eq n]]
  exact h_inner_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma smooth_lhs_mass_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g}
    {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
      atTop (𝓝 u_h)) :
    Tendsto (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
              (chartAtlasPOU I M) α (v n).toFun y * ψ y
          ∂(volume : Measure EuclN)) atTop
      (𝓝 ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
        chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h)⟫_ℝ) := by
  classical
  have h_per_n : ∀ n,
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
              (chartAtlasPOU I M) α (v n).toFun y * ψ y
          ∂(volume : Measure EuclN) =
        ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
          chartPushedLpFromLp (I := I) (M := M) g α
            (smoothToLp (I := I) (M := M) g (v n))⟫_ℝ := fun n =>
    smooth_lhs_mass_eq_inner (I := I) (M := M) g α hψ hψ_cs hψ_support (v n)
  have h_lp_tendsto : Tendsto (fun n => smoothToLp (I := I) (M := M) g (v n))
      atTop (𝓝 (H1ComplToLp (I := I) (M := M) g u_h)) :=
    smoothToLp_tendsto_H1ComplToLp_of_h1_tendsto (I := I) (M := M) g h_tendsto
  have h_cPL_tendsto :
      Tendsto (fun n => chartPushedLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g (v n))) atTop
        (𝓝 (chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h))) :=
    chartPushedLpFromLp_tendsto (I := I) (M := M) g α h_lp_tendsto
  have h_inner_tendsto : Tendsto (fun n =>
        ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
          chartPushedLpFromLp (I := I) (M := M) g α
            (smoothToLp (I := I) (M := M) g (v n))⟫_ℝ) atTop
      (𝓝 ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
        chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h)⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds h_cPL_tendsto
  rw [show (fun n =>
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
              (chartAtlasPOU I M) α (v n).toFun y * ψ y
          ∂(volume : Measure EuclN)) =
    (fun n =>
      ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
        chartPushedLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g (v n))⟫_ℝ) from
    funext h_per_n]
  exact h_inner_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma general_lhs_principal_per_i_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (u_h : H1Compl g) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN) =
      ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ := by
  classical
  have h_meas_chartTarget : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_pointwise : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      (∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) =
        densityOnEuclid (I := I) g α y *
          (principalMultiplier (I := I) (M := M) g α i ψ y *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) := by
    intro y _hy
    unfold principalMultiplier
    have h_each : ∀ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1) =
          densityOnEuclid (I := I) g α y *
            (invGramOnEuclid (I := I) g α i j y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y := by
      intro j
      have h_w : weightedInvGramOnEuclid (I := I) g α i j y =
          densityOnEuclid (I := I) g α y * invGramOnEuclid (I := I) g α i j y := rfl
      rw [h_w]
      ring
    rw [Finset.sum_congr rfl (fun j _ => h_each j)]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [MeasureTheory.setIntegral_congr_fun h_meas_chartTarget h_pointwise]
  rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (I := I) (M := M) g α
    (fun y => principalMultiplier (I := I) (M := M) g α i ψ y *
      ((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y)]
  rw [L2.inner_def (𝕜 := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  have h_P := principalMultiplierLp_coeFn (I := I) (M := M) g α i hψ hψ_cs hψ_support
  filter_upwards [h_P] with y h_Py
  rw [show @inner ℝ _ _
      (((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y)
      (((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) =
      (((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) *
      (((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) from rfl]
  rw [h_Py]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma general_lhs_mass_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (u_h : H1Compl g) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            (((H1ComplToLp (I := I) (M := M) g u_h) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y * ψ y
        ∂(volume : Measure EuclN) =
      ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
        chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h)⟫_ℝ := by
  classical
  have h_meas_chartTarget : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  rw [show ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            (((H1ComplToLp (I := I) (M := M) g u_h) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            (((H1ComplToLp (I := I) (M := M) g u_h) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y * ψ y)
        ∂(volume : Measure EuclN) from by
      refine MeasureTheory.setIntegral_congr_fun h_meas_chartTarget (fun y _hy => ?_)
      ring]
  rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (I := I) (M := M) g α
    (fun y =>
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        (((H1ComplToLp (I := I) (M := M) g u_h) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y * ψ y)]
  rw [L2.inner_def (𝕜 := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  have h_ψ := massMultiplierLp_coeFn (I := I) (M := M) g α hψ hψ_cs hψ_support
  have h_C := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
    (H1ComplToLp (I := I) (M := M) g u_h)
  filter_upwards [h_ψ, h_C] with y h_ψy h_Cy
  rw [show @inner ℝ _ _
      (((massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y)
      (((chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) =
      (((chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) *
      (((massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) from rfl]
  rw [h_ψy, h_Cy]

omit [NeZero (Module.finrank ℝ E)] in
private lemma general_lhs_principal_full_integrand_pointwise
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (u_h : H1Compl g)
    {y : EuclN} (_hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          ((chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) =
      densityOnEuclid (I := I) g α y *
        (∑ i : Fin (Module.finrank ℝ E),
          principalMultiplier (I := I) (M := M) g α i ψ y *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold principalMultiplier
  have h_each : ∀ j : Fin (Module.finrank ℝ E),
      weightedInvGramOnEuclid (I := I) g α i j y *
        ((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1) =
      densityOnEuclid (I := I) g α y *
        (invGramOnEuclid (I := I) g α i j y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) *
        ((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y := by
    intro j
    have h_w : weightedInvGramOnEuclid (I := I) g α i j y =
        densityOnEuclid (I := I) g α y * invGramOnEuclid (I := I) g α i j y := rfl
    rw [h_w]
    ring
  rw [Finset.sum_congr rfl (fun j _ => h_each j)]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma general_lhs_principal_eq_sum_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (u_h : H1Compl g) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            ((chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
              Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
                (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN) =
      ∑ i : Fin (Module.finrank ℝ E),
        ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
          chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ := by
  classical
  set μ := (chartPulledWeightedMeasure (I := I) g α).restrict
    (chartTargetEuclid (I := I) (M := M) α)
  have h_meas_chartTarget : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  rw [MeasureTheory.setIntegral_congr_fun h_meas_chartTarget
    (fun y hy => general_lhs_principal_full_integrand_pointwise (I := I) (M := M) g α u_h hy)]
  rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (I := I) (M := M) g α
    (fun y => ∑ i : Fin (Module.finrank ℝ E),
      principalMultiplier (I := I) (M := M) g α i ψ y *
        ((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 _) : EuclN → ℝ) y)]
  have h_per_i_integrable : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        principalMultiplier (I := I) (M := M) g α i ψ y *
          ((chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) μ := by
    intro i
    have h_P : MemLp (principalMultiplier (I := I) (M := M) g α i ψ) 2 μ :=
      continuous_compactSupport_memLp_chartPulledWeighted_restrict
        (I := I) (M := M) g α
        (principalMultiplier_continuous (I := I) (M := M) g α i hψ hψ_support)
        (principalMultiplier_hasCompactSupport (I := I) (M := M) g α i hψ_cs)
        (principalMultiplier_tsupport_subset (I := I) (M := M) g α i hψ_support)
    have h_C : MemLp (((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ)) 2 μ :=
      Lp.memLp _
    exact MemLp.integrable_mul h_P h_C
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => h_per_i_integrable i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def (𝕜 := ℝ)]
  refine MeasureTheory.integral_congr_ae ?_
  have h_P := principalMultiplierLp_coeFn (I := I) (M := M) g α i hψ hψ_cs hψ_support
  filter_upwards [h_P] with y h_Py
  rw [show @inner ℝ _ _
      (((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y)
      (((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) =
      (((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) *
      (((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y) from rfl]
  rw [h_Py]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma rhs_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {v : ℕ → SmoothScalar g}
    (h_v_tendsto :
      Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
        atTop (𝓝 u_h)) :
    Tendsto (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  classical
  have h_eq_smooth : ∀ n,
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN) =
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothToLp (I := I) (M := M) g
            (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical) := by
    intro n
    rw [chartPulledIntegralCLM_smoothToLp (I := I) (M := M) g α _ _ _
      (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical]
    refine MeasureTheory.setIntegral_congr_fun
      (Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α).measurableSet (fun y _ => ?_)
    ring
  have h_eq_fHLeibniz_smooth : ∀ n,
      smoothToLp (I := I) (M := M) g
          (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical =
        leibnizCompensatedSource (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g (v n))
          (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (v n)) :=
    fun n => smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz (I := I) (M := M) g α (v n)
  have h_fHLeibniz_eq : ∀ n,
      chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothToLp (I := I) (M := M) g
            (pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical) =
        chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerSmooth (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n)) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (smoothToLp (I := I) (M := M) g (v n))) := by
    intro n
    rw [h_eq_fHLeibniz_smooth n, fHLeibniz_smoothToH1Compl]
    simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
      smul_eq_mul]
  have h_lim_1 := chartPulledIntegralCLM_smoothMulLp_oneSubLap_tendsto
    (I := I) (M := M) g α hψ hψ_cs hψ_support hu_h h_v_tendsto
  have h_lim_2 := chartPulledIntegralCLM_gradInnerSmooth_tendsto
    (I := I) (M := M) g α hψ hψ_cs hψ_support h_v_tendsto
  have h_lim_3 := chartPulledIntegralCLM_smoothMulLp_tendsto
    (I := I) (M := M) g α hψ hψ_cs hψ_support h_v_tendsto
  have h_sum_lim : Tendsto (fun n =>
        chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerSmooth (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n)) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (smoothToLp (I := I) (M := M) g (v n)))) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (H1ComplToLp (I := I) (M := M) g u_h -
                laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerCLM (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (H1ComplToLp (I := I) (M := M) g u_h)))) := by
    refine (h_lim_1.sub ?_).sub h_lim_3
    exact (tendsto_const_nhds.mul h_lim_2 : Tendsto _ _ _)
  have h_target_eq :
      chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (H1ComplToLp (I := I) (M := M) g u_h -
                laplacianOp (I := I) (M := M) g ⟨u_h, hu_h⟩)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerCLM (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) u_h) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (H1ComplToLp (I := I) (M := M) g u_h)) =
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) :=
    laplacianDomain_variational_identity_clm_form
      (I := I) (M := M) g α hu_h hψ hψ_cs hψ_support
  rw [show (fun n =>
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN)) =
    (fun n =>
      chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)
              (smoothToLp (I := I) (M := M) g (v n).oneSubLapClassical)) -
          (2 : ℝ) *
            chartPulledIntegralCLM (I := I) (M := M) g α
              (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
              (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
              (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
              (gradInnerSmooth (I := I) (M := M) g
                (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) (v n)) -
          chartPulledIntegralCLM (I := I) (M := M) g α
            (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
            (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
            (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
            (smoothMulLp (I := I) (M := M) g
              (laplacianOfChartPOU (I := I) (M := M) g α)
              (smoothToLp (I := I) (M := M) g (v n)))) from by
    funext n; rw [h_eq_smooth n, h_fHLeibniz_eq n]]
  rw [← h_target_eq]
  exact h_sum_lim

theorem laplacianDomain_variational_identity
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          ((chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          (((H1ComplToLp (I := I) (M := M) g u_h) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y * ψ y
      ∂(volume : Measure EuclN)) =
    chartPulledIntegralCLM (I := I) (M := M) g α
      (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
      (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
      (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) := by
  classical
  obtain ⟨v, h_v_tendsto⟩ :=
    exists_smooth_approx_seq (I := I) (M := M) g u_h
  have h_smooth_case : ∀ n,
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i (v n) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) +
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α (v n).toFun y * ψ y
        ∂(volume : Measure EuclN)) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN) := fun n =>
    laplacianDomain_variational_identity_smooth_case (I := I) (M := M) g α (v n)
      hψ hψ_cs hψ_support
  have h_per_i_tendsto : ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) atTop
      (𝓝 ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ) :=
    fun i => smooth_lhs_principal_per_i_tendsto (I := I) (M := M) g α i hψ hψ_cs hψ_support h_v_tendsto
  have h_swap_n : ∀ n,
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∫ y in chartTargetEuclid (I := I) (M := M) α,
            (∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chartPushedPartial (I := I) (M := M) g α i (v n) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN) := by
    intro n
    set μ := (chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)
    have h_per_i_eq : ∀ i : Fin (Module.finrank ℝ E),
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) =
          ∫ y, principalMultiplier (I := I) (M := M) g α i ψ y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y ∂μ := fun i =>
      smooth_lhs_principal_per_i_integral_eq_weighted (I := I) (M := M) g α i hψ (v n)
    have h_full_eq :
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chartPushedPartial (I := I) (M := M) g α i (v n) y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
            ∂(volume : Measure EuclN) =
          ∫ y, ∑ i : Fin (Module.finrank ℝ E),
            principalMultiplier (I := I) (M := M) g α i ψ y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y ∂μ := by
      have h_meas_chartTarget : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
        (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
      have h_pointwise : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) =
          densityOnEuclid (I := I) g α y *
            (∑ i : Fin (Module.finrank ℝ E),
              principalMultiplier (I := I) (M := M) g α i ψ y *
                chartPushedPartial (I := I) (M := M) g α i (v n) y) := by
        intro y _hy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold principalMultiplier
        have h_each : ∀ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1) =
            densityOnEuclid (I := I) g α y *
              (invGramOnEuclid (I := I) g α i j y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) *
              chartPushedPartial (I := I) (M := M) g α i (v n) y := by
          intro j
          show weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = _
          rw [show weightedInvGramOnEuclid (I := I) g α i j y =
              densityOnEuclid (I := I) g α y * invGramOnEuclid (I := I) g α i j y from rfl]
          ring
        rw [Finset.sum_congr rfl (fun j _ => h_each j)]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [MeasureTheory.setIntegral_congr_fun h_meas_chartTarget h_pointwise]
      change ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            (∑ i : Fin (Module.finrank ℝ E),
              principalMultiplier (I := I) (M := M) g α i ψ y *
                chartPushedPartial (I := I) (M := M) g α i (v n) y)
          ∂(volume : Measure EuclN) = _
      rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
        (I := I) (M := M) g α
        (fun y => ∑ i : Fin (Module.finrank ℝ E),
          principalMultiplier (I := I) (M := M) g α i ψ y *
            chartPushedPartial (I := I) (M := M) g α i (v n) y)]
    have h_per_i_memLp_P : ∀ i : Fin (Module.finrank ℝ E),
        MemLp (principalMultiplier (I := I) (M := M) g α i ψ) 2 μ :=
      fun i => continuous_compactSupport_memLp_chartPulledWeighted_restrict
        (I := I) (M := M) g α
        (principalMultiplier_continuous (I := I) (M := M) g α i hψ hψ_support)
        (principalMultiplier_hasCompactSupport (I := I) (M := M) g α i hψ_cs)
        (principalMultiplier_tsupport_subset (I := I) (M := M) g α i hψ_support)
    have h_per_i_memLp_C : ∀ i : Fin (Module.finrank ℝ E),
        MemLp (chartPushedPartial (I := I) (M := M) g α i (v n)) 2 μ :=
      fun i => chartPushedPartial_memLp (I := I) (M := M) g α i (v n)
    have h_per_i_integrable : ∀ i : Fin (Module.finrank ℝ E),
        Integrable (fun y =>
          principalMultiplier (I := I) (M := M) g α i ψ y *
            chartPushedPartial (I := I) (M := M) g α i (v n) y) μ := by
      intro i
      have h_P := h_per_i_memLp_P i
      have h_C := h_per_i_memLp_C i
      exact MemLp.integrable_mul h_P h_C
    rw [h_full_eq]
    rw [MeasureTheory.integral_finsetSum _ (fun i _ => h_per_i_integrable i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (h_per_i_eq i).symm
  have h_lhs_principal_tendsto : Tendsto (fun n =>
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i (v n) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) atTop
    (𝓝 (∑ i : Fin (Module.finrank ℝ E),
      ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
        chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ)) := by
    rw [show (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) =
      (fun n => ∑ i : Fin (Module.finrank ℝ E),
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) from funext h_swap_n]
    exact tendsto_finsetSum _ (fun i _ => h_per_i_tendsto i)
  have h_lhs_mass_tendsto :=
    smooth_lhs_mass_tendsto (I := I) (M := M) g α hψ hψ_cs hψ_support h_v_tendsto
  have h_rhs_tendsto := rhs_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (I := I) (M := M) g α hψ hψ_cs hψ_support hu_h h_v_tendsto
  have h_lhs_sum_tendsto := h_lhs_principal_tendsto.add h_lhs_mass_tendsto
  have h_smooth_eq_fun : (fun n =>
      ((∫ y in chartTargetEuclid (I := I) (M := M) α,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chartPushedPartial (I := I) (M := M) g α i (v n) y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) +
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α (v n).toFun y * ψ y
        ∂(volume : Measure EuclN)))) =
    fun n =>
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          ψ y ∂(volume : Measure EuclN) := funext h_smooth_case
  have h_LHS_eq_RHS_lim : (∑ i : Fin (Module.finrank ℝ E),
        ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
          chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ) +
      ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
        chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h)⟫_ℝ =
    chartPulledIntegralCLM (I := I) (M := M) g α
      (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
      (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
      (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) := by
    have h_seq_eq : (fun n =>
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
              (chartAtlasPOU I M) α (v n).toFun y * ψ y
          ∂(volume : Measure EuclN))) =
      (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN)) := h_smooth_eq_fun
    have h_lhs_lim : Tendsto (fun n =>
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              chartPushedPartial (I := I) (M := M) g α i (v n) y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
              (chartAtlasPOU I M) α (v n).toFun y * ψ y
          ∂(volume : Measure EuclN))) atTop
      (𝓝 ((∑ i : Fin (Module.finrank ℝ E),
          ⟪principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support,
            chartPushedWeakPartialLp (I := I) (M := M) g α i
              (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h⟫_ℝ) +
        ⟪massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support,
          chartPushedLpFromLp (I := I) (M := M) g α
            (H1ComplToLp (I := I) (M := M) g u_h)⟫_ℝ)) := h_lhs_sum_tendsto
    rw [h_seq_eq] at h_lhs_lim
    exact tendsto_nhds_unique h_lhs_lim h_rhs_tendsto
  rw [general_lhs_principal_eq_sum_inner (I := I) (M := M) g α hψ hψ_cs hψ_support u_h,
    general_lhs_mass_eq_inner (I := I) (M := M) g α hψ hψ_cs hψ_support u_h]
  exact h_LHS_eq_RHS_lim

end LaplacianDomainVariationalIdentityIntegralForm
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Variational/IntegralIdentity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Chart/VariationalData.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainChartData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearSmooth
open DifferentialGeometry.Analysis.Laplacian.ChartPulledIntegralContinuity
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentityIntegralForm
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private noncomputable def extChartAtSymmGlobal (α : M) : E → M := by
  classical
  exact (extChartAt I α).target.piecewise
    (fun y : E => (extChartAt I α).symm y)
    (fun _ : E => α)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
private lemma extChartAtSymmGlobal_eq_on_target (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    extChartAtSymmGlobal (I := I) (M := M) α y = (extChartAt I α).symm y := by
  classical
  change (extChartAt I α).target.piecewise
    (fun y : E => (extChartAt I α).symm y)
    (fun _ : E => α) y = _
  rw [Set.piecewise_eq_of_mem _ _ _ hy]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
private lemma extChartAtSymmGlobal_measurable (α : M) :
    Measurable (extChartAtSymmGlobal (I := I) (M := M) α) := by
  classical
  unfold extChartAtSymmGlobal
  exact ContinuousOn.measurable_piecewise
    (continuousOn_extChartAt_symm (I := I) α)
    continuousOn_const
    (DifferentialGeometry.Integral.Measure.measurableSet_extChartAt_target
      (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma chartPushedRaw_measurable (α : M) {F : M → ℝ}
    (hF_meas : Measurable F) :
    Measurable (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F) := by
  classical
  have h_extSymm_meas : Measurable (extChartAtSymmGlobal (I := I) (M := M) α) :=
    extChartAtSymmGlobal_measurable (I := I) (M := M) α
  have h_comp : Measurable
      (fun y : EuclN =>
        F (extChartAtSymmGlobal (I := I) (M := M) α
          ((toEuclidean (E := E)).symm y))) :=
    hF_meas.comp (h_extSymm_meas.comp
      (toEuclidean (E := E)).symm.continuous.measurable)
  have hCT_meas : MeasurableSet
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α
  have h_piecewise :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F =
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α).piecewise
          (fun y : EuclN =>
            F (extChartAtSymmGlobal (I := I) (M := M) α
              ((toEuclidean (E := E)).symm y)))
          (fun _ : EuclN => (0 : ℝ)) := by
    funext y
    by_cases hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
        (I := I) (M := M) α F hy]
      have h_toE_symm_in : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
        rcases hy with ⟨w, hw_target, hwy⟩
        have h_eq : (toEuclidean (E := E)).symm y = w := by
          rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
        rw [h_eq]; exact hw_target
      rw [extChartAtSymmGlobal_eq_on_target (I := I) (M := M) α h_toE_symm_in]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
      rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
        (I := I) (M := M) α F hy]
  rw [h_piecewise]
  exact Measurable.piecewise hCT_meas h_comp measurable_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma lintegral_chartLocalMeasure_le_lintegral_riemannianVolumeMeasure
    (g : SmoothRiemannianMetric I M) (α : M)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(chartLocalMeasure (I := I) g α) ≤
      ∫⁻ x, F x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set Ftilde : M → ℝ≥0∞ := (chartAt H α).source.indicator F with hFtilde_def
  have hFtilde_meas : Measurable Ftilde := hF.indicator (chartAt H α).open_source.measurableSet
  have hFtilde_zero_off : ∀ x, x ∉ (chartAt H α).source → Ftilde x = 0 := fun x hx =>
    Set.indicator_of_notMem hx _
  have h_chart_eq_μ :
      ∫⁻ x, Ftilde x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫⁻ x, Ftilde x ∂(chartLocalMeasure (I := I) g α) := by
    change ∫⁻ x, Ftilde x ∂(riemannianMeasure (I := I) g (chartAtlasPOU I M)) =
      ∫⁻ x, Ftilde x ∂(chartLocalMeasure (I := I) g α)
    exact
      riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hFtilde_meas hFtilde_zero_off
  have h_off_zero :
      (chartLocalMeasure (I := I) g α) ((chartAt H α).source)ᶜ = 0 :=
    chartLocalMeasure_apply_of_disjoint_source (I := I) g α
      ((chartAt H α).open_source.measurableSet.compl)
      disjoint_compl_left
  have h_ae_F_eq_Ftilde : F =ᵐ[chartLocalMeasure (I := I) g α] Ftilde := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_ h_off_zero
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hx' : x ∈ (chartAt H α).sourceᶜ ∨ x ∈ (chartAt H α).source := by
      by_cases h : x ∈ (chartAt H α).source
      · exact Or.inr h
      · exact Or.inl h
    rcases hx' with hxc | hxsrc
    · exact hxc
    · exfalso; apply hx; rw [hFtilde_def, Set.indicator_of_mem hxsrc]
  have h_chartLocal_F_eq_Ftilde :
      ∫⁻ x, F x ∂(chartLocalMeasure (I := I) g α) =
        ∫⁻ x, Ftilde x ∂(chartLocalMeasure (I := I) g α) :=
    MeasureTheory.lintegral_congr_ae h_ae_F_eq_Ftilde
  rw [h_chartLocal_F_eq_Ftilde, ← h_chart_eq_μ]
  refine MeasureTheory.lintegral_mono fun x => ?_
  by_cases hx : x ∈ (chartAt H α).source
  · rw [hFtilde_def, Set.indicator_of_mem hx]
  · rw [hFtilde_def, Set.indicator_of_notMem hx]; exact zero_le

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma lintegral_density_chartPushedRaw_pow_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {F : M → ℝ} (hF_meas : Measurable F) {p : ℝ} (_hp_pos : 0 < p) :
    (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) *
      ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
          ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ p
        ∂(volume : Measure EuclN) ≤
      ∫⁻ x, ‖F x‖ₑ ^ p
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have h_target_meas :
      MeasurableSet (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α
  have h_rewrite :
      ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
            ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ p
          ∂(volume : Measure EuclN) =
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
            ‖F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ ^ p
          ∂(volume : Measure EuclN) := by
    refine MeasureTheory.setLIntegral_congr_fun h_target_meas (fun y hy => ?_)
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α F hy]
  rw [h_rewrite]
  have h_G_meas : Measurable (fun x : M => ‖F x‖ₑ ^ p) :=
    (hF_meas.enorm).pow_const p
  have h_bridge :
      ∫⁻ x, ‖F x‖ₑ ^ p ∂(chartLocalMeasure (I := I) g α) =
      (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ ^ p
          ∂(volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartLocalMeasure_lintegral_eq_chartTargetEuclid
      (I := I) (M := M) g α h_G_meas
  have h_density_eq : ∀ y : EuclN,
      DifferentialGeometry.Integral.Measure.chartDensity g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        densityOnEuclid (I := I) g α y := fun y => rfl
  have h_setLInt_eq :
      ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ ^ p
          ∂(volume : Measure EuclN) =
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
            ‖F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ ^ p
          ∂(volume : Measure EuclN) := by
    refine MeasureTheory.setLIntegral_congr_fun h_target_meas (fun y _ => ?_)
    rw [h_density_eq y]
  rw [h_setLInt_eq] at h_bridge
  rw [← h_bridge]
  exact lintegral_chartLocalMeasure_le_lintegral_riemannianVolumeMeasure
    (I := I) (M := M) g α h_G_meas

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedRaw_memLp_chartPulledWeighted
    (g : SmoothRiemannianMetric I M) (α : M)
    {F : M → ℝ} (hF_meas : Measurable F)
    (hF_memLp : MemLp F 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) := by
  classical
  have h_raw_meas : AEStronglyMeasurable
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F)
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) := by
    exact (chartPushedRaw_measurable (I := I) (M := M) α hF_meas).aestronglyMeasurable
  set μ_w : Measure EuclN :=
    (chartPulledWeightedMeasure (I := I) g α).restrict
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)
  have hCT_meas :
      MeasurableSet (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α
  have h_two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  change eLpNorm (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F) 2 μ_w < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h_two_ne_zero h_two_ne_top h_raw_meas]
  rw [h_two_toReal]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  show ∫⁻ y, ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ) ∂μ_w ≠
    ⊤
  have h_lint_eq :
      ∫⁻ y, ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ) ∂μ_w =
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
            ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
          ∂(volume : Measure EuclN) := by
    change ∫⁻ y, ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
        ∂((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) = _
    unfold chartPulledWeightedMeasure
    rw [show
        ((volume : Measure EuclN).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y)) from
        MeasureTheory.restrict_withDensity hCT_meas _]
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul_non_measurable₀
        ((volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))
        (f := fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        ?_ ?_]
    · simp only [Pi.mul_apply]
    · refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      exact (densityOnEuclid_continuousOn (I := I) g α).aemeasurable
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
          (I := I) (M := M) α).measurableSet
    · refine Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [h_lint_eq]
  have h_c_E_pos : (0 : ℝ≥0∞) <
      (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) := by
    exact_mod_cast DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor_pos
  have h_c_E_ne_zero : (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) ≠
    0 :=
    ne_of_gt h_c_E_pos
  have h_c_E_ne_top : (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) ≠
    ⊤ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor_ennreal_ne_top
  have h_bound :=
    lintegral_density_chartPushedRaw_pow_le (I := I) (M := M) g α (p := 2) hF_meas
      (by norm_num : (0 : ℝ) < 2)
  have h_RHS_lt_top : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) < ⊤ := by
    have h_eLp_lt_top := hF_memLp
    have h_eLp_eq : eLpNorm F 2 (riemannianVolumeMeasure (I := I) (M := M) g) ^ (2 : ℝ) =
        ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h_two_ne_zero h_two_ne_top
        hF_memLp.aestronglyMeasurable]
      rw [h_two_toReal]
      have h2_eq : ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) =
          (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ^ (((1 : ℝ) / 2) * 2) := by
        rw [← ENNReal.rpow_mul]
      rw [h2_eq]
      norm_num
    rw [← h_eLp_eq]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    exact h_eLp_lt_top.ne
  intro h_contra
  rw [h_contra, ENNReal.mul_top h_c_E_ne_zero] at h_bound
  exact absurd h_bound (not_le.mpr h_RHS_lt_top)

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_chartPushedRaw_le
    (g : SmoothRiemannianMetric I M) (α : M)
    {F : M → ℝ} (hF_meas : Measurable F) :
    eLpNorm (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) ≤
      ((DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞))⁻¹ ^ ((1 : ℝ)/2) *
        eLpNorm F 2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set c_E := DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E
  have h_c_E_pos : (0 : ℝ≥0∞) < (c_E : ℝ≥0∞) := by
    exact_mod_cast DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor_pos
  have h_c_E_ne_zero : (c_E : ℝ≥0∞) ≠ 0 := ne_of_gt h_c_E_pos
  have h_c_E_ne_top : (c_E : ℝ≥0∞) ≠ ⊤ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor_ennreal_ne_top
  have h_two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hCT_meas :
      MeasurableSet (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) α
  have h_raw_meas : AEStronglyMeasurable
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F)
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) := by
    exact (chartPushedRaw_measurable (I := I) (M := M) α hF_meas).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h_two_ne_zero h_two_ne_top h_raw_meas]
  rw [h_two_toReal]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h_two_ne_zero h_two_ne_top
    hF_meas.aestronglyMeasurable]
  rw [h_two_toReal]
  have h_lint_eq :
      ∫⁻ y, ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
        ∂((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) =
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
            ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
          ∂(volume : Measure EuclN) := by
    unfold chartPulledWeightedMeasure
    rw [show
        ((volume : Measure EuclN).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y)) from
        MeasureTheory.restrict_withDensity hCT_meas _]
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul_non_measurable₀
        ((volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))
        (f := fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        ?_ ?_]
    · simp only [Pi.mul_apply]
    · refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      exact (densityOnEuclid_continuousOn (I := I) g α).aemeasurable
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
          (I := I) (M := M) α).measurableSet
    · refine Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [h_lint_eq]
  have h_bound :=
    lintegral_density_chartPushedRaw_pow_le (I := I) (M := M) g α (p := 2) hF_meas
      (by norm_num : (0 : ℝ) < 2)
  have h_div : ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
        ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
          ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure EuclN) ≤
      (c_E : ℝ≥0∞)⁻¹ *
        ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have h_inv_mul : (c_E : ℝ≥0∞)⁻¹ * ((c_E : ℝ≥0∞) *
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
            ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
              ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
            ∂(volume : Measure EuclN)) =
        ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
            ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
              ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
            ∂(volume : Measure EuclN) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel h_c_E_ne_zero h_c_E_ne_top, one_mul]
    calc ∫⁻ y in _, _ ∂_
        = (c_E : ℝ≥0∞)⁻¹ * ((c_E : ℝ≥0∞) *
            ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α,
                ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
                  ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
                ∂(volume : Measure EuclN)) := h_inv_mul.symm
      _ ≤ (c_E : ℝ≥0∞)⁻¹ * ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
          gcongr
  have h_pow_le : (∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
        ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
          ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α F y‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure EuclN)) ^ ((1 : ℝ) / 2) ≤
      ((c_E : ℝ≥0∞)⁻¹ *
        ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ∂(riemannianVolumeMeasure (I := I) (M := M) g))
        ^ ((1 : ℝ) / 2) :=
    ENNReal.rpow_le_rpow h_div (by positivity)
  refine h_pow_le.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)]

noncomputable def chartPushedRawLpFromLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)) :=
  (chartPushedRaw_memLp_chartPulledWeighted (I := I) (M := M) g α
    (Lp.stronglyMeasurable F).measurable (Lp.memLp F)).toLp _

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRawLpFromLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ((chartPushedRawLpFromLp (I := I) (M := M) g α F :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        ((F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) := by
  unfold chartPushedRawLpFromLp
  exact MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRawLpFromLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {F : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {F_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto F atTop (𝓝 F_lim)) :
    Tendsto (fun n => chartPushedRawLpFromLp (I := I) (M := M) g α (F n))
      atTop (𝓝 (chartPushedRawLpFromLp (I := I) (M := M) g α F_lim)) := by
  classical
  have h_norm_tendsto :
      Tendsto (fun n => ‖F n - F_lim‖) atTop (𝓝 0) := by
    have h_sub : Tendsto (fun n => F n - F_lim) atTop (𝓝 0) := by
      have := h_tendsto.sub (tendsto_const_nhds (x := F_lim))
      simpa using this
    change Tendsto
      ((fun a : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => ‖a‖) ∘
        fun n => F n - F_lim) atTop (nhds 0)
    simpa only [norm_zero] using
      (continuous_norm.tendsto (0 :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))).comp h_sub
  have h_two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_eLpNorm_eq : ∀ n,
      eLpNorm (((F n - F_lim) : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) =
      ENNReal.ofReal ‖F n - F_lim‖ := by
    intro n
    rw [Lp.norm_def]
    rw [ENNReal.ofReal_toReal
      ((Lp.memLp (F n - F_lim)).eLpNorm_lt_top.ne)]
  have h_eLpNorm_tendsto :
      Tendsto (fun n => eLpNorm (((F n - F_lim) : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
    have h_funeq : (fun n =>
        eLpNorm (((F n - F_lim) : Lp ℝ 2 _) : M → ℝ) 2
          (riemannianVolumeMeasure (I := I) (M := M) g)) =
        (fun n => ENNReal.ofReal ‖F n - F_lim‖) := funext h_eLpNorm_eq
    rw [h_funeq]
    have h_comp := (ENNReal.continuous_ofReal.tendsto 0).comp h_norm_tendsto
    simp only [Function.comp_def, ENNReal.ofReal_zero] at h_comp
    exact h_comp
  have h_aeEq : ∀ n, (((F n - F_lim) : Lp ℝ 2 _) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x -
        ((F_lim : Lp ℝ 2 _) : M → ℝ) x) := by
    intro n
    have := MeasureTheory.Lp.coeFn_sub (F n) F_lim
    filter_upwards [this] with x hx
    exact hx
  have h_diff_tendsto :
      Tendsto (fun n => eLpNorm
        (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
    have h_funeq : (fun n => eLpNorm
        (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) =
      (fun n => eLpNorm (((F n - F_lim) : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)) := by
      funext n
      exact MeasureTheory.eLpNorm_congr_ae (h_aeEq n).symm
    rw [h_funeq]
    exact h_eLpNorm_tendsto
  have h_meas : ∀ n, Measurable (fun x : M => ((F n : Lp ℝ 2 _) : M → ℝ) x -
      ((F_lim : Lp ℝ 2 _) : M → ℝ) x) := fun n =>
    ((Lp.stronglyMeasurable (F n)).measurable).sub
      (Lp.stronglyMeasurable F_lim).measurable
  have h_chart_eLp_tendsto :
      Tendsto (fun n =>
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x)) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))) atTop (𝓝 0) := by
    set c := ((DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞))⁻¹ ^
      ((1 : ℝ)/2)
      with hc_def
    have h_const_tendsto :
        Tendsto (fun n => c *
          eLpNorm
            (fun x : M => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x) 2
            (riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
      have h_c_ne_top : c ≠ ⊤ := by
        rw [hc_def]
        refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
        exact ENNReal.inv_ne_top.mpr
          (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor_ennreal_ne_zero
            (E := E))
      have h := ENNReal.Tendsto.const_mul (a := c) (b := 0) h_diff_tendsto (Or.inr h_c_ne_top)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_const_tendsto
      (fun _ => zero_le)
      (fun n => eLpNorm_chartPushedRaw_le (I := I) (M := M) g α (h_meas n))
  rw [tendsto_iff_dist_tendsto_zero]
  have h_dist_eq : ∀ n,
      dist (chartPushedRawLpFromLp (I := I) (M := M) g α (F n))
          (chartPushedRawLpFromLp (I := I) (M := M) g α F_lim) =
        ENNReal.toReal (eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
            (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x)) 2
          ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))) := by
    intro n
    rw [dist_eq_norm, Lp.norm_def]
    have h_sub_aeEq := MeasureTheory.Lp.coeFn_sub
      (chartPushedRawLpFromLp (I := I) (M := M) g α (F n))
      (chartPushedRawLpFromLp (I := I) (M := M) g α F_lim)
    have h_coe_n := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α (F n)
    have h_coe_lim := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α F_lim
    have h_diff_ae : (((chartPushedRawLpFromLp (I := I) (M := M) g α (F n) -
            chartPushedRawLpFromLp (I := I) (M := M) g α F_lim) :
            Lp ℝ 2 _) : EuclN → ℝ) =ᵐ[
          (chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x) := by
      filter_upwards [h_sub_aeEq, h_coe_n, h_coe_lim] with y hy_sub hy_n hy_lim
      rw [hy_sub, Pi.sub_apply, hy_n, hy_lim]
      unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
      by_cases hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α
      · simp [hy]
      · simp [hy]
    rw [MeasureTheory.eLpNorm_congr_ae h_diff_ae]
  rw [show (fun n =>
      dist (chartPushedRawLpFromLp (I := I) (M := M) g α (F n))
        (chartPushedRawLpFromLp (I := I) (M := M) g α F_lim)) =
    (fun n => ENNReal.toReal (eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)))) from funext h_dist_eq]
  have h_toReal_tendsto :
      Tendsto (fun n => ENNReal.toReal (eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x - ((F_lim : Lp ℝ 2 _) : M → ℝ) x)) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)))) atTop (𝓝 0) := by
    have h_comp := (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ⊤)).comp
      h_chart_eLp_tendsto
    change Tendsto (ENNReal.toReal ∘ fun n => eLpNorm
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        (fun x => ((F n : Lp ℝ 2 _) : M → ℝ) x -
          ((F_lim : Lp ℝ 2 _) : M → ℝ) x)) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) atTop (nhds 0)
    exact h_comp
  exact h_toReal_tendsto

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPulledIntegralCLM_density_ψ_smoothToLp_eq_setIntegral
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)
    (v : SmoothScalar g) :
    chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothToLp (I := I) (M := M) g v) =
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α v.toFun y *
          ψ y ∂(volume : Measure EuclN) := by
  classical
  have h_clm : chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothToLp (I := I) (M := M) g v) =
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        v.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          (densityOnEuclid (I := I) g α y * ψ y) ∂(volume : Measure EuclN) :=
    chartPulledIntegralCLM_smoothToLp (I := I) (M := M) g α
      (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
      (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
      (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
      v
  rw [h_clm]
  refine MeasureTheory.setIntegral_congr_fun
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet (fun y hy => ?_)
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
    (I := I) (M := M) α v.toFun hy]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma psi_memLp_chartPulledWeighted
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :
    MemLp ψ 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) :=
  continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (I := I) (M := M) g α hψ.continuous hψ_cs hψ_support

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma setIntegral_density_eq_integral_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (f ψ : EuclN → ℝ) :
    ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y * f y * ψ y
      ∂(volume : Measure EuclN) =
    ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α, f y * ψ y
      ∂(chartPulledWeightedMeasure (I := I) g α) := by
  classical
  have h_meas_chartTarget :
      MeasurableSet (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  rw [show ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * f y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * (f y * ψ y)
        ∂(volume : Measure EuclN) from by
      refine MeasureTheory.setIntegral_congr_fun h_meas_chartTarget (fun y _hy => ?_)
      ring]
  rw [← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (I := I) (M := M) g α (fun y => f y * ψ y)]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma setIntegral_density_G_psi_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)
    (G : Lp ℝ 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) :
    ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        ((G : EuclN → ℝ) y) * ψ y ∂(volume : Measure EuclN) =
      @inner ℝ _ _
        ((psi_memLp_chartPulledWeighted
          (I := I) (M := M) g α hψ hψ_cs hψ_support).toLp ψ) G := by
  classical
  rw [setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
    ((G : EuclN → ℝ)) ψ]
  rw [L2.inner_def
    ((psi_memLp_chartPulledWeighted (I := I) (M := M) g α
      hψ hψ_cs hψ_support).toLp ψ) G]
  have hae_psi : ((psi_memLp_chartPulledWeighted (I := I) (M := M) g α
      hψ hψ_cs hψ_support).toLp ψ : Lp ℝ 2 _) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)] ψ :=
    MemLp.coeFn_toLp _
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hae_psi] with y hy_psi
  rw [hy_psi]
  rw [show @inner ℝ _ _ (ψ y) ((G : EuclN → ℝ) y) =
      ((G : EuclN → ℝ) y) * ψ y from RCLike.inner_apply _ _]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRaw_aeEq_of_aeEq
    (g : SmoothRiemannianMetric I M) (α : M)
    {f₁ f₂ : M → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h_ae : f₁ =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] f₂) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f₁ =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f₂ := by
  classical
  set d : M → ℝ := fun x => f₁ x - f₂ x with hd_def
  have hd_meas : Measurable d := hf₁.sub hf₂
  have hd_ae_zero : d =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] (fun _ => (0 : ℝ)) := by
    filter_upwards [h_ae] with x hx
    change f₁ x - f₂ x = 0
    rw [hx, sub_self]
  have h_lint_d_zero : ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    have h_eq : (fun x : M => ‖d x‖ₑ ^ (2 : ℝ)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] (fun _ : M => (0 : ℝ≥0∞)) := by
      filter_upwards [hd_ae_zero] with x hx
      rw [hx]; simp
    rw [MeasureTheory.lintegral_congr_ae h_eq]; simp
  have h_bound :=
    lintegral_density_chartPushedRaw_pow_le (I := I) (M := M) g α
      (F := d) hd_meas (p := 2) (by norm_num)
  rw [h_lint_d_zero] at h_bound
  have h_c_E_pos : (0 : ℝ≥0∞) <
      (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) := by
    exact_mod_cast DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor_pos
  have h_c_E_ne_zero :
      (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) ≠ 0 :=
    ne_of_gt h_c_E_pos
  have h_set_lint_zero :
      ∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
          ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure EuclN) = 0 := by
    have h_mul_eq : (DifferentialGeometry.Analysis.Sobolev.Chart.euclideanHaarFactor E : ℝ≥0∞) *
        (∫⁻ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
            ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ ^ (2 : ℝ)
          ∂(volume : Measure EuclN)) = 0 := le_antisymm h_bound (zero_le)
    rcases mul_eq_zero.mp h_mul_eq with hzero | hzero
    · exact absurd hzero h_c_E_ne_zero
    · exact hzero
  have h_chartTarget_meas :
      MeasurableSet (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  have h_density_pos_ae :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)),
      ENNReal.ofReal (densityOnEuclid (I := I) g α y) > 0 := by
    rw [ae_restrict_iff' h_chartTarget_meas]
    refine Filter.Eventually.of_forall fun y hy => ?_
    exact ENNReal.ofReal_pos.mpr (densityOnEuclid_pos (I := I) g α hy)
  have h_aestrong :
      AEMeasurable (fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
          ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ ^ (2 : ℝ))
      ((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) := by
    refine AEMeasurable.mul ?_ ?_
    · refine (ENNReal.measurable_ofReal.comp_aemeasurable ?_)
      exact (densityOnEuclid_continuousOn (I := I) g α).aemeasurable
        h_chartTarget_meas
    · refine AEMeasurable.pow_const ?_ _
      exact (chartPushedRaw_measurable (I := I) (M := M) α hd_meas).enorm.aemeasurable
  have h_integrand_ae_zero :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)),
      ENNReal.ofReal (densityOnEuclid (I := I) g α y) *
        ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ ^ (2 : ℝ) = 0 :=
    (MeasureTheory.lintegral_eq_zero_iff' h_aestrong).mp h_set_lint_zero
  have h_chartPushed_d_zero :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)),
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y = 0 := by
    filter_upwards [h_integrand_ae_zero, h_density_pos_ae] with y hy h_pos
    rcases mul_eq_zero.mp hy with h | h
    · exact absurd h h_pos.ne'
    · have h_enorm_zero : ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ =
        0 := by
        have : (‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ) ^ (2 : ℝ) =
            ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d y‖ₑ ^ (2 : ℝ) := rfl
        rw [this] at h
        have h_two_pos : (0 : ℝ) < 2 := by norm_num
        have h_rpow := ENNReal.rpow_eq_zero_iff.mp h
        rcases h_rpow with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2 (by norm_num)
      exact (enorm_eq_zero (a := DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α d
        y)).mp h_enorm_zero
  have h_abs_cts :
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) ≪
      (volume : Measure EuclN).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) := by
    unfold chartPulledWeightedMeasure
    rw [show ((volume : Measure EuclN).withDensity
        (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) =
        ((volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      from MeasureTheory.restrict_withDensity h_chartTarget_meas _]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have h_chartPushed_d_zero_w :=
    h_abs_cts.ae_le h_chartPushed_d_zero
  filter_upwards [h_chartPushed_d_zero_w] with y hy
  by_cases h_in_chart : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α d h_in_chart] at hy
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α f₁ h_in_chart]
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α f₂ h_in_chart]
    rw [hd_def] at hy
    linarith [sub_eq_zero.mp hy]
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α f₁ h_in_chart]
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α f₂ h_in_chart]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPulledIntegralCLM_density_ψ_eq_setIntegral
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α)
    (F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support) F =
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((chartPushedRawLpFromLp (I := I) (M := M) g α F :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) y *
          ψ y ∂(volume : Measure EuclN) := by
  classical
  obtain ⟨v, h_v_tendsto⟩ :=
    DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom.exists_smooth_approx_seq_lp
      (I := I) (M := M) g F
  have h_LHS_tendsto :
      Tendsto (fun n =>
        chartPulledIntegralCLM (I := I) (M := M) g α
          (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
          (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
          (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
          (smoothToLp (I := I) (M := M) g (v n))) atTop
      (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support) F)) :=
    chartPulledIntegralCLM_tendsto (I := I) (M := M) g α
      (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
      (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
      (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
      h_v_tendsto
  have h_smooth_case : ∀ n,
      chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothToLp (I := I) (M := M) g (v n)) =
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α (v n).toFun y *
          ψ y ∂(volume : Measure EuclN) := fun n =>
    chartPulledIntegralCLM_density_ψ_smoothToLp_eq_setIntegral
      (I := I) (M := M) g α hψ hψ_cs hψ_support (v n)
  have h_aeEq : ∀ n,
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothToLp (I := I) (M := M) g (v n)) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α (v n).toFun := by
    intro n
    have h_coe := chartPushedRawLpFromLp_coeFn (I := I) (M := M) g α
      (smoothToLp (I := I) (M := M) g (v n))
    have h_smoothLp_aeEq :
        ((smoothToLp (I := I) (M := M) g (v n) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] (v n).toFun :=
      MemLp.coeFn_toLp (v n).memLp_two
    have h_bridge := chartPushedRaw_aeEq_of_aeEq (I := I) (M := M) g α
      (Lp.stronglyMeasurable _).measurable
      ((v n).smooth.continuous.measurable)
      h_smoothLp_aeEq
    exact h_coe.trans h_bridge
  have h_RHS_v_n_eq : ∀ n,
      ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α (v n).toFun y *
          ψ y ∂(volume : Measure EuclN) =
        ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          ((chartPushedRawLpFromLp (I := I) (M := M) g α
            (smoothToLp (I := I) (M := M) g (v n)) :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) y *
          ψ y ∂(volume : Measure EuclN) := by
    intro n
    rw [setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α (v n).toFun) ψ]
    rw [setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothToLp (I := I) (M := M) g (v n)) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) ψ]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(h_aeEq n).symm] with y hy
    rw [hy]
  have h_inner_v_n : ∀ n,
      chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothToLp (I := I) (M := M) g (v n)) =
      @inner ℝ _ _
        ((psi_memLp_chartPulledWeighted
          (I := I) (M := M) g α hψ hψ_cs hψ_support).toLp ψ)
        (chartPushedRawLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g (v n))) := by
    intro n
    rw [h_smooth_case n, h_RHS_v_n_eq n]
    rw [setIntegral_density_G_psi_eq_inner (I := I) (M := M) g α
      hψ hψ_cs hψ_support (chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothToLp (I := I) (M := M) g (v n)))]
  rw [setIntegral_density_G_psi_eq_inner (I := I) (M := M) g α
    hψ hψ_cs hψ_support (chartPushedRawLpFromLp (I := I) (M := M) g α F)]
  have h_chartPushedRaw_tendsto :
      Tendsto (fun n => chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothToLp (I := I) (M := M) g (v n))) atTop
      (𝓝 (chartPushedRawLpFromLp (I := I) (M := M) g α F)) :=
    chartPushedRawLpFromLp_tendsto (I := I) (M := M) g α h_v_tendsto
  have h_inner_tendsto : Tendsto (fun n => @inner ℝ _ _
      ((psi_memLp_chartPulledWeighted (I := I) (M := M) g α hψ hψ_cs hψ_support).toLp ψ)
      (chartPushedRawLpFromLp (I := I) (M := M) g α
        (smoothToLp (I := I) (M := M) g (v n)))) atTop
    (𝓝 (@inner ℝ _ _
      ((psi_memLp_chartPulledWeighted (I := I) (M := M) g α hψ hψ_cs hψ_support).toLp ψ)
      (chartPushedRawLpFromLp (I := I) (M := M) g α F))) := by
    have h_inner_cont :
        Continuous (fun G => @inner ℝ _ _
          ((psi_memLp_chartPulledWeighted (I := I) (M := M) g α hψ hψ_cs hψ_support).toLp ψ)
          G) := continuous_const.inner continuous_id
    exact (h_inner_cont.tendsto _).comp h_chartPushedRaw_tendsto
  have h_LHS_eq_inner_seq : (fun n =>
      chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (smoothToLp (I := I) (M := M) g (v n))) =
      (fun n => @inner ℝ _ _
        ((psi_memLp_chartPulledWeighted (I := I) (M := M) g α hψ hψ_cs hψ_support).toLp ψ)
        (chartPushedRawLpFromLp (I := I) (M := M) g α
          (smoothToLp (I := I) (M := M) g (v n)))) := funext h_inner_v_n
  rw [h_LHS_eq_inner_seq] at h_LHS_tendsto
  exact tendsto_nhds_unique h_LHS_tendsto h_inner_tendsto

omit [NeZero (Module.finrank ℝ E)] in
theorem hasWeakPartialDeriv_chartPushedWeakPartialLp_on_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (u_h : H1Compl g) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (((chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
       ) : EuclN → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  classical
  intro φ hφ_smooth hφ_cs hφ_support
  have hΩ_open :
      IsOpen (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  obtain ⟨δ, hδ_pos, hδ_subset⟩ :
      ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (tsupport φ) ⊆
        DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α :=
    hφ_cs.exists_cthickening_subset_open hΩ_open hφ_support
  set Ω' : Set EuclN := Metric.thickening δ (tsupport φ) with hΩ'_def
  set K : Set EuclN := Metric.cthickening δ (tsupport φ) with hK_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have hK_compact : IsCompact K := hφ_cs.cthickening
  have hΩ'_subset_K : Ω' ⊆ K := Metric.thickening_subset_cthickening δ (tsupport φ)
  have hK_in : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α := hδ_subset
  have h_tsupport_in_Ω' : tsupport φ ⊆ Ω' :=
    Metric.self_subset_thickening hδ_pos _
  have h_local :=
    hasWeakPartialDeriv_chartPushedWeakPartialLp_on_compact
      (I := I) (M := M) g α j u_h hΩ'_open hK_compact hΩ'_subset_K hK_in
  have h_identity := h_local φ hφ_smooth hφ_cs h_tsupport_in_Ω'
  set f := DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
    (chartAtlasPOU I M) α
    ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) with hf_def
  set g_chart := ((chartPushedWeakPartialLp (I := I) (M := M) g α j
    (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
   ) : EuclN → ℝ) with hg_chart_def
  have h_chartTarget_meas :
      MeasurableSet (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := hΩ_open.measurableSet
  have hΩ'_meas : MeasurableSet Ω' := hΩ'_open.measurableSet
  have hΩ'_subset_chartTarget : Ω' ⊆
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α := hΩ'_subset_K.trans hK_in
  have h_fderiv_zero : ∀ x ∉ tsupport φ, fderiv ℝ φ x = 0 := by
    intro x hx
    have h_compl_open : IsOpen ((tsupport φ)ᶜ) :=
      (isClosed_tsupport _).isOpen_compl
    have hx_in_compl : x ∈ (tsupport φ)ᶜ := hx
    have hφ_zero_neighborhood : ∀ᶠ y in 𝓝 x, φ y = 0 := by
      filter_upwards [h_compl_open.mem_nhds hx_in_compl] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hφ_const_zero : fderiv ℝ φ x = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hφ_zero_neighborhood] with y hy
      rw [hy]
    rw [hφ_const_zero]
    simp
  have h_LHS_eq :
      ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
      ∫ x in Ω', f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
    rw [show ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α).indicator
            (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) x
        from by
      refine (MeasureTheory.setIntegral_congr_fun h_chartTarget_meas (fun x hx => ?_)).symm
      rw [Set.indicator_of_mem hx]]
    rw [show ∫ x in Ω', f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        ∫ x in Ω', (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α).indicator
            (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) x from by
      refine (MeasureTheory.setIntegral_congr_fun hΩ'_meas (fun x hx => ?_)).symm
      rw [Set.indicator_of_mem (hΩ'_subset_chartTarget hx)]]
    have h_outside_Ω' : ∀ x ∈ (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) \ Ω',
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α).indicator
          (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) x = 0 := by
      intro x ⟨hx_in_chart, hx_notin_Ω'⟩
      rw [Set.indicator_of_mem hx_in_chart]
      have hx_notin_tsupport : x ∉ tsupport φ := fun hx => hx_notin_Ω' (h_tsupport_in_Ω' hx)
      rw [h_fderiv_zero x hx_notin_tsupport]
      simp
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (f := _)
      (s := Ω')]
    · rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (f := _)
      (s := DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      intro x hx
      by_cases hx_in_chart : x ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α
      · exact absurd hx_in_chart hx
      · rw [Set.indicator_of_notMem hx_in_chart]
    intro x hx
    by_cases hx_in_chart : x ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α
    · exact h_outside_Ω' x ⟨hx_in_chart, hx⟩
    · rw [Set.indicator_of_notMem hx_in_chart]
  have h_RHS_eq :
      ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        g_chart x * φ x =
      ∫ x in Ω', g_chart x * φ x := by
    rw [show ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          g_chart x * φ x =
        ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α).indicator
            (fun x => g_chart x * φ x) x
        from by
      refine (MeasureTheory.setIntegral_congr_fun h_chartTarget_meas (fun x hx => ?_)).symm
      rw [Set.indicator_of_mem hx]]
    rw [show ∫ x in Ω', g_chart x * φ x =
        ∫ x in Ω', (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α).indicator
            (fun x => g_chart x * φ x) x from by
      refine (MeasureTheory.setIntegral_congr_fun hΩ'_meas (fun x hx => ?_)).symm
      rw [Set.indicator_of_mem (hΩ'_subset_chartTarget hx)]]
    have h_outside_Ω' : ∀ x ∈ (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) \ Ω',
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α).indicator
          (fun x => g_chart x * φ x) x = 0 := by
      intro x ⟨hx_in_chart, hx_notin_Ω'⟩
      rw [Set.indicator_of_mem hx_in_chart]
      have hx_notin_tsupport : x ∉ tsupport φ := fun hx => hx_notin_Ω' (h_tsupport_in_Ω' hx)
      have hφ_x_zero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx_notin_tsupport
      rw [hφ_x_zero, mul_zero]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (f := _)
      (s := Ω')]
    · rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (f := _)
      (s := DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)]
      intro x hx
      by_cases hx_in_chart : x ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α
      · exact absurd hx_in_chart hx
      · rw [Set.indicator_of_notMem hx_in_chart]
    intro x hx
    by_cases hx_in_chart : x ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α
    · exact h_outside_Ω' x ⟨hx_in_chart, hx⟩
    · rw [Set.indicator_of_notMem hx_in_chart]
  rw [h_LHS_eq, h_RHS_eq]
  exact h_identity

noncomputable def chartBilinearH1ComplDataOfLaplacianDomain
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    ChartBilinearH1ComplData (I := I) (M := M) g α where
  uChart :=
    ((chartPushedLpFromLp (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h) :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) : EuclN → ℝ)
  fChart :=
    ((chartPushedRawLpFromLp (I := I) (M := M) g α
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) : EuclN → ℝ)
  weakPartial := fun i =>
    ((chartPushedWeakPartialLp (I := I) (M := M) g α i
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
      Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))) : EuclN → ℝ)
  u_chart_memLp_weighted :=
    Lp.memLp (chartPushedLpFromLp (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h))
  f_chart_memLp_weighted :=
    Lp.memLp (chartPushedRawLpFromLp (I := I) (M := M) g α
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))
  weak_partial_locally_memLp := fun i K hK hK_in =>
    chartPushedWeakPartialLp_locally_memLp (I := I) (M := M) g α i u_h hK hK_in
  weak_partial_isWeakPartial := fun i => by
    have h_base := hasWeakPartialDeriv_chartPushedWeakPartialLp_on_chartTarget
      (I := I) (M := M) g α i u_h
    intro φ hφ_smooth hφ_cs hφ_support
    have h_id := h_base φ hφ_smooth hφ_cs hφ_support
    have h_coeFn := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h)
    have h_meas : MeasurableSet
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) :=
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
        (I := I) (M := M) α).measurableSet
    have h_w_abs : (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) ≪
        (volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) := by
      unfold chartPulledWeightedMeasure
      rw [show ((volume : Measure EuclN).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        from MeasureTheory.restrict_withDensity h_meas _]
      exact MeasureTheory.withDensity_absolutelyContinuous _ _
    have h_v_abs_w :
        (volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) ≪
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) := by
      intro A hA
      unfold chartPulledWeightedMeasure at hA
      rw [show ((volume : Measure EuclN).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α) =
          ((volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)).withDensity
            (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        from MeasureTheory.restrict_withDensity h_meas _] at hA
      rw [MeasureTheory.withDensity_apply_eq_zero'
        (μ := (volume : Measure EuclN).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))
        (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((densityOnEuclid_continuousOn (I := I) g α).aemeasurable h_meas))] at hA
      rw [Measure.restrict_apply' h_meas]
      rw [Measure.restrict_apply' h_meas] at hA
      refine MeasureTheory.measure_mono_null ?_ hA
      intro y ⟨hy_A, hy_chart⟩
      refine ⟨⟨?_, hy_A⟩, hy_chart⟩
      have h_pos : 0 < densityOnEuclid (I := I) g α y :=
        densityOnEuclid_pos (I := I) g α hy_chart
      exact (ENNReal.ofReal_pos.mpr h_pos).ne'
    have h_coeFn_vol : ((chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h)) : EuclN → ℝ) =ᵐ[
          (volume : Measure EuclN).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α)]
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) :=
      h_v_abs_w.ae_le h_coeFn
    have h_int_eq :
        ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          ((chartPushedLpFromLp (I := I) (M := M) g α
            (H1ComplToLp (I := I) (M := M) g u_h) :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
        ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) x *
            (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h_coeFn_vol] with x hx
      rw [hx]
    change ∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α,
        ((chartPushedLpFromLp (I := I) (M := M) g α
          (H1ComplToLp (I := I) (M := M) g u_h) :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))) : EuclN → ℝ) x *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α,
        ((chartPushedWeakPartialLp (I := I) (M := M) g α i
          (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
          Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))) : EuclN → ℝ) x * φ x
    rw [h_int_eq]
    exact h_id
  variational_identity := by
    intro ψ hψ hψ_cs hψ_support
    have h_integralForm := laplacianDomain_variational_identity
      (I := I) (M := M) g α hu_h hψ hψ_cs hψ_support
    have h_partA := chartPulledIntegralCLM_density_ψ_eq_setIntegral
      (I := I) (M := M) g α hψ hψ_cs hψ_support
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h)
    rw [h_partA] at h_integralForm
    have h_u_chart_ae := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
      (H1ComplToLp (I := I) (M := M) g u_h)
    rw [setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) ψ] at h_integralForm
    have h_LHS_mass_eq :
        ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
            (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) y * ψ y
          ∂(chartPulledWeightedMeasure (I := I) g α) =
        ∫ y in DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α,
          ((chartPushedLpFromLp (I := I) (M := M) g α
            (H1ComplToLp (I := I) (M := M) g u_h) :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                (I := I) (M := M) α))) : EuclN → ℝ) y * ψ y
          ∂(chartPulledWeightedMeasure (I := I) g α) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h_u_chart_ae] with y hy
      rw [hy]
    rw [h_LHS_mass_eq] at h_integralForm
    rw [← setIntegral_density_eq_integral_weighted (I := I) (M := M) g α
      ((chartPushedLpFromLp (I := I) (M := M) g α
        (H1ComplToLp (I := I) (M := M) g u_h) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) ψ] at h_integralForm
    exact h_integralForm

lemma chartBilinearH1ComplData_of_laplacianDomain_u_chart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h).uChart =
      ((chartPushedLpFromLp (I := I) (M := M) g α
        (H1ComplToLp (I := I) (M := M) g u_h) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) := rfl

lemma chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h).weakPartial i =
      ((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) := rfl

lemma chartBilinearH1ComplData_of_laplacianDomain_f_chart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h).fChart =
      ((chartPushedRawLpFromLp (I := I) (M := M) g α
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))) : EuclN → ℝ) := rfl

end LaplacianDomainChartData
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/LaplacianDomain/Chart/VariationalData.lean ======
