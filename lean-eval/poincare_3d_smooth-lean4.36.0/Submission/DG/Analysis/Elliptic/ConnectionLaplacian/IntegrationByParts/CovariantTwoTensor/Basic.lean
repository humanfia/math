-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/DirichletPairing.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/CovariantTwoTensor/Pointwise.lean, DifferentialGeometry/Analysis/Integration/L2/Tensor/InnerSectionSmoothness.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/CovariantDerivative.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/LoweredCovariantDerivative.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/SecondOrder/Basic.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/CovariantTwoTensor/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Bridge.Metric
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Submission.DG.Geometry.Metric.TensorInner.TensorRS.Riemannian
import Submission.DG.Geometry.Metric.PointwiseInner.MetricLowering
import Submission.DG.Analysis.Integration.L2.SmoothSections.Defs
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.FrameTrace
import Submission.DG.Geometry.Connection.DivergenceCovariantTrace
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Iterates
import Submission.DG.Geometry.Curvature.Bochner.WeitzenbockIdentity
import Submission.DG.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.Support
import Submission.DG.Geometry.Operator.Gradient.MetricSharpSmoothness
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/DirichletPairing.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise)


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T v : SmoothCcTensor g r s) :
    tensorL2Inner (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s T).toFun
        (covGrad (I := I) (M := M) g r s v).toFun =
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold tensorL2Inner
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro x
  change tensorInnerPointwise (I := I) (M := M) g r (s + 1) x
      (TensorRSSpace.toModel
        ((covGrad (I := I) (M := M) g r s T).toSection x))
      (TensorRSSpace.toModel
        ((covGrad (I := I) (M := M) g r s v).toSection x)) =
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
  exact (tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad
    (I := I) (M := M) g r s T v x).symm

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/DirichletPairing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/CovariantTwoTensor/Pointwise.lean ======
section


open DifferentialGeometry.TensorMetric (covariantTensorInnerPointwise lowerAllUpperIndices
  lowerAllUpperIndices_apply modelInnerAt modelInnerAt_apply tensorInnerPointwise)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.TensorRSNabla
    DifferentialGeometry.TensorMetricLowering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_liftedTensorSection_zero_eq_apply_unit_reindex
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun x : M => TensorRSSpace 0 s I x)⟯)
    (y : M) (u : Fin (0 + s) → E) :
    Tensor0SSpace.toModel (liftedTensorSection (I := I) (M := M) g 0 s S y) u =
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from S y)
            (Tensor0SSpace.ofModel
              (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))))
        (fun j : Fin s => u (Fin.natAdd 0 j)) := by
  rw [toModel_liftedTensorSection]
  rw [lowerAllUpperIndices_apply]
  rw [separableFormAt_zero]
  rw [toModel_tensorRS_apply (I := I) (M := M) 0 s y (S y)
    (Tensor0SSpace.ofModel
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)))]
  rw [Tensor0SSpace.toModel_ofModel]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem tensorInnerPointwise_covDeriv_eq_tensorInnerPointwise_0s_lowered_two
    (g : SmoothRiemannianMetric I M)
    (W S : SmoothCcTensor g 0 2) (x : M) (a b : TangentSpace I x) :
    tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g 0 2 W x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x a)))
        (TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g 0 2 S x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x b))) =
      covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
        (Tensor0SSpace.toModel
          (loweredCovDerivAt (I := I) (M := M) g 0 2 W.toSection x a))
        (Tensor0SSpace.toModel
          (loweredCovDerivAt (I := I) (M := M) g 0 2 S.toSection x b)) := by
  unfold tensorInnerPointwise
  rw [show lowerAllUpperIndices (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g 0 2 W x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x a))) =
      Tensor0SSpace.toModel
        (loweredCovDerivAt (I := I) (M := M) g 0 2 W.toSection x a) from
    (loweredCovDerivAt_eq_lower_tensorCovDerivAt (I := I) (M := M) g W.toSection x a).symm]
  rw [show lowerAllUpperIndices (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g 0 2 S x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x b))) =
      Tensor0SSpace.toModel
        (loweredCovDerivAt (I := I) (M := M) g 0 2 S.toSection x b) from
    (loweredCovDerivAt_eq_lower_tensorCovDerivAt (I := I) (M := M) g S.toSection x b).symm]

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_eq_lowered_orthoFrame_diag_sum_two
    (g : SmoothRiemannianMetric I M)
    (T v : SmoothCcTensor g 0 2) (b : M)
    (B : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y)
    (hB_orth : ∀ i j, g.inner b (B i b) (B j b) = if i = j then (1 : ℝ) else 0) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b =
      ∑ i : Fin (Module.finrank ℝ E),
        covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g b
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g 0 2 T.toSection b (B i b)))
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g 0 2 v.toSection b (B i b))) := by
  classical
  have hB_li : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ E) => B i b) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner b (B k b) (∑ j ∈ fs, c j • B j b) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g.inner b (B k b) (c j • B j b) =
        c j * g.inner b (B k b) (B j b) := by
      intro j _
      rw [(g.inner b (B k b)).map_smul (c j) (B j b), smul_eq_mul]
    rw [Finset.sum_congr rfl h_pull] at h_zero
    have h_pull2 : ∀ j ∈ fs, c j * g.inner b (B k b) (B j b) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [hB_orth k j]
    rw [Finset.sum_congr rfl h_pull2] at h_zero
    rw [Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rw [ite_eq_left rfl, mul_one] at h_zero
      exact h_zero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I b) := by
    rw [Fintype.card_fin]
    rfl
  set tangentFrame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I b) :=
    basisOfLinearIndependentOfCardEqFinrank hB_li hcard with htangentFrame_def
  set frame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    tangentFrame.map
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).toLinearEquiv with hframe_def
  have hframe_eq : ∀ i, frame i =
      tangentSpaceModelContinuousLinearEquiv (I := I) b (B i b) := by
    intro i
    rw [hframe_def]
    rw [Module.Basis.map_apply, htangentFrame_def]
    change tangentSpaceModelContinuousLinearEquiv (I := I) b
        ((basisOfLinearIndependentOfCardEqFinrank hB_li hcard :
          Fin (Module.finrank ℝ E) → TangentSpace I b) i) = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hframe_orth : ∀ i j,
      modelInnerAt (I := I) (M := M) g b (frame i) (frame j) =
        if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hframe_eq i, hframe_eq j, modelInnerAt_apply,
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply,
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply]
    exact hB_orth i j
  rw [tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum
    (I := I) (M := M) g 0 2 T v b frame hframe_orth]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hframe_eq i]
  exact tensorInnerPointwise_covDeriv_eq_tensorInnerPointwise_0s_lowered_two
    (I := I) (M := M) g T v b (B i b) (B i b)

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/CovariantTwoTensor/Pointwise.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/L2/Tensor/InnerSectionSmoothness.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise)
open DifferentialGeometry


noncomputable section


open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Tensor
namespace TensorRSRiemannian

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open DifferentialGeometry.TensorMetricLowering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance tensor0SModelNormedSpace_local {n : ℕ} :
    NormedSpace ℝ (Tensor0SModel n ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace n

private local instance tensor0SModelNormedAddCommGroup_local {n : ℕ} :
    NormedAddCommGroup (Tensor0SModel n ℝ E) := inferInstance


omit [IsManifold I ∞ M] in
lemma contMDiffOn_eval_basisTuple_of_into_tensor0SModel
    {n : ℕ} {U : Set M} {Φ : M → Tensor0SModel n ℝ E}
    (hΦ : ContMDiffOn I 𝓘(ℝ, Tensor0SModel n ℝ E) ∞ Φ U)
    (φ : Fin n → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => Φ b (fun k : Fin n => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (φ k))) U := by
  set evalCLM :
      Tensor0SModel n ℝ E →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
      (fun k : Fin n => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (φ k)) with hevalCLM
  have heq : (fun b : M => Φ b (fun k : Fin n => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (φ k)))
      = fun b : M => evalCLM (Φ b) := by
    funext b
    rfl
  rw [heq]
  exact evalCLM.contMDiff.comp_contMDiffOn hΦ


theorem chartTensorInnerPointwise_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (r s : ℕ)
    (T S : M → TensorRSModel r s ℝ E)
    (hT : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b (T b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hS : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b (S b))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => chartTensorInnerPointwise
        (I := I) (M := M) g α r s b (T b) (S b))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hsmooth :
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => chartTensorInnerPointwise0s
          (I := I) (M := M) (r + s) g α b
            (loweredCompose (I := I) (M := M) g r s α b (T b))
            (loweredCompose (I := I) (M := M) g r s α b (S b)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
    chartTensorInnerPointwise_0s_contMDiffOn_smooth_args
      (I := I) (M := M) g α (r + s)
      (fun b => loweredCompose (I := I) (M := M) g r s α b (T b))
      (fun b => loweredCompose (I := I) (M := M) g r s α b (S b))
      (fun φ => contMDiffOn_eval_basisTuple_of_into_tensor0SModel
        (I := I) (M := M) hT φ)
      (fun φ => contMDiffOn_eval_basisTuple_of_into_tensor0SModel
        (I := I) (M := M) hS φ)
  exact hsmooth


theorem chartLocal_contMDiff_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T S : ∀ y : M, TensorRSSpace r s I y) (α : M)
    (hTα : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b)))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hSα : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        tensorInnerPointwise (I := I) (M := M) g r s b
          (TensorRSSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
            (T b))
          (TensorRSSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
            (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hbridge : ∀ b ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b))
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)) =
      chartTensorInnerPointwise (I := I) (M := M) g α r s b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b))
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)) := by
    intro b hb
    exact tensorInnerPointwise_bridge_identity
      (I := I) (M := M) g α r s hb _ _
  refine ContMDiffOn.congr ?_ hbridge
  exact chartTensorInnerPointwise_contMDiffOn
    (I := I) (M := M) g α r s
    (fun b : M => TensorRSSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
        (T b))
    (fun b : M => TensorRSSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
        (S b))
    hTα hSα

end TensorRSRiemannian
end Tensor
end DifferentialGeometry

namespace TensorRSBundle

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorMetricLowering
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance tensor0SModelNormedSpace_local {n : ℕ} :
    NormedSpace ℝ (Tensor0SModel n ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace n


theorem contMDiff_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T S : ∀ y : M, TensorRSSpace r s I y)
    (hT_charts : ∀ α : M, ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b)))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hS_charts : ∀ α : M, ContMDiffOn I 𝓘(ℝ, Tensor0SModel (r + s) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g r s α b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (T b))
        (TensorRSSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
          (S b))) := by
  intro b
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) b).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ b
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) b).baseSet :=
    (trivializationAt E (TangentSpace I) b).open_baseSet
  have hLocal :=
    DifferentialGeometry.Tensor.TensorRSRiemannian.chartLocal_contMDiff_inner_of_smooth_sections
      (I := I) (M := M) g r s T S b (hT_charts b) (hS_charts b)
  exact hLocal.contMDiffAt (hOpen.mem_nhds hb_base)

end TensorRSBundle

namespace DifferentialGeometry
namespace Tensor

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetricLowering
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem tensorInnerPointwise_contMDiff_of_mdiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      (fun x : M => TensorRSSpace r s I x)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel (T b))
        (TensorRSSpace.toModel (S b))) :=
  TensorRSBundle.contMDiff_inner_of_smooth_sections
    (I := I) (M := M) g r s
    (fun b : M => T b) (fun b : M => S b)
    (fun α : M =>
      TensorMetricLowering.contMDiffOn_loweredCompose
        (I := I) (M := M) g r s T α)
    (fun α : M =>
      TensorMetricLowering.contMDiffOn_loweredCompose
        (I := I) (M := M) g r s S α)


theorem tensorInnerPointwise_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel (S.toSection b))
        (TensorRSSpace.toModel (T.toSection b))) :=
  tensorInnerPointwise_contMDiff_of_mdiff
    (I := I) (M := M) g r s S.toSection T.toSection

end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/L2/Tensor/InnerSectionSmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/CovariantDerivative.lean ======
section


open DifferentialGeometry.TensorMetric (covariantTensorInnerPointwise tensorInnerPointwise)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def tensorInnerScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯) :
    M → ℝ :=
  fun y => tensorInnerPointwise (I := I) (M := M) g r s y
    (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp]
lemma tensorInnerScalar_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (y : M) :
    tensorInnerScalar (I := I) (M := M) g r s W S y =
      tensorInnerPointwise (I := I) (M := M) g r s y
        (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y)) := rfl

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [SigmaCompactSpace M] in
lemma tangentSectionAction_tensorInnerScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tangentSectionAction (I := I) V
        (tensorInnerScalar (I := I) (M := M) g r s W S) x =
      covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
          (Tensor0SSpace.toModel
            (liftedTensorSection (I := I) (M := M) g r s S x))
        + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
          (Tensor0SSpace.toModel
            (liftedTensorSection (I := I) (M := M) g r s W x))
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))) := by
  rw [tangentSectionAction_def]
  exact tensorInnerPointwise_hasMFDerivAt_metricCompatible
    (I := I) (M := M) g r s W S x (V x)

omit [CompleteSpace E] in
theorem integral_tensorInner_tangentAction_add_smul_divergence_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hWS : ContMDiff I 𝓘(ℝ) ∞
      (tensorInnerScalar (I := I) (M := M) g r s W S)) :
    ∫ x, (covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s S x))
          + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s W x))
            (Tensor0SSpace.toModel
              (loweredCovDerivAt (I := I) (M := M) g r s S x (V x)))
          + tensorInnerScalar (I := I) (M := M) g r s W S x
            * divergenceG (I := I) g V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  classical
  have hV_cs : HasCompactSupport (V : ∀ x, TangentSpace I x) :=
    HasCompactSupport.of_compactSpace _
  have hIBP := integral_tangentSectionAction_eq_neg_integral_smul_divergence
    (I := I) (M := M) g (f := tensorInnerScalar (I := I) (M := M) g r s W S)
    hWS V hV_cs
  have hLeibniz : ∀ x : M,
      tangentSectionAction (I := I) V
          (tensorInnerScalar (I := I) (M := M) g r s W S) x =
        covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s S x))
          + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s W x))
            (Tensor0SSpace.toModel
              (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))) :=
    fun x => tangentSectionAction_tensorInnerScalar
      (I := I) (M := M) g r s W S V x
  have hLHS :
      ∫ x, tangentSectionAction (I := I) V
            (tensorInnerScalar (I := I) (M := M) g r s W S) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, (covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
                (Tensor0SSpace.toModel
                  (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
                (Tensor0SSpace.toModel
                  (liftedTensorSection (I := I) (M := M) g r s S x))
              + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
                (Tensor0SSpace.toModel
                  (liftedTensorSection (I := I) (M := M) g r s W x))
                (Tensor0SSpace.toModel
                  (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hLeibniz)
  have hsum :
      ∫ x, (covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (Tensor0SSpace.toModel
                (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g r s S x))
            + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g r s W x))
              (Tensor0SSpace.toModel
                (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, tensorInnerScalar (I := I) (M := M) g r s W S x
              * divergenceG (I := I) g V x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [← hLHS]; exact hIBP
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hAB_cont : Continuous
      (tangentSectionAction (I := I) V
        (tensorInnerScalar (I := I) (M := M) g r s W S)) :=
    (tangentSectionAction_contMDiff (I := I) V hWS).continuous
  have hAB_int : Integrable
      (fun x : M => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (Tensor0SSpace.toModel
                (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g r s S x))
            + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g r s W x))
              (Tensor0SSpace.toModel
                (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous
        (fun x : M => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (Tensor0SSpace.toModel
                (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g r s S x))
            + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
              (Tensor0SSpace.toModel
                (liftedTensorSection (I := I) (M := M) g r s W x))
              (Tensor0SSpace.toModel
                (loweredCovDerivAt (I := I) (M := M) g r s S x (V x)))) := by
      refine hAB_cont.congr (fun x => ?_)
      rw [tangentSectionAction_def]
      exact tensorInnerPointwise_hasMFDerivAt_metricCompatible
        (I := I) (M := M) g r s W S x (V x)
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC_int : Integrable
      (fun x : M => tensorInnerScalar (I := I) (M := M) g r s W S x
        * divergenceG (I := I) g V x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hf_cont : Continuous (tensorInnerScalar (I := I) (M := M) g r s W S) :=
      hWS.continuous
    have hdiv_cont : Continuous (divergenceG (I := I) g V) :=
      (divergence_g_contMDiff (I := I) g V).continuous
    exact (hf_cont.mul hdiv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hAB_int hC_int, hsum]
  ring

omit [CompleteSpace E] in
theorem integral_tensorInner_covDeriv_integrationByParts
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hWS : ContMDiff I 𝓘(ℝ) ∞
      (tensorInnerScalar (I := I) (M := M) g r s W S))
    (hWcov_int : Integrable
      (fun x : M => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
        (Tensor0SSpace.toModel
          (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s S x)))
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hScov_int : Integrable
      (fun x : M => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s W x))
        (Tensor0SSpace.toModel
          (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x, covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
          (Tensor0SSpace.toModel
            (liftedTensorSection (I := I) (M := M) g r s W x))
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g r s S x (V x)))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s S x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)
        - ∫ x, tensorInnerScalar (I := I) (M := M) g r s W S x
              * divergenceG (I := I) g V x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hC_int : Integrable
      (fun x : M => tensorInnerScalar (I := I) (M := M) g r s W S x
        * divergenceG (I := I) g V x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hf_cont : Continuous (tensorInnerScalar (I := I) (M := M) g r s W S) :=
      hWS.continuous
    have hdiv_cont : Continuous (divergenceG (I := I) g V) :=
      (divergence_g_contMDiff (I := I) g V).continuous
    exact (hf_cont.mul hdiv_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcombined := integral_tensorInner_tangentAction_add_smul_divergence_eq_zero
    (I := I) (M := M) g r s W S V hWS
  set A : M → ℝ := fun x => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
    (Tensor0SSpace.toModel
      (loweredCovDerivAt (I := I) (M := M) g r s W x (V x)))
    (Tensor0SSpace.toModel
      (liftedTensorSection (I := I) (M := M) g r s S x)) with hA_def
  set B : M → ℝ := fun x => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
    (Tensor0SSpace.toModel
      (liftedTensorSection (I := I) (M := M) g r s W x))
    (Tensor0SSpace.toModel
      (loweredCovDerivAt (I := I) (M := M) g r s S x (V x))) with hB_def
  set C : M → ℝ := fun x => tensorInnerScalar (I := I) (M := M) g r s W S x
    * divergenceG (I := I) g V x with hC_def
  have hcombined' :
      ∫ x, (A x + B x + C x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := hcombined
  have hsplitAB :
      ∫ x, (A x + B x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        (∫ x, A x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          ∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_add hWcov_int hScov_int
  have hsplitABC :
      ∫ x, (A x + B x + C x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        (∫ x, (A x + B x) ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          ∫ x, C x ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_add (hWcov_int.add hScov_int) hC_int
  rw [hsplitABC, hsplitAB] at hcombined'
  linarith [hcombined']

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/CovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/LoweredCovariantDerivative.lean ======
section


open DifferentialGeometry.TensorMetric (covariantTensorInnerPointwise)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
    CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def loweredCovDerivAlongVFraw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Π y : M, Tensor0SSpace (r + s) I y :=
  fun y => loweredCovDerivAt (I := I) (M := M) g r s S y (X y)

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma loweredCovDerivAlongVFraw_eq_covApply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    loweredCovDerivAlongVFraw (I := I) (M := M) g r s S X =
      covApply (tensor0SCovariantDerivative I M (r + s) (LeviCivita (I := I) g))
        (fun y : M => X y)
        (liftedTensorSection (I := I) (M := M) g r s S) := by
  funext y
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma loweredCovDerivAlongVFraw_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun z : M => Tensor0SSpace (r + s) I z) y
        (loweredCovDerivAlongVFraw (I := I) (M := M) g r s S X y)) := by
  classical
  set cov := tensor0SCovariantDerivative I M (r + s) (LeviCivita (I := I) g)
    with hcov_def
  have hLift : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E))
      ((∞ : WithTop ℕ∞) + 1)
      (fun y : M => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun z : M => Tensor0SSpace (r + s) I z) y
        (liftedTensorSection (I := I) (M := M) g r s S y)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact liftedTensorSection_contMDiff (I := I) (M := M) g r s S
  have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (X y)) :=
    X.contMDiff
  have hOn : ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun z : M => Tensor0SSpace (r + s) I z) y
        (covApply cov (fun y : M => X y)
          (liftedTensorSection (I := I) (M := M) g r s S) y)) Set.univ :=
    covApply_contMDiffOn (cov := cov) hX hLift
  rw [loweredCovDerivAlongVFraw_eq_covApply]
  rw [← contMDiffOn_univ]
  exact hOn

omit [CompactSpace M] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma loweredCovDerivAlongVFraw_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {y : M}
    (hy : y ∉ tsupport (fun b : M => TensorRSSpace.toModel (S b))) :
    loweredCovDerivAlongVFraw (I := I) (M := M) g r s S X y = 0 := by
  classical
  set cov := tensor0SCovariantDerivative I M (r + s) (LeviCivita (I := I) g)
    with hcov_def
  have hS_eq : (fun b : M => TensorRSSpace.toModel (S b)) =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hy
  rw [Filter.eventuallyEq_iff_exists_mem] at hS_eq
  obtain ⟨V, hV_nhds, hV_eq⟩ := hS_eq
  obtain ⟨U, hUV, hU_open, hyU⟩ := mem_nhds_iff.mp hV_nhds
  have hLift_zero : ∀ b ∈ U,
      liftedTensorSection (I := I) (M := M) g r s S b = 0 := by
    intro b hbU
    have h_model_zero : TensorRSSpace.toModel (S b) = 0 := by
      have := hV_eq (hUV hbU); simpa using this
    have hS_b_zero : S b = 0 := by
      have : TensorRSSpace.toModel (S b) =
          TensorRSSpace.toModel (0 : TensorRSSpace r s I b) := by
        rw [h_model_zero, TensorRSSpace.toModel_zero]
      exact TensorRSSpace.toModel_injective this
    rw [liftedTensorSection_apply, hS_b_zero, TensorRSSpace.toModel_zero, map_zero]
    rfl
  have hLift_diff_y : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E))
      (fun z : M => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun w : M => Tensor0SSpace (r + s) I w) z
        (liftedTensorSection (I := I) (M := M) g r s S z)) y :=
    ((liftedTensorSection_contMDiff (I := I) (M := M) g r s S) y).mdifferentiableAt
      (by simp)
  have hcov_zero : cov.toFun
      (liftedTensorSection (I := I) (M := M) g r s S) y = 0 := by
    have hU_nhds : U ∈ 𝓝 y := hU_open.mem_nhds hyU
    have hzero_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E))
        (fun z : M => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
          (E := fun w : M => Tensor0SSpace (r + s) I w) z
          (0 : Tensor0SSpace (r + s) I z)) y :=
      mdifferentiableAt_zeroSection (𝕜 := ℝ)
        (F := Tensor0SModel (r + s) ℝ E)
        (E := fun w : M => Tensor0SSpace (r + s) I w) (IB := I)
    have hT_eq : ∀ᶠ z in 𝓝 y,
        liftedTensorSection (I := I) (M := M) g r s S z =
          (fun w : M => (0 : Tensor0SSpace (r + s) I w)) z :=
      Filter.Eventually.mono (Filter.eventually_of_mem hU_nhds (fun z hz => hz))
        (fun z hz => hLift_zero z hz)
    have h_eq : cov.toFun (liftedTensorSection (I := I) (M := M) g r s S) y =
        cov.toFun (fun z : M => (0 : Tensor0SSpace (r + s) I z)) y :=
      cov.isCovariantDerivativeOn.congr_of_eventuallyEq hLift_diff_y hzero_diff
        (Filter.univ_mem) hT_eq
    rw [h_eq]
    exact congrArg (fun φ => φ y) cov.zero
  change loweredCovDerivAt (I := I) (M := M) g r s S y (X y) = 0
  rw [loweredCovDerivAt_def]
  change cov.toFun (liftedTensorSection (I := I) (M := M) g r s S) y (X y) = 0
  rw [hcov_zero]
  rfl

omit [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
lemma loweredCovDerivAlongVFraw_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (hS_cc : HasCompactSupport (fun b : M => TensorRSSpace.toModel (S b)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    HasCompactSupport (fun y : M => Tensor0SSpace.toModel
      (loweredCovDerivAlongVFraw (I := I) (M := M) g r s S X y)) := by
  classical
  refine HasCompactSupport.of_support_subset_isCompact hS_cc ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hynot
  apply hy
  rw [loweredCovDerivAlongVFraw_eq_zero_off_tsupport (I := I) (M := M) g r s S X hynot,
    Tensor0SSpace.toModel_zero]

def loweredCovDerivAlongVF
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; Tensor0SModel (r + s) ℝ E, (fun x : M => Tensor0SSpace (r + s) I x)⟯ :=
  ContMDiffSection.mk
    (fun y : M => loweredCovDerivAlongVFraw (I := I) (M := M) g r s S X y)
    (loweredCovDerivAlongVFraw_contMDiff (I := I) (M := M) g r s S X)

omit [CompactSpace M] [I.Boundaryless] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] lemma loweredCovDerivAlongVF_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    loweredCovDerivAlongVF (I := I) (M := M) g r s S X y =
      loweredCovDerivAt (I := I) (M := M) g r s S y (X y) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma tensorInnerScalar_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯) :
    ContMDiff I 𝓘(ℝ) ∞
      (tensorInnerScalar (I := I) (M := M) g r s W S) :=
  DifferentialGeometry.Tensor.tensorInnerPointwise_contMDiff_of_mdiff
    (I := I) (M := M) g r s W S

omit [CompleteSpace E] in
theorem integral_tensorInner_covDeriv_combined_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∫ x, (covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g r s W V x))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s S x))
          + covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s W x))
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g r s S V x))
          + tensorInnerScalar (I := I) (M := M) g r s W S x
            * divergenceG (I := I) g V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
  integral_tensorInner_tangentAction_add_smul_divergence_eq_zero
    (I := I) (M := M) g r s W S V
    (tensorInnerScalar_contMDiff (I := I) (M := M) g r s W S)

omit [CompleteSpace E] in
theorem integral_tensorInner_covDeriv_split_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hWcov_int : Integrable
      (fun x : M => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
        (Tensor0SSpace.toModel
          (loweredCovDerivAlongVF (I := I) (M := M) g r s W V x))
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s S x)))
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hScov_int : Integrable
      (fun x : M => covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s W x))
        (Tensor0SSpace.toModel
          (loweredCovDerivAlongVF (I := I) (M := M) g r s S V x)))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x, covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
          (Tensor0SSpace.toModel
            (liftedTensorSection (I := I) (M := M) g r s W x))
          (Tensor0SSpace.toModel
            (loweredCovDerivAlongVF (I := I) (M := M) g r s S V x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g r s W V x))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g r s S x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)
        - ∫ x, tensorInnerScalar (I := I) (M := M) g r s W S x
              * divergenceG (I := I) g V x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
  integral_tensorInner_covDeriv_integrationByParts (I := I) (M := M) g r s W S V
    (tensorInnerScalar_contMDiff (I := I) (M := M) g r s W S)
    hWcov_int hScov_int

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/FirstOrder/LoweredCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/SecondOrder/Basic.lean ======
section


open DifferentialGeometry.TensorMetric (covariantTensorInnerPointwise lowerAllUpperIndices)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.TensorRSNabla
    DifferentialGeometry.TensorMetricLowering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def covDerivAlongVFraw
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Π y : M, TensorRSSpace 0 2 I y :=
  covApply (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g))
    (fun y : M => B y) (fun y : M => T y)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma covDerivAlongVFraw_apply
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    covDerivAlongVFraw (I := I) (M := M) g T B y =
      (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
        (fun y : M => T y) y (B y) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma covDerivAlongVFraw_contMDiff
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) y
        (covDerivAlongVFraw (I := I) (M := M) g T B y)) := by
  classical
  set cov := tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g) with hcov_def
  have hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E))
      ((∞ : WithTop ℕ∞) + 1)
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) y (T y)) := by
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]
    exact T.contMDiff
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (B y)) :=
    B.contMDiff
  have hOn : ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) y
        (covApply cov (fun y : M => B y) (fun y : M => T y) y)) Set.univ :=
    covApply_contMDiffOn (cov := cov) hB hT
  rw [← contMDiffOn_univ]
  exact hOn

def covDerivAlongVFSection
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯ :=
  ContMDiffSection.mk
    (fun y : M => covDerivAlongVFraw (I := I) (M := M) g T B y)
    (covDerivAlongVFraw_contMDiff (I := I) (M := M) g T B)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] lemma covDerivAlongVFSection_apply
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    covDerivAlongVFSection (I := I) (M := M) g T B y =
      (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
        (fun y : M => T y) y (B y) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma covDerivAlongVFSection_lowered_eq
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    lowerAllUpperIndices (I := I) (M := M) g 0 2 y
        (TensorRSSpace.toModel (covDerivAlongVFSection (I := I) (M := M) g T B y)) =
      Tensor0SSpace.toModel (loweredCovDerivAt (I := I) (M := M) g 0 2 T y (B y)) := by
  rw [(loweredCovDerivAt_eq_lower_tensorCovDerivAt
    (I := I) (M := M) g T y (B y))]
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma toModel_liftedTensorSection_covDerivAlongVFSection
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    Tensor0SSpace.toModel
        (liftedTensorSection (I := I) (M := M) g 0 2
          (covDerivAlongVFSection (I := I) (M := M) g T B) y) =
      Tensor0SSpace.toModel (loweredCovDerivAt (I := I) (M := M) g 0 2 T y (B y)) := by
  rw [toModel_liftedTensorSection]
  exact covDerivAlongVFSection_lowered_eq (I := I) (M := M) g T B y

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma covDerivAlong_covDerivAlongVFSection_eq
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    covDerivAlongVFSection (I := I) (M := M) g
        (covDerivAlongVFSection (I := I) (M := M) g T B) B y =
      tensorSecondCovDeriv (I := I) g 0 2
          (fun b : M => B b) (fun b : M => B b) (fun b : M => T b) y +
        (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
          (fun b : M => T b) y
          ((LeviCivita (I := I) g).toFun (fun b : M => B b) y (B y)) := by
  rw [tensorSecondCovDeriv_def]
  change (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
      (covApply (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g))
        (fun b : M => B b) (fun b : M => T b)) y (B y) = _
  rw [show tensorCov (I := I) g 0 2 =
      tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g) from rfl]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma toModel_loweredCovDerivAlongVF_covDerivAlongVFSection_eq
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.toModel
        (loweredCovDerivAlongVF (I := I) (M := M) g 0 2
          (covDerivAlongVFSection (I := I) (M := M) g T B) B x) =
      lowerAllUpperIndices (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel
          (tensorSecondCovDeriv (I := I) g 0 2
            (fun b : M => B b) (fun b : M => B b) (fun b : M => T b) x +
          (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
            (fun b : M => T b) x
            ((LeviCivita (I := I) g).toFun (fun b : M => B b) x (B x)))) := by
  rw [loweredCovDerivAlongVF_apply]
  rw [loweredCovDerivAt_eq_lower_tensorCovDerivAt (I := I) (M := M) g
    (covDerivAlongVFSection (I := I) (M := M) g T B) x (B x)]
  congr 1
  exact congrArg TensorRSSpace.toModel
    (covDerivAlong_covDerivAlongVFSection_eq (I := I) (M := M) g T B x)

theorem integral_secondOrder_combined_eq_zero
    (g : SmoothRiemannianMetric I M)
    (T v : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∫ x, (covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g 0 2
                (covDerivAlongVFSection (I := I) (M := M) g T B) B x))
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g 0 2 v x))
          + covariantTensorInnerPointwise (I := I) (M := M) (0 + 2) g x
            (Tensor0SSpace.toModel
              (liftedTensorSection (I := I) (M := M) g 0 2
                (covDerivAlongVFSection (I := I) (M := M) g T B) x))
            (Tensor0SSpace.toModel
              (loweredCovDerivAlongVF (I := I) (M := M) g 0 2 v B x))
          + tensorInnerScalar (I := I) (M := M) g 0 2
              (covDerivAlongVFSection (I := I) (M := M) g T B) v x
            * divergenceG (I := I) g B x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
  integral_tensorInner_covDeriv_combined_eq_zero (I := I) (M := M) g 0 2
    (covDerivAlongVFSection (I := I) (M := M) g T B) v B

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma covDerivAlong_secondOrder_eq_fixedFrame_summand
    (g : SmoothRiemannianMetric I M)
    (T : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    covDerivAlongVFSection (I := I) (M := M) g
        (covDerivAlongVFSection (I := I) (M := M) g T B) B b -
      (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
        (fun y : M => T y) b
        (covApply (LeviCivita (I := I) g) (fun y : M => B y) (fun y : M => B y) b) =
      (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
          (covApply (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g))
            (fun y : M => B y) (fun y : M => T y)) b (B b) -
        (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
          (fun y : M => T y) b
          ((LeviCivita (I := I) g).toFun (fun y : M => B y) b (B b)) := rfl

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/SecondOrder/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/CovariantTwoTensor/Basic.lean ======
section


open DifferentialGeometry.TensorMetric (modelInnerAt modelInnerAt_apply tensorInnerPointwise
  tensorInnerPointwise_add_left tensorInnerPointwise_smul_left)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.TensorRSNabla
    DifferentialGeometry.TensorMetricLowering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def dirichletForm
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M) :
    TangentSpace I b →ₗ[ℝ] ℝ where
  toFun X := tensorInnerPointwise (I := I) (M := M) g 0 2 b
    (TensorRSSpace.toModel (tensorCovDerivAt (I := I) (M := M) g 0 2 T b X))
    (TensorRSSpace.toModel (v.toSection b))
  map_add' X Y := by
    have hcov : tensorCovDerivAt (I := I) (M := M) g 0 2 T b (X + Y) =
        tensorCovDerivAt (I := I) (M := M) g 0 2 T b X +
          tensorCovDerivAt (I := I) (M := M) g 0 2 T b Y := by
      change (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
          (fun y : M => T.toSection y) b (X + Y) = _
      rw [ContinuousLinearMap.map_add]
      rfl
    rw [hcov, TensorRSSpace.toModel_add, tensorInnerPointwise_add_left]
  map_smul' c X := by
    have hcov : tensorCovDerivAt (I := I) (M := M) g 0 2 T b (c • X) =
        c • tensorCovDerivAt (I := I) (M := M) g 0 2 T b X := by
      change (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
          (fun y : M => T.toSection y) b (c • X) = _
      rw [ContinuousLinearMap.map_smul]
      rfl
    rw [hcov, TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left]
    rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma dirichletForm_apply
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M)
    (X : TangentSpace I b) :
    dirichletForm (I := I) (M := M) g T v b X =
      tensorInnerPointwise (I := I) (M := M) g 0 2 b
        (TensorRSSpace.toModel (tensorCovDerivAt (I := I) (M := M) g 0 2 T b X))
        (TensorRSSpace.toModel (v.toSection b)) := rfl

def dirichletVF
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M) :
    TangentSpace I b :=
  metricSharp (I := I) g b (dirichletForm (I := I) (M := M) g T v b)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_dirichletVF
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M)
    (X : TangentSpace I b) :
    g.inner b (dirichletVF (I := I) (M := M) g T v b) X =
      dirichletForm (I := I) (M := M) g T v b X := by
  rw [dirichletVF]
  exact inner_metricSharp (I := I) g b (dirichletForm (I := I) (M := M) g T v b) X

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma dirichletForm_chartBasis_component_contMDiffOn
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => dirichletForm (I := I) (M := M) g T v b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  have hcov_section : ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun y : M => TensorRSSpace 0 2 I y) b
        (tensorCovDerivAt (I := I) (M := M) g 0 2 T b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    tensorCovDeriv_chartBasis_contMDiffOn (I := I) (M := M) g 0 2 T α j
  have hcov_lowered : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (0 + 2) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g 0 2 α b
        (TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g 0 2 T b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    TensorMetricLowering.contMDiffOn_loweredCompose_of_section_contMDiffOn
      (I := I) (M := M) g 0 2
      (fun b : M => tensorCovDerivAt (I := I) (M := M) g 0 2 T b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)) α hcov_section
  have hv_lowered : ContMDiffOn I 𝓘(ℝ, Tensor0SModel (0 + 2) ℝ E) ∞
      (fun b : M => loweredCompose (I := I) (M := M) g 0 2 α b
        (TensorRSSpace.toModel (v.toSection b)))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    TensorMetricLowering.contMDiffOn_loweredCompose (I := I) (M := M) g 0 2 v.toSection α
  have hinner : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g 0 2 T b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)))
          (TensorRSSpace.toModel (v.toSection b)))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Tensor.TensorRSRiemannian.chartLocal_contMDiff_inner_of_smooth_sections
      (I := I) (M := M) g 0 2
      (fun b : M => tensorCovDerivAt (I := I) (M := M) g 0 2 T b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (fun b : M => v.toSection b) α hcov_lowered hv_lowered
  have hbase_eq : (trivializationAt E (TangentSpace I) α).baseSet =
      (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source
      (I := I) α
  rw [hbase_eq] at hinner
  refine hinner.congr ?_
  intro b _
  rw [dirichletForm_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma dirichletVF_contMDiff
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E b (dirichletVF (I := I) (M := M) g T v b)) :=
  metricSharp_contMDiff_total (I := I) g
    (cv := fun b : M => dirichletForm (I := I) (M := M) g T v b)
    (fun α j => dirichletForm_chartBasis_component_contMDiffOn
      (I := I) (M := M) g T v α j)

def dirichletVFSection
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ContMDiffSection.mk
    (fun b : M => dirichletVF (I := I) (M := M) g T v b)
    (dirichletVF_contMDiff (I := I) (M := M) g T v)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] lemma dirichletVFSection_apply
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M) :
    dirichletVFSection (I := I) (M := M) g T v b =
      dirichletVF (I := I) (M := M) g T v b := rfl

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma divergence_g_chartBasis_metricTrace_self
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    divergenceG (I := I) g Z b =
      ∑ m : Fin (Module.finrank ℝ E), ∑ n : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g b b m n *
          g.inner b
            ((LeviCivita (I := I) g).toFun Z.toFun b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b m b))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b n b) := by
  classical
  have hb_source : b ∈ (chartAt H b).source := mem_chart_source H b
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) b := by
    rw [mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) b b]
    exact mem_extChartAt_source (I := I) b
  rw [voss_weyl_divergence_formula (I := I) g b Z hb_source]
  rw [localDivergence_eq_coord_covariant_divergence (I := I) g b Z hb_good]
  rw [metricTrace_eq_coord_covariant_divergence (I := I) g b Z hb_good]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [show (∑ i : Fin (Module.finrank ℝ E),
          chartCoeffOnE (I := I) b Z i (extChartAt I b b) *
            ∑ k : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g b i k k (extChartAt I b b)) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g b i k k (extChartAt I b b) *
            chartCoeffOnE (I := I) b Z i (extChartAt I b b) from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [chartChristoffel_symm (I := I) g b k i i]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
lemma divergence_g_eq_smoothOrthoFrame_trace
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    divergenceG (I := I) g Z b =
      ∑ i : Fin (Module.finrank ℝ E),
        g.inner b
          ((LeviCivita (I := I) g).toFun Z.toFun b
            (smoothOrthoFrame (I := I) g b i b))
          (smoothOrthoFrame (I := I) g b i b) := by
  classical
  set L : TangentSpace I b →L[ℝ] TangentSpace I b :=
    (LeviCivita (I := I) g).toFun Z.toFun b with hL_def
  set Hb : TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ :=
    (g.inner b).comp L with hHb_def
  have hHb_apply : ∀ u w : TangentSpace I b, Hb u w = g.inner b (L u) w := by
    intro u w
    rw [hHb_def, ContinuousLinearMap.comp_apply]
  have hB_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner b (smoothOrthoFrame (I := I) g b i b)
        (smoothOrthoFrame (I := I) g b j b) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g b i j
  have htrace := orthonormal_basis_bilin_trace (I := I) g b Hb
    (fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame (I := I) g b i b) hB_orth
  rw [divergence_g_chartBasis_metricTrace_self (I := I) g Z b]
  rw [show (∑ m : Fin (Module.finrank ℝ E), ∑ n : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g b b m n *
            g.inner b (L (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b m b))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) b n b)) =
        ∑ m : Fin (Module.finrank ℝ E), ∑ n : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g b b m n *
            Hb ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) b) m)
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) b) n) from ?_]
  · rw [← htrace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hHb_apply]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hHb_apply, chartBasisVecFiber_self (I := I) b m,
      chartBasisVecFiber_self (I := I) b n, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply]

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma tangentSectionAction_inner_dirichletVF
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    tangentSectionAction (I := I) B
        (fun y : M => g.inner y
          (dirichletVFSection (I := I) (M := M) g T v y) (B y)) b =
      tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (covDerivAlongVFSection (I := I) (M := M) g
              (covDerivAlongVFSection (I := I) (M := M) g T.toSection B) B b))
          (TensorRSSpace.toModel (v.toSection b))
        + tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (covDerivAlongVFSection (I := I) (M := M) g T.toSection B b))
          (TensorRSSpace.toModel
            (covDerivAlongVFSection (I := I) (M := M) g v.toSection B b)) := by
  have hfun : (fun y : M => g.inner y
      (dirichletVFSection (I := I) (M := M) g T v y) (B y)) =
      tensorInnerScalar (I := I) (M := M) g 0 2
        (covDerivAlongVFSection (I := I) (M := M) g T.toSection B) v.toSection := by
    funext y
    rw [dirichletVFSection_apply, inner_dirichletVF, dirichletForm_apply,
      tensorInnerScalar_apply, covDerivAlongVFSection_apply]
    rfl
  rw [show tangentSectionAction (I := I) B
          (fun y : M => g.inner y
            (dirichletVFSection (I := I) (M := M) g T v y) (B y)) =
        tangentSectionAction (I := I) B
          (tensorInnerScalar (I := I) (M := M) g 0 2
            (covDerivAlongVFSection (I := I) (M := M) g T.toSection B)
            v.toSection) from by rw [hfun]]
  rw [tangentSectionAction_tensorInnerScalar (I := I) (M := M) g 0 2
    (covDerivAlongVFSection (I := I) (M := M) g T.toSection B) v.toSection B b]
  rw [tensorInnerPointwise_eq_liftedTensorSection_inner (I := I) (M := M) g 0 2
    (covDerivAlongVFSection (I := I) (M := M) g
      (covDerivAlongVFSection (I := I) (M := M) g T.toSection B) B)
    v.toSection b]
  rw [toModel_liftedTensorSection_covDerivAlongVFSection (I := I) (M := M) g
    (covDerivAlongVFSection (I := I) (M := M) g T.toSection B) B b]
  rw [tensorInnerPointwise_eq_liftedTensorSection_inner (I := I) (M := M) g 0 2
    (covDerivAlongVFSection (I := I) (M := M) g T.toSection B)
    (covDerivAlongVFSection (I := I) (M := M) g v.toSection B) b]
  rw [toModel_liftedTensorSection_covDerivAlongVFSection (I := I) (M := M) g
      T.toSection B b,
    toModel_liftedTensorSection_covDerivAlongVFSection (I := I) (M := M) g
      v.toSection B b]

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma divergence_dirichletVF_summand_eq
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M)
    (i : Fin (Module.finrank ℝ E)) :
    g.inner b
        ((LeviCivita (I := I) g).toFun
          (dirichletVFSection (I := I) (M := M) g T v).toFun b
          (smoothOrthoFrame (I := I) g b i b))
        (smoothOrthoFrame (I := I) g b i b) =
      tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (tensorSecondCovDeriv (I := I) g 0 2
              (smoothOrthoFrame (I := I) g b i) (smoothOrthoFrame (I := I) g b i)
              (fun y : M => T.toSection y) b))
          (TensorRSSpace.toModel (v.toSection b))
        + tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g 0 2 T b
              (smoothOrthoFrame (I := I) g b i b)))
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g 0 2 v b
              (smoothOrthoFrame (I := I) g b i b))) := by
  classical
  set B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y : M => smoothOrthoFrame (I := I) g b i y,
      smoothOrthoFrame_smooth (I := I) g b i⟩ with hB_def
  set Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    dirichletVFSection (I := I) (M := M) g T v with hZ_def
  have hBb : (B : ∀ y, TangentSpace I y) b = smoothOrthoFrame (I := I) g b i b := rfl
  have hleib := leibniz_inner (I := I) g
    (V := fun y : M => Z y) (W := fun y : M => B y)
    Z.contMDiff B.contMDiff
    (x := b) ((B : ∀ y, TangentSpace I y) b)
  have hprod : tangentSectionAction (I := I) B
        (fun y : M => g.inner y (Z y) (B y)) b =
      tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (covDerivAlongVFSection (I := I) (M := M) g
              (covDerivAlongVFSection (I := I) (M := M) g T.toSection B) B b))
          (TensorRSSpace.toModel (v.toSection b))
        + tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (covDerivAlongVFSection (I := I) (M := M) g T.toSection B b))
          (TensorRSSpace.toModel
            (covDerivAlongVFSection (I := I) (M := M) g v.toSection B b)) := by
    simpa only [hZ_def] using
      tangentSectionAction_inner_dirichletVF (I := I) (M := M) g T v B b
  have haccel : g.inner b (Z b)
        ((LeviCivita (I := I) g).toFun (fun y : M => B y) b
          ((B : ∀ y, TangentSpace I y) b)) =
      tensorInnerPointwise (I := I) (M := M) g 0 2 b
        (TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g 0 2 T b
            ((LeviCivita (I := I) g).toFun (fun y : M => B y) b
              ((B : ∀ y, TangentSpace I y) b))))
        (TensorRSSpace.toModel (v.toSection b)) := by
    rw [hZ_def, dirichletVFSection_apply, inner_dirichletVF, dirichletForm_apply]
  have hsummand : g.inner b
        ((LeviCivita (I := I) g).toFun (fun y : M => Z y) b
          ((B : ∀ y, TangentSpace I y) b))
        ((B : ∀ y, TangentSpace I y) b) =
      tangentSectionAction (I := I) B (fun y : M => g.inner y (Z y) (B y)) b
        - g.inner b (Z b)
          ((LeviCivita (I := I) g).toFun (fun y : M => B y) b
            ((B : ∀ y, TangentSpace I y) b)) := by
    rw [tangentSectionAction_def]
    rw [hleib]; ring
  change g.inner b
      ((LeviCivita (I := I) g).toFun (fun y : M => Z y) b
        ((B : ∀ y, TangentSpace I y) b))
      ((B : ∀ y, TangentSpace I y) b) = _
  rw [hsummand, hprod, haccel]
  rw [covDerivAlong_covDerivAlongVFSection_eq (I := I) (M := M) g T.toSection B b,
    TensorRSSpace.toModel_add, tensorInnerPointwise_add_left]
  have haccel_eq :
      (tensorRSCovariantDerivative I M 0 2 (LeviCivita (I := I) g)).toFun
          (fun y : M => T.toSection y) b
          ((LeviCivita (I := I) g).toFun (fun y : M => B y) b (B b)) =
        tensorCovDerivAt (I := I) (M := M) g 0 2 T b
          ((LeviCivita (I := I) g).toFun (fun y : M => B y) b
            ((B : ∀ y, TangentSpace I y) b)) := rfl
  rw [haccel_eq]
  rw [show covDerivAlongVFSection (I := I) (M := M) g T.toSection B b =
        tensorCovDerivAt (I := I) (M := M) g 0 2 T b ((B : ∀ y, TangentSpace I y) b) from rfl,
    show covDerivAlongVFSection (I := I) (M := M) g v.toSection B b =
        tensorCovDerivAt (I := I) (M := M) g 0 2 v b ((B : ∀ y, TangentSpace I y) b) from rfl]
  rw [hBb]
  rw [show (fun y : M => (B : ∀ z : M, TangentSpace I z) y) =
        (fun y : M => smoothOrthoFrame (I := I) g b i y) from rfl]
  ring

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma tensorCovDerivPointwiseInner_eq_smoothOrthoFrame_diag
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g 0 2 T b
              (smoothOrthoFrame (I := I) g b i b)))
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g 0 2 v b
              (smoothOrthoFrame (I := I) g b i b))) := by
  classical
  have hB_orth : ∀ i j, g.inner b
      (smoothOrthoFrame (I := I) g b i b) (smoothOrthoFrame (I := I) g b j b) =
      if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g b i j
  have hB_li : LinearIndependent ℝ
      (fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame (I := I) g b i b) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g.inner b (smoothOrthoFrame (I := I) g b k b)
        (∑ j ∈ fs, c j • smoothOrthoFrame (I := I) g b j b) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs,
        g.inner b (smoothOrthoFrame (I := I) g b k b)
          (c j • smoothOrthoFrame (I := I) g b j b) =
        c j * g.inner b (smoothOrthoFrame (I := I) g b k b)
          (smoothOrthoFrame (I := I) g b j b) := by
      intro j _
      rw [(g.inner b (smoothOrthoFrame (I := I) g b k b)).map_smul
        (c j) (smoothOrthoFrame (I := I) g b j b), smul_eq_mul]
    rw [Finset.sum_congr rfl h_pull] at h_zero
    have h_pull2 : ∀ j ∈ fs,
        c j * g.inner b (smoothOrthoFrame (I := I) g b k b)
          (smoothOrthoFrame (I := I) g b j b) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [hB_orth k j]
    rw [Finset.sum_congr rfl h_pull2] at h_zero
    rw [Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rw [ite_eq_left rfl, mul_one] at h_zero
      exact h_zero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I b) := by
    rw [Fintype.card_fin]
    rfl
  set tangentFrame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I b) :=
    basisOfLinearIndependentOfCardEqFinrank hB_li hcard with htangentFrame_def
  set frame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    tangentFrame.map
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).toLinearEquiv with hframe_def
  have hframe_eq : ∀ i, frame i =
      tangentSpaceModelContinuousLinearEquiv (I := I) b
        (smoothOrthoFrame (I := I) g b i b) := by
    intro i
    rw [hframe_def]
    rw [Module.Basis.map_apply, htangentFrame_def]
    change tangentSpaceModelContinuousLinearEquiv (I := I) b
        ((basisOfLinearIndependentOfCardEqFinrank hB_li hcard :
          Fin (Module.finrank ℝ E) → TangentSpace I b) i) = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hframe_orth : ∀ i j,
      modelInnerAt (I := I) (M := M) g b (frame i) (frame j) =
        if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hframe_eq i, hframe_eq j, modelInnerAt_apply,
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply,
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply]
    exact hB_orth i j
  rw [tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum
    (I := I) (M := M) g 0 2 T v b frame hframe_orth]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hframe_eq i, tangentSpaceModelContinuousLinearEquiv_apply]

omit [CompactSpace M] [SigmaCompactSpace M] in
lemma divergence_dirichletVF_eq
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) (b : M) :
    divergenceG (I := I) g (dirichletVFSection (I := I) (M := M) g T v) b =
      tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b
        + tensorInnerPointwise (I := I) (M := M) g 0 2 b
            (TensorRSSpace.toModel
              (rawTensorConnLap (I := I) g 0 2 (fun y : M => T.toSection y) b))
            (TensorRSSpace.toModel (v.toSection b)) := by
  classical
  rw [divergence_g_eq_smoothOrthoFrame_trace (I := I) g
    (dirichletVFSection (I := I) (M := M) g T v) b]
  rw [Finset.sum_congr rfl (fun i _ =>
    divergence_dirichletVF_summand_eq (I := I) (M := M) g T v b i)]
  rw [Finset.sum_add_distrib]
  rw [← tensorCovDerivPointwiseInner_eq_smoothOrthoFrame_diag (I := I) (M := M) g T v b]
  rw [add_comm]
  congr 1
  rw [rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g 0 2
    (fun y : M => T.toSection y) b]
  rw [show TensorRSSpace.toModel
        (∑ i : Fin (Module.finrank ℝ E),
          tensorSecondCovDeriv (I := I) g 0 2
            (smoothOrthoFrame (I := I) g b i) (smoothOrthoFrame (I := I) g b i)
            (fun y : M => T.toSection y) b) =
      ∑ i : Fin (Module.finrank ℝ E),
        TensorRSSpace.toModel
          (tensorSecondCovDeriv (I := I) g 0 2
            (smoothOrthoFrame (I := I) g b i) (smoothOrthoFrame (I := I) g b i)
            (fun y : M => T.toSection y) b) from ?_]
  · rw [show (∑ i : Fin (Module.finrank ℝ E),
            TensorRSSpace.toModel
              (tensorSecondCovDeriv (I := I) g 0 2
                (smoothOrthoFrame (I := I) g b i) (smoothOrthoFrame (I := I) g b i)
                (fun y : M => T.toSection y) b)) =
          ∑ i : Fin (Module.finrank ℝ E), (1 : ℝ) •
            TensorRSSpace.toModel
              (tensorSecondCovDeriv (I := I) g 0 2
                (smoothOrthoFrame (I := I) g b i) (smoothOrthoFrame (I := I) g b i)
                (fun y : M => T.toSection y) b) from by
      refine Finset.sum_congr rfl (fun i _ => ?_); rw [one_smul]]
    rw [tensorInnerPointwise_sum_left (I := I) (M := M) g 0 2 b Finset.univ _ _ _]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [one_mul]
  · exact map_sum (tensorRSSpaceContinuousLinearEquiv (I := I) 0 2 b)
      (fun i => tensorSecondCovDeriv (I := I) g 0 2
        (smoothOrthoFrame (I := I) g b i) (smoothOrthoFrame (I := I) g b i)
        (fun y : M => T.toSection y) b) Finset.univ

theorem green_first_covGrad_l2Inner_eq_neg_rawTensorConnLap_of_closed
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun
        (covGrad (I := I) (M := M) g 0 2 v).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T).toFun v.toFun := by
  classical
  set μ := riemannianVolumeMeasure (I := I) (M := M) g with hμ_def
  set Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    dirichletVFSection (I := I) (M := M) g T v with hZ_def
  have hZ_cs : HasCompactSupport (Z : ∀ x, TangentSpace I x) :=
    HasCompactSupport.of_compactSpace _
  have hdiv_zero : ∫ b, divergenceG (I := I) g Z b ∂μ = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport (I := I) g Z hZ_cs
  have hpt : ∀ b : M, divergenceG (I := I) g Z b =
      tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b
        + tensorInnerPointwise (I := I) (M := M) g 0 2 b
            (TensorRSSpace.toModel
              (rawTensorConnLap (I := I) g 0 2 (fun y : M => T.toSection y) b))
            (TensorRSSpace.toModel (v.toSection b)) := by
    intro b; rw [hZ_def]; exact divergence_dirichletVF_eq (I := I) (M := M) g T v b
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hdiv_zero
  have hcross_cont : Continuous
      (fun b : M => tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b) := by
    rw [show (fun b : M => tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b) =
          fun b : M => tensorInnerPointwise (I := I) (M := M) g 0 (2 + 1) b
            (TensorRSSpace.toModel ((covGrad (I := I) (M := M) g 0 2 T).toSection b))
            (TensorRSSpace.toModel ((covGrad (I := I) (M := M) g 0 2 v).toSection b)) from by
      funext b
      exact (tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad
        (I := I) (M := M) g 0 2 T v b)]
    exact (tensorInnerScalar_contMDiff (I := I) (M := M) g 0 (2 + 1)
      (covGrad (I := I) (M := M) g 0 2 T).toSection
      (covGrad (I := I) (M := M) g 0 2 v).toSection).continuous
  have hsecond_cont : Continuous
      (fun b : M => tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (rawTensorConnLap (I := I) g 0 2 (fun y : M => T.toSection y) b))
          (TensorRSSpace.toModel (v.toSection b))) := by
    rw [show (fun b : M => tensorInnerPointwise (I := I) (M := M) g 0 2 b
            (TensorRSSpace.toModel
              (rawTensorConnLap (I := I) g 0 2 (fun y : M => T.toSection y) b))
            (TensorRSSpace.toModel (v.toSection b))) =
          fun b : M => tensorInnerPointwise (I := I) (M := M) g 0 2 b
            (TensorRSSpace.toModel
              ((rawTensorConnLapSmooth (I := I) g 0 2 T).toSection b))
            (TensorRSSpace.toModel (v.toSection b)) from by
      funext b
      rw [rawTensorConnLapSmooth_toSection_apply (I := I) g 0 2 T b]]
    exact (tensorInnerScalar_contMDiff (I := I) (M := M) g 0 2
      (rawTensorConnLapSmooth (I := I) g 0 2 T).toSection v.toSection).continuous
  have hcross_int : Integrable
      (fun b : M => tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2 T v b) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hcross_cont (HasCompactSupport.of_compactSpace _)
  have hsecond_int : Integrable
      (fun b : M => tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (rawTensorConnLap (I := I) g 0 2 (fun y : M => T.toSection y) b))
          (TensorRSSpace.toModel (v.toSection b))) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hsecond_cont (HasCompactSupport.of_compactSpace _)
  rw [integral_add hcross_int hsecond_int] at hdiv_zero
  rw [tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
    (I := I) (M := M) g 0 2 T v, ← hμ_def]
  rw [show tensorL2Inner (I := I) (M := M) g 0 2
        (rawTensorConnLapSmooth (I := I) g 0 2 T).toFun v.toFun =
      ∫ b, tensorInnerPointwise (I := I) (M := M) g 0 2 b
          (TensorRSSpace.toModel
            (rawTensorConnLap (I := I) g 0 2 (fun y : M => T.toSection y) b))
          (TensorRSSpace.toModel (v.toSection b)) ∂μ from ?_]
  · linarith [hdiv_zero]
  · unfold tensorL2Inner
    rw [← hμ_def]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun b => ?_))
    simp only [SmoothCcTensor.toFun_apply, rawTensorConnLapSmooth_toSection_apply]

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/IntegrationByParts/CovariantTwoTensor/Basic.lean ======
