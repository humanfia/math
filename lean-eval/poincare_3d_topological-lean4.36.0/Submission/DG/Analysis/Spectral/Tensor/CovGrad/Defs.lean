-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Product/Scalar.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.Variational.PreHilbert
import Submission.DG.Tensor.RSTensor.Reindexing.CovariantSlot

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Product/Scalar.lean ======
section


open DifferentialGeometry.TensorMetric (gramMatrixAt tensorInnerPointwise
  tensorInnerPointwise_add_left tensorInnerPointwise_add_right tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def scalarSmul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w : SmoothCcTensor g r s) : SmoothCcTensor g r s where
  toSection :=
    { toFun := fun x : M => (ζ : M → ℝ) x • w.toSection x
      contMDiff_toFun := by
        exact ContMDiff.smul_section ζ.contMDiff w.toSection.contMDiff }
  hasCompactSupport := by
    classical
    refine HasCompactSupport.of_support_subset_isCompact w.hasCompactSupport ?_
    intro x hx
    rw [Function.mem_support] at hx
    refine subset_tsupport w.toFun ?_
    rw [Function.mem_support]
    intro hw_zero
    apply hx
    change TensorRSSpace.toModel ((ζ : M → ℝ) x • w.toSection x) = 0
    rw [TensorRSSpace.toModel_smul,
      show TensorRSSpace.toModel (w.toSection x) = w.toFun x from rfl, hw_zero,
      smul_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
    [SigmaCompactSpace M] in
@[simp] lemma scalarSmul_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w : SmoothCcTensor g r s) (x : M) :
    (scalarSmul (I := I) (M := M) g r s ζ w).toSection x =
      (ζ : M → ℝ) x • w.toSection x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
lemma scalarSmul_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w : SmoothCcTensor g r s) (x : M) :
    (scalarSmul (I := I) (M := M) g r s ζ w).toFun x =
      (ζ : M → ℝ) x • w.toFun x := by
  rw [SmoothCcTensor.toFun_apply, scalarSmul_toSection_apply,
    TensorRSSpace.toModel_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem tensorCovDerivAt_scalarSmul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w : SmoothCcTensor g r s) (x : M) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g r s
        (scalarSmul (I := I) (M := M) g r s ζ w) x v =
      (ζ : M → ℝ) x • tensorCovDerivAt (I := I) (M := M) g r s w x v +
        (mvfderiv (I := I) (ζ : M → ℝ) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)) •
          w.toSection x := by
  unfold tensorCovDerivAt
  have hpt : (fun y : M => (scalarSmul (I := I) (M := M) g r s ζ w).toSection y) =
      (fun y : M => (ζ : M → ℝ) y) • (fun y : M => w.toSection y) := by
    funext y
    rw [scalarSmul_toSection_apply]
    rfl
  rw [hpt]
  have hζ_mdiff : MDiffAt (fun y : M => (ζ : M → ℝ) y) x :=
    (ζ.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
  have hw_mdiff :=
    (w.toSection.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt (x := x)
  have hcov_leibniz :=
    (tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).isCovariantDerivativeOn.leibniz
      (σ := fun y : M => w.toSection y)
      (g := fun y : M => (ζ : M → ℝ) y)
      (hσ := hw_mdiff)
      (hg := hζ_mdiff)
      (hx := (by trivial : x ∈ (Set.univ : Set M)))
  change (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)).toFun
      ((fun y : M => (ζ : M → ℝ) y) • fun y : M => w.toSection y) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) = _
  rw [hcov_leibniz]
  rw [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]

noncomputable def tensorCovDerivCrossLeft
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
      (mvfderiv (I := I) (ζ : M → ℝ) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) *
        tensorInnerPointwise (I := I) (M := M) g r s x
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r s w x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
          (S.toFun x))

noncomputable def tensorCovDerivCrossRight
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
      (mvfderiv (I := I) (ζ : M → ℝ) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
        tensorInnerPointwise (I := I) (M := M) g r s x
          (w.toFun x)
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r s S x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma tensorCovDerivCrossLeft_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivCrossLeft (I := I) (M := M) g r s ζ w S x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
          (mvfderiv (I := I) (ζ : M → ℝ) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s w x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
              (S.toFun x)) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma tensorCovDerivCrossRight_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivCrossRight (I := I) (M := M) g r s ζ w S x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
          (mvfderiv (I := I) (ζ : M → ℝ) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (w.toFun x)
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)))) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma tensorCovDerivPointwiseInner_scalarSmul_left_summand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
        tensorInnerPointwise (I := I) (M := M) g r s x
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r s
              (scalarSmul (I := I) (M := M) g r s ζ w) x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r s S x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))) =
      (ζ : M → ℝ) x *
          ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s w x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)))) +
        (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
          (mvfderiv (I := I) (ζ : M → ℝ) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (w.toFun x)
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)))) := by
  rw [tensorCovDerivAt_scalarSmul (I := I) (M := M) g r s ζ w x
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)]
  simp only [TensorRSSpace.toModel_add, TensorRSSpace.toModel_smul]
  have hwx : TensorRSSpace.toModel (w.toSection x) = w.toFun x := rfl
  rw [hwx]
  rw [tensorInnerPointwise_add_left]
  simp only [tensorInnerPointwise_smul_left]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma tensorCovDerivPointwiseInner_scalarSmul_right_summand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
        tensorInnerPointwise (I := I) (M := M) g r s x
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r s w x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
          (TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r s
              (scalarSmul (I := I) (M := M) g r s ζ S) x
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))) =
      (ζ : M → ℝ) x *
          ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s w x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)))) +
        (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
          (mvfderiv (I := I) (ζ : M → ℝ) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s w x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
              (S.toFun x)) := by
  rw [tensorCovDerivAt_scalarSmul (I := I) (M := M) g r s ζ S x
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)]
  simp only [TensorRSSpace.toModel_add, TensorRSSpace.toModel_smul]
  have hSx : TensorRSSpace.toModel (S.toSection x) = S.toFun x := rfl
  rw [hSx]
  rw [tensorInnerPointwise_add_right]
  simp only [tensorInnerPointwise_smul_right]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma smul_const_tensorCovDerivPointwiseInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) :
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (ζ : M → ℝ) x *
          ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
            tensorInnerPointwise (I := I) (M := M) g r s x
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s w x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)))) =
      (ζ : M → ℝ) x *
        tensorCovDerivPointwiseInner (I := I) (M := M) g r s w S x := by
  rw [tensorCovDerivPointwiseInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_scalarSmul_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s
        (scalarSmul (I := I) (M := M) g r s ζ w) S x =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s w
          (scalarSmul (I := I) (M := M) g r s ζ S) x -
        tensorCovDerivCrossLeft (I := I) (M := M) g r s ζ w S x +
        tensorCovDerivCrossRight (I := I) (M := M) g r s ζ w S x := by
  classical
  have hLHS :
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s
          (scalarSmul (I := I) (M := M) g r s ζ w) S x =
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            (ζ : M → ℝ) x *
              ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
                tensorInnerPointwise (I := I) (M := M) g r s x
                  (TensorRSSpace.toModel
                    (tensorCovDerivAt (I := I) (M := M) g r s w x
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
                  (TensorRSSpace.toModel
                    (tensorCovDerivAt (I := I) (M := M) g r s S x
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))))) +
          tensorCovDerivCrossRight (I := I) (M := M) g r s ζ w S x := by
    rw [tensorCovDerivPointwiseInner_def, tensorCovDerivCrossRight_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact tensorCovDerivPointwiseInner_scalarSmul_left_summand
      (I := I) (M := M) g r s ζ w S x i j
  have hRHS :
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s w
          (scalarSmul (I := I) (M := M) g r s ζ S) x =
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            (ζ : M → ℝ) x *
              ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
                tensorInnerPointwise (I := I) (M := M) g r s x
                  (TensorRSSpace.toModel
                    (tensorCovDerivAt (I := I) (M := M) g r s w x
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))
                  (TensorRSSpace.toModel
                    (tensorCovDerivAt (I := I) (M := M) g r s S x
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))))) +
          tensorCovDerivCrossLeft (I := I) (M := M) g r s ζ w S x := by
    rw [tensorCovDerivPointwiseInner_def, tensorCovDerivCrossLeft_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact tensorCovDerivPointwiseInner_scalarSmul_right_summand
      (I := I) (M := M) g r s ζ w S x i j
  rw [hLHS, hRHS]
  ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Product/Scalar.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def covGradGradSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    Π x : M, TangentSpace I x →L[ℝ] TensorRSSpace r s I x :=
  fun x => tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
    (fun y : M => w.toSection y) x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma covGradGradSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M) (v : TangentSpace I x) :
    covGradGradSection (I := I) (M := M) g r s w x v =
      tensorCovDerivAt (I := I) (M := M) g r s w x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) := by
  unfold covGradGradSection tensorCovDerivAt
  rw [(tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma covGradGradSection_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        (⟨x, covGradGradSection (I := I) (M := M) g r s w x⟩ :
          TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
            fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y)) := by
  classical
  set covLC := tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g) with hcovLC
  have hcovLC_inst : CovariantDerivative.ContMDiffCovariantDerivative covLC ∞ :=
    inferInstance
  have hop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => (⟨x, covLC.toFun (fun y : M => w.toSection y) x⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y)) Set.univ :=
    hcovLC_inst.contMDiff.contMDiff (σ := fun y : M => w.toSection y)
      (w.toSection.contMDiff.contMDiffOn)
  rw [← contMDiffOn_univ]
  exact hop

private noncomputable def covGradSmoothSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :=
  letI : NormedAddCommGroup (TensorRSModel r (s + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (s + 1)
  letI : NormedSpace ℝ (TensorRSModel r (s + 1) ℝ E) :=
    tensorRSModelNormedSpace r (s + 1)
  letI : TopologicalSpace (TotalSpace (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y)) :=
    tensorRSBundleTopology r (s + 1)
  letI : FiberBundle (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y) :=
    tensorRSBundleFiber r (s + 1)
  letI : VectorBundle ℝ (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y) :=
    tensorRSBundle_vector r (s + 1)
  letI : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y) I :=
    tensorRSBundle_smooth ∞ r (s + 1)
  have hcomp :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (s + 1) ℝ E)) ∞
        ((covGradBundleSmoothEquiv (I := I) (M := M) r s).toDiffeomorph ∘
          (fun x : M =>
            (⟨x, covGradGradSection (I := I) (M := M) g r s w x⟩ :
              TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
                fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y))) :=
    (covGradBundleSmoothEquiv (I := I) (M := M) r s).toDiffeomorph.contMDiff.comp
      (covGradGradSection_contMDiff (I := I) (M := M) g r s w)
  have hsmooth :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (s + 1) ℝ E)) ∞
        (fun x : M =>
          (⟨x, covGradBundleEquiv (I := I) (M := M) r s x
              (covGradGradSection (I := I) (M := M) g r s w x)⟩ :
            TotalSpace (TensorRSModel r (s + 1) ℝ E)
              fun y : M => TensorRSSpace r (s + 1) I y)) := by
    refine hcomp.congr ?_
    intro x
    rw [Function.comp_apply,
      covGradBundleSmoothEquiv_toDiffeomorph_apply (I := I) (M := M) r s x
        (covGradGradSection (I := I) (M := M) g r s w x)]
  (ContMDiffSection.mk
      (fun x : M => covGradBundleEquiv (I := I) (M := M) r s x
        (covGradGradSection (I := I) (M := M) g r s w x))
      hsmooth :
    Cₛ^∞⟮I; TensorRSModel r (s + 1) ℝ E,
      (fun x : M => TensorRSSpace r (s + 1) I x)⟯)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGradSmoothSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M) :
    covGradSmoothSection (I := I) (M := M) g r s w x =
      covGradBundleEquiv (I := I) (M := M) r s x
        (covGradGradSection (I := I) (M := M) g r s w x) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGradSmoothSection_toModel_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) {x : M} (hx : x ∉ tsupport w.toFun) :
    TensorRSSpace.toModel
      (covGradSmoothSection (I := I) (M := M) g r s w x) = 0 := by
  have hgrad_zero : covGradGradSection (I := I) (M := M) g r s w x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [zero_apply, covGradGradSection_apply]
    exact tensorCovDerivAt_eq_zero_off_tsupport (I := I) (M := M) g r s w hx
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
  rw [covGradSmoothSection_apply, hgrad_zero, map_zero, TensorRSSpace.toModel_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGradSmoothSection_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    HasCompactSupport
      (fun x : M => TensorRSSpace.toModel
        (covGradSmoothSection (I := I) (M := M) g r s w x)) := by
  classical
  refine HasCompactSupport.of_support_subset_isCompact w.hasCompactSupport ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxnot
  exact hx (covGradSmoothSection_toModel_eq_zero_off_tsupport
    (I := I) (M := M) g r s w hxnot)

noncomputable def covGrad (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensor g r s → SmoothCcTensor g r (s + 1) :=
  fun w =>
    { toSection := covGradSmoothSection (I := I) (M := M) g r s w
      hasCompactSupport :=
        covGradSmoothSection_hasCompactSupport (I := I) (M := M) g r s w }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
lemma covGrad_toSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) :
    (covGrad (I := I) (M := M) g r s w).toSection =
      covGradSmoothSection (I := I) (M := M) g r s w := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M) :
    (covGrad (I := I) (M := M) g r s w).toSection x =
      covGradBundleEquiv (I := I) (M := M) r s x
        (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
          (fun y : M => w.toSection y) x) := by
  rw [covGrad_toSection, covGradSmoothSection_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_toSection_apply_eval
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M)
    (D : Tensor0SSpace r I x) (v : Fin (s + 1) → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g r s w).toSection x) D) v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s w x (v 0)) D)
        (Matrix.vecTail v) := by
  rw [covGrad_toSection_apply]
  rw [covGradBundleEquiv_apply_toModel]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_toSection_apply_natural
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w : SmoothCcTensor g r s) (x : M)
    (D : Tensor0SSpace r I x) (v : Fin (s + 1) → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g r s w).toSection x) D) v =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s w x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0))) D)
        (Matrix.vecTail v) := by
  rw [covGrad_toSection_apply, covGradBundleEquiv_apply_eval, tensorCovDerivAt_def,
    ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGradGradSection_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w₁ w₂ : SmoothCcTensor g r s) (x : M) :
    covGradGradSection (I := I) (M := M) g r s (w₁ + w₂) x =
      covGradGradSection (I := I) (M := M) g r s w₁ x +
        covGradGradSection (I := I) (M := M) g r s w₂ x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply, covGradGradSection_apply,
    covGradGradSection_apply, covGradGradSection_apply]
  exact tensorCovDerivAt_add (I := I) (M := M) g r s w₁ w₂ x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGradGradSection_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) (x : M) :
    covGradGradSection (I := I) (M := M) g r s (c • w) x =
      c • covGradGradSection (I := I) (M := M) g r s w x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply, covGradGradSection_apply,
    covGradGradSection_apply]
  exact tensorCovDerivAt_smul (I := I) (M := M) g r s c w x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (w₁ w₂ : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s (w₁ + w₂) =
      covGrad (I := I) (M := M) g r s w₁ +
        covGrad (I := I) (M := M) g r s w₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((covGrad (I := I) (M := M) g r s w₁ +
        covGrad (I := I) (M := M) g r s w₂).toSection x) =
      (covGrad (I := I) (M := M) g r s w₁).toSection x +
        (covGrad (I := I) (M := M) g r s w₂).toSection x from rfl]
  rw [covGrad_toSection_apply, covGrad_toSection_apply, covGrad_toSection_apply]
  rw [show (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
        (fun y : M => (w₁ + w₂).toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s (w₁ + w₂) x from rfl,
    show (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
        (fun y : M => w₁.toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s w₁ x from rfl,
    show (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
        (fun y : M => w₂.toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s w₂ x from rfl,
    covGradGradSection_add (I := I) (M := M) g r s w₁ w₂ x, map_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s (c • w) =
      c • covGrad (I := I) (M := M) g r s w := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((c • covGrad (I := I) (M := M) g r s w).toSection x) =
      c • (covGrad (I := I) (M := M) g r s w).toSection x from rfl]
  rw [covGrad_toSection_apply, covGrad_toSection_apply]
  rw [show (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
        (fun y : M => (c • w).toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s (c • w) x from rfl,
    show (tensorRSCovariantDerivative I M r s (LeviCivita (I := I) g)
        (fun y : M => w.toSection y) x) =
      covGradGradSection (I := I) (M := M) g r s w x from rfl,
    covGradGradSection_smul (I := I) (M := M) g r s c w x, map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
@[simp] theorem covGrad_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    covGrad (I := I) (M := M) g r s (0 : SmoothCcTensor g r s) = 0 := by
  have h := covGrad_smul (I := I) (M := M) g r s (0 : ℝ) 0
  rwa [zero_smul, zero_smul] at h

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Defs.lean ======
