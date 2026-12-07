-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Basic.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/FiniteSpectralRepresentation.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Core.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.HessianBound
import Submission.DG.Geometry.Metric.Convergence.Curvature.LaplacianDifference
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
import Mathlib.Analysis.Normed.Operator.Extend
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.LinearMap
import Submission.DG.Analysis.Integration.L2.SmoothSections.Retag

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lapDiff_energy_le
    (g : SmoothRiemannianMetric I M) :
    exists C : Real, 0 <= C ∧
      forall (h : SmoothRiemannianMetric I M)
        (v : TensorHs (I := I) (M := M) g 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        (Module.finrank Real E : Real) *
            DifferentialGeometry.CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h g g <= (1 / 2 : Real) ->
        ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x -
            ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) <=
          C *
            (DifferentialGeometry.CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h g g) ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨CH, hCH, hHess⟩ := hess_energy_le (I := I) (M := M) g
  let n : Real := Module.finrank Real E
  let C : Real := 8 * n ^ 2 * CH + 72 * n
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C, n]
    positivity
  intro h v hv hsmall
  let f : M -> Real := reprScalar0 (I := I) (M := M) v hv
  let hf : ContMDiff I 𝓘(Real, Real) ∞ f :=
    reprScalar0_smooth (I := I) (M := M) v hv
  let rho : Real :=
    DifferentialGeometry.CheegerGromovCompactness.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g
  let A : Real := 8 * n ^ 2 * rho ^ 2
  let B : Real := 72 * n * rho ^ 2
  let HessNorm : M -> Real := fun x =>
    Tensor0SBundle.normSq0S (I := I) g x 2
      (leviHessSec (I := I) g f hf x)
  let duNorm : M -> Real := fun x =>
    Tensor0SBundle.normSq0S (I := I) g x 1
      (duSec (I := I) f hf x)
  let lhs : M -> Real := fun x =>
    (ΔG (I := I) h ⟨_, hf⟩ x - ΔG (I := I) g ⟨_, hf⟩ x) ^ 2
  let rhs : M -> Real := fun x => A * HessNorm x + B * duNorm x
  have hHessEq : HessNorm = chartHessFrobeniusSq (I := I) g f := by
    funext x
    exact hessSec_normSq (I := I) g hf x
  have hHessCont : Continuous HessNorm := by
    rw [hHessEq]
    exact chartHessFrobeniusSq_continuous (I := I) g hf
  have hduEq : duNorm = normGradSqFun (I := I) g f := by
    funext x
    simp only [duNorm, duSec_apply, normSq0S_eq_inner,
      inner0S_differential1FormFun_pair_eq_grad_inner,
      normGradSqFun_def]
    rfl
  have hduCont : Continuous duNorm := by
    rw [hduEq]
    exact normGradSqFun_continuous (I := I) g hf
  have hlhsCont : Continuous lhs := by
    exact (((Δ_g_contMDiff (I := I) h ⟨_, hf⟩).continuous.sub
      (Δ_g_contMDiff (I := I) g ⟨_, hf⟩).continuous).pow 2)
  have hrhsCont : Continuous rhs := by
    exact (continuous_const.mul hHessCont).add
      (continuous_const.mul hduCont)
  have hlhsInt : Integrable lhs
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hlhsCont
  have hHessInt : Integrable HessNorm
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hHessCont
  have hduInt : Integrable duNorm
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hduCont
  have hrhsInt : Integrable rhs
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    integrable_of_continuous_compactSpace (I := I) (M := M) g hrhsCont
  have hpoint : forall x : M, lhs x <= rhs x := by
    intro x
    simpa only [lhs, rhs, A, B, n, rho, HessNorm, duNorm, f, hf] using
      DifferentialGeometry.CheegerGromovCompactness.lapDiff_sq_le
        (I := I) g h hf x hsmall
  have hint :
      (∫ x, lhs x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) <=
        ∫ x, rhs x ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_mono_ae hlhsInt hrhsInt (Filter.Eventually.of_forall hpoint)
  have hrhsEq :
      (∫ x, rhs x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        A * (∫ x, HessNorm x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          B * (∫ x, duNorm x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    rw [show rhs = fun x => A * HessNorm x + B * duNorm x from rfl]
    rw [integral_add (hHessInt.const_mul A) (hduInt.const_mul B)]
    rw [integral_const_mul, integral_const_mul]
  have hH :
      (∫ x, HessNorm x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) <=
        CH * ‖v‖ ^ 2 := by
    rw [hHessEq]
    simpa only [f] using hHess v hv
  have hdu :
      (∫ x, duNorm x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) <=
        ‖v‖ ^ 2 := by
    rw [hduEq]
    simpa only [f] using grad_energy_le (I := I) (M := M) g v hv
  have hA : 0 <= A := by dsimp only [A, n]; positivity
  have hB : 0 <= B := by dsimp only [B, n]; positivity
  calc
    ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x -
        ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, lhs x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      rfl
    _ <= ∫ x, rhs x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hint
    _ = A * (∫ x, HessNorm x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        B * (∫ x, duNorm x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := hrhsEq
    _ <= A * (CH * ‖v‖ ^ 2) + B * ‖v‖ ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_left hH hA)
        (mul_le_mul_of_nonneg_left hdu hB)
    _ = C * rho ^ 2 * ‖v‖ ^ 2 := by
      simp only [A, B, C]
      ring
    _ = C *
        (DifferentialGeometry.CheegerGromovCompactness.metricDerivNormSupOn
          (I := I) Set.univ 1 h g g) ^ 2 * ‖v‖ ^ 2 := by rfl

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/FiniteSpectralRepresentation.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def finiteCoeffLin
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TensorHs.finiteSupportSubmodule
        (I := I) (M := M) (g := g) (r := r) (s := s) σ →ₗ[ℝ]
      (TensorEigenIdx (I := I) (M := M) g r s →₀ ℝ) where
  toFun v := Finsupp.ofSupportFinite v.1.coeff v.2
  map_add' v w := by
    ext i
    rfl
  map_smul' c v := by
    ext i
    rfl

noncomputable def finiteReprLin
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TensorHs.finiteSupportSubmodule
        (I := I) (M := M) (g := g) (r := r) (s := s) σ →ₗ[ℝ]
      SmoothCcTensor g r s :=
  (Finsupp.linearCombination ℝ
      (eigenvectorSmooth (I := I) (M := M) g r s)).comp
    (finiteCoeffLin (I := I) (M := M) g r s σ)


omit [CompleteSpace E] in
@[simp] theorem finiteReprLin_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ)
    (v : TensorHs.finiteSupportSubmodule
      (I := I) (M := M) (g := g) (r := r) (s := s) σ) :
    finiteReprLin (I := I) (M := M) g r s σ v =
      tensorHsSmoothRepr (I := I) (M := M) v.1 v.2 := by
  classical
  let hv : (Function.support v.1.coeff).Finite := v.2
  change
    Finsupp.linearCombination ℝ
        (eigenvectorSmooth (I := I) (M := M) g r s)
        (Finsupp.ofSupportFinite v.1.coeff hv) =
      tensorHsSmoothRepr (I := I) (M := M) v.1 hv
  have hsupp :
      (Finsupp.ofSupportFinite v.1.coeff hv).support = hv.toFinset :=
    Finsupp.ofSupportFinite_support hv
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    hsupp, tensorHsSmoothRepr_eq]
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/Regularity/FiniteSpectralRepresentation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Core.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev ScalarH2Core (g : SmoothRiemannianMetric I M) :=
  TensorHs.finiteSupportSubmodule
    (I := I) (M := M) (g := g) (r := 0) (s := 0) 2

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem toRS0_sub {x : M} (A B : Tensor0SSpace 0 I x) :
    Tensor0SSpace.toRS0 (A - B) =
      Tensor0SSpace.toRS0 A - Tensor0SSpace.toRS0 B := by
  apply ContinuousLinearMap.ext
  intro c
  change (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • (A - B) =
    (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • A -
      (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • B
  exact smul_sub _ _ _

noncomputable def lapDiffSec
    (g h : SmoothRiemannianMetric I M) :
    ScalarH2Core (I := I) (M := M) g →ₗ[Real] SmoothCcTensor g 0 0 :=
  ((SmoothCcTensor.retagEquiv h g 0 0).toLinearMap.comp
      ((rawConnLapLin (I := I) h 0 0).comp
        ((SmoothCcTensor.retagEquiv g h 0 0).toLinearMap.comp
          (finiteReprLin (I := I) (M := M) g 0 0 2)))) -
    (rawConnLapLin (I := I) g 0 0).comp
      (finiteReprLin (I := I) (M := M) g 0 0 2)

theorem lapDiffSec_apply
    (g h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) g) (x : M) :
    (lapDiffSec (I := I) (M := M) g h v).toSection x =
      Tensor0SSpace.toRS0
        ((Tensor0SNabla.tensor0Iso I M x).symm
          (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x)) := by
  simp only [lapDiffSec, LinearMap.sub_apply, LinearMap.comp_apply,
    finiteReprLin_apply, rawConnLapLin_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  change rawTensorConnLap (I := I) h 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x -
      rawTensorConnLap (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x = _
  rw [← repr_eq_lift (I := I) (M := M) v.1 v.2]
  rw [rawLap_scalar (I := I) (M := M) h
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x,
    rawLap_scalar (I := I) (M := M) g
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x]
  rw [laplacian_levi_eq (I := I) h
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x,
    laplacian_levi_eq (I := I) g
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x]
  rw [← toRS0_sub]
  rw [map_sub]

noncomputable def lapDiffCore
    (g h : SmoothRiemannianMetric I M) :
    ScalarH2Core (I := I) (M := M) g →ₗ[Real] TensorL2 0 0 g :=
  (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 0)).toLinearMap.comp
    (lapDiffSec (I := I) (M := M) g h)

theorem lapDiffCore_pair
    (q h : SmoothRiemannianMetric I M)
    (v w : ScalarH2Core (I := I) (M := M) q) :
    inner Real (lapDiffCore (I := I) (M := M) q h v)
        (SmoothCcTensor.toL2
          (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)) =
      ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x) *
          reprScalar0 (I := I) (M := M) w.1 w.2 x
        ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
  change inner Real
      (SmoothCcTensor.toL2 (lapDiffSec (I := I) (M := M) q h v))
      (SmoothCcTensor.toL2
        (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)) = _
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply]
  rw [lapDiffSec_apply (I := I) (M := M) q h v x]
  have hrepr_x :
      (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2).toSection x =
        (Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) w.1 w.2)
          (reprScalar0_smooth (I := I) (M := M) w.1 w.2)).toTensorRSField ∞ x := by
    exact congrArg (fun T => T x)
      (repr_eq_lift (I := I) (M := M) w.1 w.2).symm
  rw [hrepr_x, Tensor0SField.toRS0_eq,
    inner_toRS0_zero (I := I) (M := M) q x]
  have hlap :
      (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x)
        ((Tensor0SNabla.tensor0Iso I M x).symm
          (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x)) =
        ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
          ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x := by
    change Tensor0SNabla.tensor0Iso I M x
      ((Tensor0SNabla.tensor0Iso I M x).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hrepr :
      (tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x)
        (Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) w.1 w.2)
          (reprScalar0_smooth (I := I) (M := M) w.1 w.2) x) =
        reprScalar0 (I := I) (M := M) w.1 w.2 x := by
    rw [Tensor0SSpace.evalScalar_apply]
    change Tensor0SSpace.toModel
      (Tensor0SField.fromScalarField ∞
        (reprScalar0 (I := I) (M := M) w.1 w.2)
        (reprScalar0_smooth (I := I) (M := M) w.1 w.2) x) Fin.elim0 = _
    exact Tensor0SField.fromScalarField_apply ∞
      (reprScalar0 (I := I) (M := M) w.1 w.2)
      (reprScalar0_smooth (I := I) (M := M) w.1 w.2) x Fin.elim0
  rw [hlap, hrepr]

theorem lapDiffCore_sq
    (g h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) g) :
    ‖lapDiffCore (I := I) (M := M) g h v‖ ^ 2 =
      ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  change ‖SmoothCcTensor.toL2
      (lapDiffSec (I := I) (M := M) g h v)‖ ^ 2 = _
  rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun (I := I) (M := M) g 0 0
      (lapDiffSec (I := I) (M := M) g h v)]
  unfold tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply]
  rw [lapDiffSec_apply (I := I) (M := M) g h v x]
  rw [inner_toRS0_scalar (I := I) (M := M) g x]
  ring

theorem lapDiffCore_norm
    (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M)
        (v : ScalarH2Core (I := I) (M := M) g),
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h g g <= (1 / 2 : Real) →
          ‖lapDiffCore (I := I) (M := M) g h v‖ <=
            Real.sqrt C *
              |CheegerGromovCompactness.metricDerivNormSupOn
                (I := I) Set.univ 1 h g g| * ‖v‖ := by
  obtain ⟨C, hC, henergy⟩ := lapDiff_energy_le (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro h v hsmall
  let rho : Real :=
    CheegerGromovCompactness.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g
  have hsq :
      ‖lapDiffCore (I := I) (M := M) g h v‖ ^ 2 <=
        C * rho ^ 2 * ‖v‖ ^ 2 := by
    rw [lapDiffCore_sq (I := I) (M := M) g h v]
    simpa only [rho, Submodule.norm_coe] using henergy h v.1 v.2 hsmall
  have hrhs :
      (Real.sqrt C * |rho| * ‖v‖) ^ 2 =
        C * rho ^ 2 * ‖v‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, sq_abs]
  have hrhs0 : 0 <= Real.sqrt C * |rho| * ‖v‖ := by positivity
  rw [← hrhs] at hsq
  nlinarith [norm_nonneg
    (lapDiffCore (I := I) (M := M) g h v)]

noncomputable def lapDiffOp
    (g h : SmoothRiemannianMetric I M) :
    TensorHs (I := I) (M := M) g 0 0 2 →L[Real] TensorL2 0 0 g :=
  (lapDiffCore (I := I) (M := M) g h).extendOfNorm
    (ScalarH2Core (I := I) (M := M) g).subtype

theorem lapDiffOp_apply_scalarH2Core
    (g h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) g)
    (hsmall : (Module.finrank Real E : Real) *
        CheegerGromovCompactness.metricDerivNormSupOn
          (I := I) Set.univ 1 h g g <= (1 / 2 : Real)) :
    lapDiffOp (I := I) (M := M) g h v.1 =
      lapDiffCore (I := I) (M := M) g h v := by
  obtain ⟨C, hC, hbound⟩ := lapDiffCore_norm (I := I) (M := M) g
  let B : Real := Real.sqrt C *
    |CheegerGromovCompactness.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g|
  have hdense :
      DenseRange (ScalarH2Core (I := I) (M := M) g).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := g) (r := 0) (s := 0) (σ := 2)).denseRange_val
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨B, ?_⟩
  intro w
  simpa only [B, Submodule.coe_subtype, Submodule.norm_coe] using hbound h w hsmall

theorem lapDiffOp_norm
    (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M),
        (Module.finrank Real E : Real) *
            CheegerGromovCompactness.metricDerivNormSupOn
              (I := I) Set.univ 1 h g g <= (1 / 2 : Real) →
          ‖lapDiffOp (I := I) (M := M) g h‖ <=
            Real.sqrt C *
              |CheegerGromovCompactness.metricDerivNormSupOn
                (I := I) Set.univ 1 h g g| := by
  obtain ⟨C, hC, hbound⟩ := lapDiffCore_norm (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro h hsmall
  let B : Real := Real.sqrt C *
    |CheegerGromovCompactness.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g|
  have hB : 0 <= B := by positivity
  have hdense :
      DenseRange (ScalarH2Core (I := I) (M := M) g).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := g) (r := 0) (s := 0) (σ := 2)).denseRange_val
  apply LinearMap.opNorm_extendOfNorm_le hdense hB
  intro w
  simpa only [B, Submodule.coe_subtype, Submodule.norm_coe] using hbound h w hsmall

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/Core.lean ======
