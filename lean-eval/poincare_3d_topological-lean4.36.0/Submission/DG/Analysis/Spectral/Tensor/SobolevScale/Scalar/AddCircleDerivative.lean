-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ScalarEvaluation.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
import Submission.DG.Analysis.FunctionalAnalysis.PiLpMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ScalarEvaluation.lean ======
section


section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

noncomputable def covectorEvaluationField
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    TensorRSField (𝕜 := ℝ) (I := I) (M := M) ∞ 1 0 where
  toFun x := interiorProduct (𝕜 := ℝ) (I := I) 0 x (X x)
  contMDiff_toFun := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
      (F₂ := Tensor0SModel 0 ℝ E) (V₂ := fun x : M => Tensor0SSpace 0 I x)
      (φ := fun x => interiorProduct (𝕜 := ℝ) (I := I) 0 x (X x))
    intro β
    exact DeTurck.interiorProductField_contMDiff (I := I) 0
      (fun x => β x) β.contMDiff X

noncomputable def covectorEvaluationCcTensor [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) : SmoothCcTensor g 1 0 where
  toSection := covectorEvaluationField X
  hasCompactSupport := HasCompactSupport.of_compactSpace _

theorem covectorEvaluationField_apply
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (α : Tensor0SSpace 1 I x) :
    tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      (covectorEvaluationField X x α) = Tensor0SSpace.eval α (fun _ => X x) := by
  rw [Tensor0SSpace.evalScalar_apply]
  change interiorProduct (𝕜 := ℝ) (I := I) 0 x (X x) α Fin.elim0 = _
  rw [interior_product_apply]
  congr 1
  funext i
  fin_cases i
  rfl

theorem scalar0_covectorEvaluationCcTensor_apply [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (W : SmoothCcTensor g 0 1) (x : M) :
    TensorRSField.scalar0
      (operatorFieldApply (I := I) (M := M) g 1 0 (covectorEvaluationCcTensor g X) W).toSection x =
      Tensor0SSpace.eval (W.toSection x (unitZeroSec (I := I) (M := M) x)) (fun _ => X x) := by
  change tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
    (covectorEvaluationField X x (W.toSection x (Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ x))) = _
  rw [covectorEvaluationField_apply]
  rfl

end DifferentialGeometry.Analysis.Spectral

end

section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad_scalar0_apply
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0)
    (x : M) (X : TangentSpace I x) :
    Tensor0SSpace.eval
      ((covGrad (I := I) (M := M) g 0 0 S).toSection x
        (unitZeroSec (I := I) (M := M) x)) (fun _ : Fin 1 => X) =
      mfderiv I 𝓘(ℝ) (TensorRSField.scalar0 S.toSection) x X := by
  let f := TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  let hf := TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) S.toSection
  let A : Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Tensor0SField.fromScalarField ∞ f hf
  have hunit (y : M) :
      (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) y)
        (unitZeroSec (I := I) (M := M) y) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply, unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hlift : A.toTensorRSField ∞ = S.toSection :=
    TensorRSField.lift_scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  have hsection :
      (fun y : M => S.toSection y (unitZeroSec (I := I) (M := M) y)) =
        fun y : M => A y := by
    funext y
    rw [← hlift, Tensor0SField.toRS0_apply, hunit, one_smul]
  have hscalar : Tensor0SNabla.scalarFn I M (fun y : M => A y) = f := by
    funext y
    rw [Tensor0SNabla.scalarFn_eq_apply_zero]
    change Tensor0SField.toScalarField ∞ A y = f y
    exact congrFun (Tensor0SField.toScalarField_fromScalarField ∞ f hf) y
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g 0 0 S x
    (unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [tensorCovDerivAt_def, tensorRSCovariantDerivative_zeroS_unit_eval,
    hsection, Tensor0SNabla.tensor0SCovariantDerivative_apply_zero, hscalar]
  change Tensor0SNabla.tensor0Iso I M x
      ((Tensor0SNabla.tensor0Iso I M x).symm (mvfderiv (I := I) f x X)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem scalar0_covectorEvaluationCcTensor_covGrad
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (S : SmoothCcTensor g 0 0) (x : M) :
    TensorRSField.scalar0
      (operatorFieldApply (I := I) (M := M) g 1 0 (covectorEvaluationCcTensor g X)
        (covGrad (I := I) (M := M) g 0 0 S)).toSection x =
      mfderiv I 𝓘(ℝ) (TensorRSField.scalar0 S.toSection) x (X x) := by
  rw [scalar0_covectorEvaluationCcTensor_apply, covGrad_scalar0_apply]

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ScalarEvaluation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleDerivative.lean ======
section


section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral

def parameterTangentSection :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : AddCircle (1 : ℝ) → Type _) where
  toFun := parameterTangent
  contMDiff_toFun := contMDiff_parameterTangent

theorem parameterTangentSection_apply (z : AddCircle (1 : ℝ)) :
    parameterTangentSection z = parameterTangent z := rfl

def parameterTangentCcTensor (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    SmoothCcTensor g 1 0 :=
  covectorEvaluationCcTensor g parameterTangentSection

theorem parameterTangentCcTensor_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) (α : Tensor0SSpace 1 𝓘(ℝ, ℝ) z)
    (w : Fin 0 → TangentSpace 𝓘(ℝ, ℝ) z) :
    (parameterTangentCcTensor g).toSection z α w = α (fun _ => parameterTangent z) := by
  change interiorProduct 0 z (parameterTangent z) α w = _
  rw [interior_product_apply]
  congr 1
  funext i
  fin_cases i
  rfl


end AddCircle

end

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

def parameterDerivativeCcTensor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) : SmoothCcTensor g 0 0 :=
  operatorFieldApply g 1 0 (parameterTangentCcTensor g) (covGrad g 0 0 S)

theorem scalar0_parameterDerivativeCcTensor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (z : AddCircle (1 : ℝ)) :
    TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection z =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (TensorRSField.scalar0 S.toSection) z (parameterTangent z) := by
  exact scalar0_covectorEvaluationCcTensor_covGrad g parameterTangentSection S z

theorem scalar0_parameterDerivativeCcTensor_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (x : ℝ) :
    TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection (x : AddCircle (1 : ℝ)) =
      deriv (fun t : ℝ => TensorRSField.scalar0 S.toSection (t : AddCircle (1 : ℝ))) x := by
  rw [scalar0_parameterDerivativeCcTensor]
  exact (deriv_comp_coe (TensorRSField.scalar0_smooth S.toSection |>.mdifferentiableAt (by decide))).symm

end AddCircle

end

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2

theorem scalar0_parameterDerivativeCcTensor_twice_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (x : ℝ) :
    TensorRSField.scalar0
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)).toSection
        (x : AddCircle (1 : ℝ)) =
      deriv (deriv (fun t : ℝ => TensorRSField.scalar0 S.toSection (t : AddCircle (1 : ℝ)))) x := by
  rw [scalar0_parameterDerivativeCcTensor_coe]
  congr 1
  funext t
  exact scalar0_parameterDerivativeCcTensor_coe g S t

end AddCircle

end

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation (TensorHs)

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

def parameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    TensorHs g 0 0 ((n : ℝ) + 1) →L[ℝ] TensorHs g 0 0 (n : ℝ) :=
  (appHs g 1 0 n (parameterTangentCcTensor g)).comp
    ((iterCovGradHs g 0 1 n).comp
      (TensorHs.castEquiv (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 = (n : ℝ) + ((1 : ℕ) : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap)

theorem parameterDerivativeHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : SmoothCcTensor g 0 0) :
    parameterDerivativeHs g n (ccTensorToHs g 0 ((n : ℝ) + 1) W) =
      ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g W) := by
  have hcast :
      (TensorHs.castEquiv (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 = (n : ℝ) + ((1 : ℕ) : ℝ)))
        (ccTensorToHs g 0 ((n : ℝ) + 1) W) =
      ccTensorToHs g 0 ((n : ℝ) + ((1 : ℕ) : ℝ)) W := by
    apply TensorHs.ext
    funext i
    simp only [TensorHs.castEquiv_coeff, ccTensorToHs_coeff]
  change (appHs g 1 0 n (parameterTangentCcTensor g))
    ((iterCovGradHs g 0 1 n)
      ((TensorHs.castEquiv (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 = (n : ℝ) + ((1 : ℕ) : ℝ)))
        (ccTensorToHs g 0 ((n : ℝ) + 1) W))) = _
  rw [hcast, iterCovGradHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs]
  rfl

end AddCircle

end

end

section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem parameterDerivativeHs_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterDerivativeHs g n).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1)) =
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)).comp
          (parameterDerivativeHs g m) := by
  let L := (parameterDerivativeHs g n).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1))
  let R := (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)).comp (parameterDerivativeHs g m)
  have heq : (L : _ → _) = R := (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ (m : ℝ) + 1)).equalizer L.continuous R.continuous (by
    funext S
    simp only [Function.comp_apply, L, R, ContinuousLinearMap.comp_apply, ccToHsLin_apply]
    rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
      parameterDerivativeHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs])
  exact DFunLike.coe_injective heq

theorem parameterDerivativeHs_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (u : TensorHs g 0 0 ((m : ℝ) + 1)) :
    parameterDerivativeHs g n
        (tensorHsInclusion (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by
          exact_mod_cast Nat.add_le_add_right h 1) u) =
      tensorHsInclusion (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)
        (parameterDerivativeHs g m u) :=
  DFunLike.congr_fun (parameterDerivativeHs_comp_tensorHsInclusion g h) u

end AddCircle

end

section

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

variable {ι : Type*}

def parameterDerivativeHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) :=
  ContinuousLinearMap.piLpMap 2 (fun _ => parameterDerivativeHs g n)

@[simp] theorem parameterDerivativeHsPi_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 1))) (i : ι) :
    parameterDerivativeHsPi g n u i = parameterDerivativeHs g n (u i) := rfl

theorem parameterDerivativeHsPi_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : ι → SmoothCcTensor g 0 0) :
    parameterDerivativeHsPi g n
        (WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((n : ℝ) + 1) (W i))) =
      WithLp.toLp 2 (fun i => ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (W i))) := by
  apply PiLp.ext
  intro i
  exact parameterDerivativeHs_apply_ccTensorToHs g n (W i)

theorem norm_parameterDerivativeHsPi_le [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ‖parameterDerivativeHsPi (ι := ι) g n‖ ≤ ‖parameterDerivativeHs g n‖ := by
  exact ContinuousLinearMap.norm_piLpMap_le (fun _ : ι => parameterDerivativeHs g n)
    (norm_nonneg _) (fun _ => le_rfl)

def parameterSecondDerivativeHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) :=
  (parameterDerivativeHsPi g n).comp
    ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num))).comp
      ((parameterDerivativeHsPi g (n + 1)).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2 by push_cast; linarith)))))

theorem parameterSecondDerivativeHsPi_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : ι → SmoothCcTensor g 0 0) :
    parameterSecondDerivativeHsPi g n
        (WithLp.toLp 2 (fun i => ccTensorToHs g 0 ((n : ℝ) + 2) (W i))) =
      WithLp.toLp 2 (fun i => ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g (W i)))) := by
  apply PiLp.ext
  intro i
  simp only [parameterSecondDerivativeHsPi, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.piLpMap_apply, parameterDerivativeHsPi_apply]
  rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs]

theorem parameterDerivativeHsPi_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterDerivativeHsPi (ι := ι) g n).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1))) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h))).comp
            (parameterDerivativeHsPi g m) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact parameterDerivativeHs_tensorHsInclusion g h (u i)

end AddCircle

end

end


noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

def parameterSecondDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    TensorHs g 0 0 ((n : ℝ) + 2) →L[ℝ] TensorHs g 0 0 (n : ℝ) :=
  (parameterDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)).comp
      ((parameterDerivativeHs g (n + 1)).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2 by push_cast; linarith))))

theorem parameterSecondDerivativeHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : SmoothCcTensor g 0 0) :
    parameterSecondDerivativeHs g n (ccTensorToHs g 0 ((n : ℝ) + 2) W) =
      ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g W)) := by
  simp only [parameterSecondDerivativeHs, ContinuousLinearMap.comp_apply]
  rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs]

@[simp] theorem parameterSecondDerivativeHsPi_apply {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 ((n : ℝ) + 2))) (i : ι) :
    parameterSecondDerivativeHsPi g n u i = parameterSecondDerivativeHs g n (u i) := rfl

theorem parameterSecondDerivativeHs_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterSecondDerivativeHs g n).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right h 2)) =
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)).comp
          (parameterSecondDerivativeHs g m) := by
  let L := (parameterSecondDerivativeHs g n).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right h 2))
  let R := (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)).comp (parameterSecondDerivativeHs g m)
  have heq : (L : _ → _) = R := (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ (m : ℝ) + 2)).equalizer L.continuous R.continuous (by
    funext S
    simp only [Function.comp_apply, L, R, ContinuousLinearMap.comp_apply, ccToHsLin_apply]
    rw [tensorHsInclusion_ccTensorToHs, parameterSecondDerivativeHs_apply_ccTensorToHs,
      parameterSecondDerivativeHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs])
  exact DFunLike.coe_injective heq

theorem parameterSecondDerivativeHs_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (u : TensorHs g 0 0 ((m : ℝ) + 2)) :
    parameterSecondDerivativeHs g n
        (tensorHsInclusion (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by
          exact_mod_cast Nat.add_le_add_right h 2) u) =
      tensorHsInclusion (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)
        (parameterSecondDerivativeHs g m u) :=
  DFunLike.congr_fun (parameterSecondDerivativeHs_comp_tensorHsInclusion g h) u

theorem parameterSecondDerivativeHsPi_comp_tensorHsInclusion
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterSecondDerivativeHsPi (ι := ι) g n).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right h 2))) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h))).comp
            (parameterSecondDerivativeHsPi g m) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact parameterSecondDerivativeHs_tensorHsInclusion g h (u i)

end AddCircle
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Scalar/AddCircleDerivative.lean ======
