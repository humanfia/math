-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Hilbert/L2BanachIsomorphism.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Equivalence/SecondOrder.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Equivalence/SecondOrderSpectralIterate.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Bounds/PartitionOfUnityNormComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.Extend
import Submission.DG.Analysis.Sobolev.TensorHilbert.Hilbert.Defs
import Submission.DG.Analysis.Integration.L2.Hilbert.Defs
import Submission.DG.Analysis.Sobolev.Tensor.PartitionOfUnity.ReverseZerothOrderBound
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
import Submission.DG.Analysis.Spectral.Intrinsic.CompactResolvent
import Submission.DG.Analysis.Sobolev.Tensor.PartitionOfUnity.NormEquivalence
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
import Submission.DG.Analysis.Sobolev.Embedding.ConnectionLaplacian.OrderDropping
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Hilbert/L2BanachIsomorphism.lean ======
section


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace IntrinsicSobolev

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def smoothCcTensorHsLinearEquiv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorHs g r s 0 ≃ₗ[ℝ] SmoothCcTensor g r s where
  toFun := SmoothCcTensorHs.toCcTensor
  invFun := fun T => ⟨T⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' S T := SmoothCcTensorHs.toCcTensor_add S T
  map_smul' c S := SmoothCcTensorHs.toCcTensor_smul c S

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma smoothCcTensorHsLinearEquiv_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensorHs g r s 0) :
    smoothCcTensorHsLinearEquiv (I := I) (M := M) g r s S = S.toCcTensor := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma smoothCcTensorHsLinearEquiv_symm_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    (smoothCcTensorHsLinearEquiv (I := I) (M := M) g r s).symm T = ⟨T⟩ := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothCcTensorHs_norm_eq
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensorHs g r s 0) :
    ‖S‖ = (tensorPouSobolevHsNorm (I := I) (M := M) g 0 S.toCcTensor).toReal := by
  rcases S with ⟨T⟩
  have h1 := tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g (k := 0) T
  have h2 : ‖((⟨T⟩ : SmoothCcTensorHs g r s 0) :
        TensorPouSobolevHilbert g r s 0)‖ =
      ‖(⟨T⟩ : SmoothCcTensorHs g r s 0)‖ :=
    UniformSpace.Completion.norm_coe (⟨T⟩ : SmoothCcTensorHs g r s 0)
  have h_eq : SmoothCcTensor.toHs (g := g) (r := r) (s := s) 0 T =
      ((⟨T⟩ : SmoothCcTensorHs g r s 0) :
        TensorPouSobolevHilbert g r s 0) := rfl
  rw [h_eq] at h1
  linarith

noncomputable def TensorPouSobolevHilbert.toTensorL2ContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (C₁ C₂ : ℝ)
    (h_norm_le : ∀ T : SmoothCcTensor g r s,
      ‖T‖ ≤ C₁ * (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal)
    (h_norm_ge : ∀ T : SmoothCcTensor g r s,
      (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal ≤ C₂ * ‖T‖) :
    TensorPouSobolevHilbert g r s 0 ≃L[ℝ] TensorL2 r s g :=
  let f : SmoothCcTensorHs g r s 0 ≃ₗ[ℝ] SmoothCcTensor g r s :=
    smoothCcTensorHsLinearEquiv (I := I) (M := M) g r s
  let e₁ : SmoothCcTensorHs g r s 0 →ₗ[ℝ]
      TensorPouSobolevHilbert g r s 0 :=
    (UniformSpace.Completion.toComplL :
      SmoothCcTensorHs g r s 0 →L[ℝ]
        UniformSpace.Completion (SmoothCcTensorHs g r s 0)).toLinearMap
  let e₂ : SmoothCcTensor g r s →ₗ[ℝ] TensorL2 r s g :=
    (UniformSpace.Completion.toComplL :
      SmoothCcTensor g r s →L[ℝ]
        UniformSpace.Completion (SmoothCcTensor g r s)).toLinearMap
  f.extend e₁ e₂
    (by
      change DenseRange (UniformSpace.Completion.toComplL :
        SmoothCcTensorHs g r s 0 →L[ℝ]
          UniformSpace.Completion (SmoothCcTensorHs g r s 0))
      rw [show (UniformSpace.Completion.toComplL :
          SmoothCcTensorHs g r s 0 →
            UniformSpace.Completion (SmoothCcTensorHs g r s 0)) =
          ((↑) : SmoothCcTensorHs g r s 0 →
            UniformSpace.Completion (SmoothCcTensorHs g r s 0)) from
        UniformSpace.Completion.coe_toComplL]
      exact UniformSpace.Completion.denseRange_coe)
    ⟨C₁, by
      intro S
      have hfS : f S = S.toCcTensor := rfl
      have he₂T : ‖e₂ (f S)‖ = ‖S.toCcTensor‖ := by
        rw [hfS]
        change ‖((S.toCcTensor : SmoothCcTensor g r s) :
          UniformSpace.Completion (SmoothCcTensor g r s))‖ =
          ‖S.toCcTensor‖
        exact UniformSpace.Completion.norm_coe S.toCcTensor
      have he₁S : ‖e₁ S‖ = ‖S‖ := by
        change ‖((S : SmoothCcTensorHs g r s 0) :
          UniformSpace.Completion (SmoothCcTensorHs g r s 0))‖ = ‖S‖
        exact UniformSpace.Completion.norm_coe S
      rw [he₂T, he₁S]
      have hS_norm : ‖S‖ =
          (tensorPouSobolevHsNorm (I := I) (M := M) g 0 S.toCcTensor).toReal :=
        smoothCcTensorHs_norm_eq (I := I) (M := M) g S
      rw [hS_norm]
      exact h_norm_le S.toCcTensor⟩
    (by
      change DenseRange (UniformSpace.Completion.toComplL :
        SmoothCcTensor g r s →L[ℝ]
          UniformSpace.Completion (SmoothCcTensor g r s))
      rw [show (UniformSpace.Completion.toComplL :
          SmoothCcTensor g r s →
            UniformSpace.Completion (SmoothCcTensor g r s)) =
          ((↑) : SmoothCcTensor g r s →
            UniformSpace.Completion (SmoothCcTensor g r s)) from
        UniformSpace.Completion.coe_toComplL]
      exact UniformSpace.Completion.denseRange_coe)
    ⟨C₂, by
      intro T
      have hfsymmT : f.symm T = ⟨T⟩ := rfl
      have he₁ST : ‖e₁ (f.symm T)‖ = ‖(⟨T⟩ : SmoothCcTensorHs g r s 0)‖ := by
        rw [hfsymmT]
        change ‖((⟨T⟩ : SmoothCcTensorHs g r s 0) :
          UniformSpace.Completion (SmoothCcTensorHs g r s 0))‖ =
          ‖(⟨T⟩ : SmoothCcTensorHs g r s 0)‖
        exact UniformSpace.Completion.norm_coe
          (⟨T⟩ : SmoothCcTensorHs g r s 0)
      have he₂T : ‖e₂ T‖ = ‖T‖ := by
        change ‖((T : SmoothCcTensor g r s) :
          UniformSpace.Completion (SmoothCcTensor g r s))‖ = ‖T‖
        exact UniformSpace.Completion.norm_coe T
      rw [he₁ST, he₂T]
      have hT_norm : ‖(⟨T⟩ : SmoothCcTensorHs g r s 0)‖ =
          (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal := by
        have := smoothCcTensorHs_norm_eq (I := I) (M := M) g
          (⟨T⟩ : SmoothCcTensorHs g r s 0)
        simpa using this
      rw [hT_norm]
      exact h_norm_ge T⟩

theorem exists_tensorPouSobolevHsNorm_zero_le_const_mul_norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ T : SmoothCcTensor g r s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal ≤ C₂ * ‖T‖ :=
  DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm_zero_toReal_le_norm
    (I := I) (M := M) g r s

noncomputable def TensorPouSobolevHilbert.toTensorL2ContinuousLinearEquivOfForward
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (C₁ : ℝ)
    (h_norm_le : ∀ T : SmoothCcTensor g r s,
      ‖T‖ ≤ C₁ * (tensorPouSobolevHsNorm (I := I) (M := M) g 0 T).toReal) :
    TensorPouSobolevHilbert g r s 0 ≃L[ℝ] TensorL2 r s g :=
  TensorPouSobolevHilbert.toTensorL2ContinuousLinearEquiv
    (I := I) (M := M) g r s C₁
    (exists_tensorPouSobolevHsNorm_zero_le_const_mul_norm
      (I := I) (M := M) g r s).choose
    h_norm_le
    (exists_tensorPouSobolevHsNorm_zero_le_const_mul_norm
      (I := I) (M := M) g r s).choose_spec.2

end IntrinsicSobolev
end Sobolev
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Hilbert/L2BanachIsomorphism.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Equivalence/SecondOrder.lean ======
section


open DifferentialGeometry.Analysis.Sobolev.HebeyBlock
    DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral
namespace SobolevScale

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Analysis.Sobolev.HebeyBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorPouSobolevHs_order2_equiv_pouSobolev
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        c * (tensorPouSobolevNorm (I := I) (M := M) g 2 T).toReal ≤
            (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ∧
          (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ≤
            C * (tensorPouSobolevNorm (I := I) (M := M) g 2 T).toReal :=
  tensorPouSobolevHsNorm_equiv_tensorPouSobolevNorm
    (I := I) (M := M) g r s 2

def tensorHsOrder2IsometryEquivTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorHs (I := I) (M := M) g r s 2 ≃ₗᵢ[ℝ] TensorL2 r s g :=
  (tensorHsEquivOfFractionalPower (I := I) (M := M)
      (g := g) (r := r) (s := s) 2 0).trans
    (tensorHsZeroEquivL2 (I := I) (M := M)
      (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
        (I := I) (M := M) g r s))

def Order2NormEquivOnSmooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Nspec : SmoothCcTensor g r s → ℝ) (C₁ C₂ : ℝ) : Prop :=
  (∀ T : SmoothCcTensor g r s,
      Nspec T ≤ C₁ * (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal) ∧
    (∀ T : SmoothCcTensor g r s,
      (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ≤ C₂ * Nspec T)

noncomputable def smoothCcTensorHs2LinearEquiv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensorHs g r s 2 ≃ₗ[ℝ] SmoothCcTensor g r s where
  toFun := SmoothCcTensorHs.toCcTensor
  invFun := fun T => ⟨T⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' S T := SmoothCcTensorHs.toCcTensor_add S T
  map_smul' c S := SmoothCcTensorHs.toCcTensor_smul c S

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothCcTensorHs2_norm_eq
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensorHs g r s 2) :
    ‖S‖ = (tensorPouSobolevHsNorm (I := I) (M := M) g 2 S.toCcTensor).toReal := by
  rcases S with ⟨T⟩
  have h1 := tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g (k := 2) T
  have h2 : ‖((⟨T⟩ : SmoothCcTensorHs g r s 2) :
        TensorPouSobolevHilbert g r s 2)‖ =
      ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖ :=
    UniformSpace.Completion.norm_coe (⟨T⟩ : SmoothCcTensorHs g r s 2)
  have h_eq : SmoothCcTensor.toHs (g := g) (r := r) (s := s) 2 T =
      ((⟨T⟩ : SmoothCcTensorHs g r s 2) :
        TensorPouSobolevHilbert g r s 2) := rfl
  rw [h_eq] at h1
  linarith

noncomputable def tensorPouSobolevHilbertOrder2ContinuousLinearEquivOfNormEquiv
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (e₂ : SmoothCcTensor g r s →ₗ[ℝ] F)
    (he₂_dense : DenseRange e₂)
    (Nspec : SmoothCcTensor g r s → ℝ)
    (he₂_norm : ∀ T : SmoothCcTensor g r s, ‖e₂ T‖ = Nspec T)
    (C₁ C₂ : ℝ)
    (h_equiv : Order2NormEquivOnSmooth (I := I) (M := M) g r s Nspec C₁ C₂) :
    TensorPouSobolevHilbert g r s 2 ≃L[ℝ] F :=
  let f : SmoothCcTensorHs g r s 2 ≃ₗ[ℝ] SmoothCcTensor g r s :=
    smoothCcTensorHs2LinearEquiv (I := I) (M := M) g r s
  let e₁ : SmoothCcTensorHs g r s 2 →ₗ[ℝ] TensorPouSobolevHilbert g r s 2 :=
    (UniformSpace.Completion.toComplL :
      SmoothCcTensorHs g r s 2 →L[ℝ]
        UniformSpace.Completion (SmoothCcTensorHs g r s 2)).toLinearMap
  f.extend e₁ e₂
    (by
      change DenseRange (UniformSpace.Completion.toComplL :
        SmoothCcTensorHs g r s 2 →L[ℝ]
          UniformSpace.Completion (SmoothCcTensorHs g r s 2))
      rw [show (UniformSpace.Completion.toComplL :
          SmoothCcTensorHs g r s 2 →
            UniformSpace.Completion (SmoothCcTensorHs g r s 2)) =
          ((↑) : SmoothCcTensorHs g r s 2 →
            UniformSpace.Completion (SmoothCcTensorHs g r s 2)) from
        UniformSpace.Completion.coe_toComplL]
      exact UniformSpace.Completion.denseRange_coe)
    ⟨C₁, by
      intro S
      have hfS : f S = S.toCcTensor := rfl
      have he₂T : ‖e₂ (f S)‖ = Nspec S.toCcTensor := by
        rw [hfS]; exact he₂_norm S.toCcTensor
      have he₁S : ‖e₁ S‖ = ‖S‖ := by
        change ‖((S : SmoothCcTensorHs g r s 2) :
          UniformSpace.Completion (SmoothCcTensorHs g r s 2))‖ = ‖S‖
        exact UniformSpace.Completion.norm_coe S
      rw [he₂T, he₁S]
      have hS_norm : ‖S‖ =
          (tensorPouSobolevHsNorm (I := I) (M := M) g 2 S.toCcTensor).toReal :=
        smoothCcTensorHs2_norm_eq (I := I) (M := M) g S
      rw [hS_norm]
      exact h_equiv.1 S.toCcTensor⟩
    he₂_dense
    ⟨C₂, by
      intro T
      have hfsymmT : f.symm T = ⟨T⟩ := rfl
      have he₁ST : ‖e₁ (f.symm T)‖ = ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖ := by
        rw [hfsymmT]
        change ‖((⟨T⟩ : SmoothCcTensorHs g r s 2) :
          UniformSpace.Completion (SmoothCcTensorHs g r s 2))‖ =
          ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖
        exact UniformSpace.Completion.norm_coe
          (⟨T⟩ : SmoothCcTensorHs g r s 2)
      have he₂T : ‖e₂ T‖ = Nspec T := he₂_norm T
      rw [he₁ST, he₂T]
      have hT_norm : ‖(⟨T⟩ : SmoothCcTensorHs g r s 2)‖ =
          (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal := by
        have := smoothCcTensorHs2_norm_eq (I := I) (M := M) g
          (⟨T⟩ : SmoothCcTensorHs g r s 2)
        simpa using this
      rw [hT_norm]
      exact h_equiv.2 T⟩

end SobolevScale
end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Equivalence/SecondOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Equivalence/SecondOrderSpectralIterate.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral
namespace SobolevScale

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def order2ConnLapIterateL2Sum (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) : ℝ :=
  ∑ j ∈ Finset.range (2 + 1),
    ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖

omit [CompactSpace M] [I.Boundaryless] in
theorem order2IterateNspec_nonneg (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    0 ≤ order2ConnLapIterateL2Sum (I := I) (M := M) g T :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem exists_order2IterateNspec_le_tensorPouSobolevHsNorm
    (g : SmoothRiemannianMetric I M) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ T : SmoothCcTensor g 0 2,
        order2ConnLapIterateL2Sum (I := I) (M := M) g T ≤
          C₁ * (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal := by
  classical
  obtain ⟨Cl2, hCl2_nn, hCl2⟩ :=
    exists_l2Norm_le_toHs_zero (I := I) (M := M) g
  set Cdrop : ℕ → ℝ := fun j =>
    (exists_rawConnLapIter_toHs_le_toHs (I := I) (M := M) g j 0).choose with hCdrop_def
  have hCdrop_nn : ∀ j : ℕ, 0 ≤ Cdrop j := fun j =>
    (exists_rawConnLapIter_toHs_le_toHs (I := I) (M := M) g j 0).choose_spec.1
  have hCdrop_spec : ∀ (j : ℕ) (T : SmoothCcTensor g 0 2),
      ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) 0
          (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
        Cdrop j * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖ := fun j T =>
    (exists_rawConnLapIter_toHs_le_toHs (I := I) (M := M) g j 0).choose_spec.2 T
  set Cj : ℕ → ℝ := fun j => Cl2 * Cdrop j with hCj_def
  have hCj_nn : ∀ j : ℕ, 0 ≤ Cj j := fun j => mul_nonneg hCl2_nn (hCdrop_nn j)
  have hterm : ∀ (j : ℕ), j ≤ 2 → ∀ T : SmoothCcTensor g 0 2,
      ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
        Cj j * (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal := by
    intro j hj T
    set N2 : ℝ := (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal with hN2_def
    have hN2_nn : 0 ≤ N2 := ENNReal.toReal_nonneg
    have hstep2 :
        ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
          Cl2 * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) 0
            (rawTensorConnLapIter (I := I) g 0 2 j T)‖ :=
      hCl2 (rawTensorConnLapIter (I := I) g 0 2 j T)
    have hstep3 :
        ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) 0
            (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
          Cdrop j * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖ :=
      hCdrop_spec j T
    have hstep4 :
        ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖ ≤ N2 := by
      rw [hN2_def, ← tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g 2 T]
      have h0j : (0 + j) ≤ 2 := by omega
      exact toHs_norm_mono (I := I) (M := M) (g := g) (r := 0) (s := 2) h0j T
    calc ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖
        ≤ Cl2 * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) 0
            (rawTensorConnLapIter (I := I) g 0 2 j T)‖ := hstep2
      _ ≤ Cl2 * (Cdrop j * ‖SmoothCcTensor.toHs (g := g) (r := 0) (s := 2) (0 + j) T‖) :=
            mul_le_mul_of_nonneg_left hstep3 hCl2_nn
      _ ≤ Cl2 * (Cdrop j * N2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hstep4 (hCdrop_nn j)) hCl2_nn
      _ = (Cl2 * Cdrop j) * N2 := by ring
      _ = Cj j * N2 := by rw [hCj_def]
  refine ⟨∑ j ∈ Finset.range (2 + 1), Cj j,
    Finset.sum_nonneg (fun j _ => hCj_nn j), fun T => ?_⟩
  set N2 : ℝ := (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal with hN2_def
  have hN2_nn : 0 ≤ N2 := ENNReal.toReal_nonneg
  calc order2ConnLapIterateL2Sum (I := I) (M := M) g T
      = ∑ j ∈ Finset.range (2 + 1),
          ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ := rfl
    _ ≤ ∑ j ∈ Finset.range (2 + 1), Cj j * N2 := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) T
    _ = (∑ j ∈ Finset.range (2 + 1), Cj j) * N2 := by
        rw [Finset.sum_mul]

theorem exists_tensorPouSobolevHsNorm_le_order2IterateNspec
    (g : SmoothRiemannianMetric I M) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ T : SmoothCcTensor g 0 2,
        (tensorPouSobolevHsNorm (I := I) (M := M) g 2 T).toReal ≤
          C₂ * order2ConnLapIterateL2Sum (I := I) (M := M) g T := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    DifferentialGeometry.Analysis.Elliptic.exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter
      (I := I) (M := M) g 2 2
  exact ⟨C₂, hC₂_nn, fun T => hC₂ T⟩

theorem exists_Order2NormEquivOnSmooth (g : SmoothRiemannianMetric I M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      Order2NormEquivOnSmooth (I := I) (M := M) g 0 2
        (order2ConnLapIterateL2Sum (I := I) (M := M) g) C₁ C₂ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_order2IterateNspec_le_tensorPouSobolevHsNorm (I := I) (M := M) g
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    exists_tensorPouSobolevHsNorm_le_order2IterateNspec (I := I) (M := M) g
  exact ⟨C₁, C₂, hC₁_nn, hC₂_nn, hC₁, hC₂⟩

end SobolevScale
end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Equivalence/SecondOrderSpectralIterate.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Bounds/PartitionOfUnityNormComparison.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def ccSpectralEmbed (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (T : SmoothCcTensor g 0 2) :
    TensorHs (I := I) (M := M) g 0 2 σ where
  coeff i :=
    tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      (SmoothCcTensor.toL2 T) i
  weighted_summable :=
    smoothCcTensor_tensorL2Coeff_weighted_summable (I := I) (M := M) g σ T
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)

@[simp] theorem ccSpectralEmbed_coeff (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (T : SmoothCcTensor g 0 2)
    (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    (ccSpectralEmbed (I := I) (M := M) g σ T).coeff i =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        (SmoothCcTensor.toL2 T) i :=
  rfl

theorem ccSpectralEmbed_norm_sq_eq_tsum (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (T : SmoothCcTensor g 0 2) :
    ‖ccSpectralEmbed (I := I) (M := M) g σ T‖ ^ 2 =
      ∑' i : TensorEigenIdx (I := I) (M := M) g 0 2,
        tensorSobolevWeight (I := I) (M := M) i σ *
          (tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 T) i) ^ 2 := by
  rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M)
    (ccSpectralEmbed (I := I) (M := M) g σ T)]
  exact tsum_congr (fun i => by rw [ccSpectralEmbed_coeff])

theorem ccSpectralEmbed_norm_mono (g : SmoothRiemannianMetric I M)
    {σ τ : ℝ} (hστ : σ ≤ τ) (T : SmoothCcTensor g 0 2) :
    ‖ccSpectralEmbed (I := I) (M := M) g σ T‖ ≤
      ‖ccSpectralEmbed (I := I) (M := M) g τ T‖ := by
  have hnn_τ : 0 ≤ ‖ccSpectralEmbed (I := I) (M := M) g τ T‖ := norm_nonneg _
  have hsq : ‖ccSpectralEmbed (I := I) (M := M) g σ T‖ ^ 2 ≤
      ‖ccSpectralEmbed (I := I) (M := M) g τ T‖ ^ 2 := by
    rw [ccSpectralEmbed_norm_sq_eq_tsum, ccSpectralEmbed_norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum ?_ ?_ ?_
    · intro i
      have hbase : (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
        one_le_one_add_lambda (I := I) (M := M) i
      have hw : tensorSobolevWeight (I := I) (M := M) i σ ≤
          tensorSobolevWeight (I := I) (M := M) i τ := by
        unfold tensorSobolevWeight
        exact Real.rpow_le_rpow_of_exponent_le hbase hστ
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    · exact (ccSpectralEmbed (I := I) (M := M) g σ T).weighted_summable
    · exact (ccSpectralEmbed (I := I) (M := M) g τ T).weighted_summable
  exact le_of_sq_le_sq hsq hnn_τ

theorem ccSpectralEmbed_even_norm_sq_eq_oneMinusConnLap_l2
    (g : SmoothRiemannianMetric I M) (k : ℕ) (T : SmoothCcTensor g 0 2) :
    ‖ccSpectralEmbed (I := I) (M := M) g ((2 * k : ℕ) : ℝ) T‖ ^ 2 =
      ‖SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)‖ ^ 2 := by
  classical
  set h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2
    with hcompact_def
  rw [ccSpectralEmbed_norm_sq_eq_tsum]
  have h_term :
      (fun i : TensorEigenIdx (I := I) (M := M) g 0 2 =>
        tensorSobolevWeight (I := I) (M := M) i ((2 * k : ℕ) : ℝ) *
          (tensorL2Coeff (I := I) (M := M) h_compact
            (SmoothCcTensor.toL2 T) i) ^ 2) =
        fun i => (tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2
            (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) i) ^ 2 := by
    funext i
    rw [tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
      (I := I) (M := M) g h_compact T i k]
    rw [mul_pow]
    congr 1
    unfold tensorSobolevWeight
    rw [Real.rpow_natCast, mul_comm 2 k, pow_mul, sq]
  rw [h_term]
  exact tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M) h_compact
    (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))

theorem tensorL2Coeff_ofCompact_rawTensorConnLapSmooth
    (g : SmoothRiemannianMetric I M)
    (h_compact : IsCompactOperator
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventL2 (I := I) (M := M) g
      0 2))
    (T : SmoothCcTensor g 0 2) (i : TensorEigenIdx (I := I) (M := M) g 0 2) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (rawTensorConnLapSmooth (I := I) g 0 2 T)) i =
      (- TensorEigenIdx.lambda (I := I) (M := M) i) *
        tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 T) i := by
  have hraw_eq : rawTensorConnLapSmooth (I := I) g 0 2 T =
      T - oneMinusConnLapSmooth (I := I) g 0 2 T := by
    rw [show oneMinusConnLapSmooth (I := I) g 0 2 T =
        T - rawTensorConnLapSmooth (I := I) g 0 2 T from rfl]
    abel
  rw [hraw_eq, map_sub, sub_eq_add_neg,
    show (- SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 2 T)) =
      (-1 : ℝ) • SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 2 T) by
      rw [neg_one_smul],
    tensorL2Coeff_add, tensorL2Coeff_smul,
    tensorL2Coeff_ofCompact_oneMinusConnLapSmooth (I := I) (M := M) g h_compact T i]
  ring

theorem tensorL2Coeff_ofCompact_rawTensorConnLapIter
    (g : SmoothRiemannianMetric I M)
    (h_compact : IsCompactOperator
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventL2 (I := I) (M := M) g
      0 2))
    (T : SmoothCcTensor g 0 2) (i : TensorEigenIdx (I := I) (M := M) g 0 2) (j : ℕ) :
    tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)) i =
      (- TensorEigenIdx.lambda (I := I) (M := M) i) ^ j *
        tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 T) i := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [rawTensorConnLapIter_succ,
        tensorL2Coeff_ofCompact_rawTensorConnLapSmooth
          (I := I) (M := M) g h_compact (rawTensorConnLapIter (I := I) g 0 2 j T) i,
        ih, pow_succ]
      ring

theorem rawConnLapIter_l2_le_ccSpectralEmbed_even
    (g : SmoothRiemannianMetric I M) (j : ℕ) (T : SmoothCcTensor g 0 2) :
    ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
      ‖ccSpectralEmbed (I := I) (M := M) g ((2 * j : ℕ) : ℝ) T‖ := by
  classical
  set h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2
    with hcompact_def
  have hnn : 0 ≤ ‖ccSpectralEmbed (I := I) (M := M) g ((2 * j : ℕ) : ℝ) T‖ :=
    norm_nonneg _
  have hsq :
      ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ^ 2 ≤
        ‖ccSpectralEmbed (I := I) (M := M) g ((2 * j : ℕ) : ℝ) T‖ ^ 2 := by
    rw [ccSpectralEmbed_norm_sq_eq_tsum,
      ← tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T))]
    refine Summable.tsum_le_tsum ?_ ?_ ?_
    · intro i
      rw [tensorL2Coeff_ofCompact_rawTensorConnLapIter (I := I) (M := M) g h_compact T i j]
      set c := tensorL2Coeff (I := I) (M := M) h_compact (SmoothCcTensor.toL2 T) i with hc_def
      have hbase_nn : (0 : ℝ) ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
        tensor_lambda_nonneg (I := I) (M := M) i
      have hbase_le : TensorEigenIdx.lambda (I := I) (M := M) i ≤
          1 + TensorEigenIdx.lambda (I := I) (M := M) i := by linarith
      have hlhs_eq : ((- TensorEigenIdx.lambda (I := I) (M := M) i) ^ j * c) ^ 2 =
          (TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) * c ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm j 2,
          (even_two_mul j).neg_pow (TensorEigenIdx.lambda (I := I) (M := M) i)]
      rw [hlhs_eq]
      have hweight_eq : tensorSobolevWeight (I := I) (M := M) i ((2 * j : ℕ) : ℝ) =
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) := by
        unfold tensorSobolevWeight
        rw [Real.rpow_natCast]
      rw [hweight_eq]
      have hpow_le : (TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) ≤
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) :=
        pow_le_pow_left₀ hbase_nn hbase_le (2 * j)
      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg c)
    · exact tensorL2Coeff_summable_sq (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T))
    · exact (ccSpectralEmbed (I := I) (M := M) g ((2 * j : ℕ) : ℝ) T).weighted_summable
  exact le_of_sq_le_sq hsq hnn

theorem tensorPouSobolevHsNorm_le_ccSpectralEmbed (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g 0 2,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * ‖ccSpectralEmbed (I := I) (M := M) g ((2 * k : ℕ) : ℝ) T‖ := by
  classical
  obtain ⟨Cg, hCg_nn, hGarding⟩ :=
    DifferentialGeometry.Analysis.Elliptic.exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter
      (I := I) (M := M) g 2 k
  refine ⟨Cg * (k + 1), by positivity, fun T => ?_⟩
  set Nspec : ℝ := ‖ccSpectralEmbed (I := I) (M := M) g ((2 * k : ℕ) : ℝ) T‖ with hNspec_def
  have hNspec_nn : 0 ≤ Nspec := norm_nonneg _
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤ Nspec := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
        ‖ccSpectralEmbed (I := I) (M := M) g ((2 * j : ℕ) : ℝ) T‖ :=
      rawConnLapIter_l2_le_ccSpectralEmbed_even (I := I) (M := M) g j T
    have h2 : ‖ccSpectralEmbed (I := I) (M := M) g ((2 * j : ℕ) : ℝ) T‖ ≤ Nspec := by
      rw [hNspec_def]
      refine ccSpectralEmbed_norm_mono (I := I) (M := M) g ?_ T
      have : (2 * j : ℕ) ≤ (2 * k : ℕ) := by omega
      exact_mod_cast this
    exact le_trans h1 h2
  have hsum_le :
      ∑ j ∈ Finset.range (k + 1),
        ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ ≤
      (k + 1 : ℝ) * Nspec := by
    calc ∑ j ∈ Finset.range (k + 1),
            ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖
        ≤ ∑ _j ∈ Finset.range (k + 1), Nspec := Finset.sum_le_sum hterm
      _ = (k + 1 : ℝ) * Nspec := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal
      ≤ Cg * ∑ j ∈ Finset.range (k + 1),
          ‖SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 2 j T)‖ := hGarding T
    _ ≤ Cg * ((k + 1 : ℝ) * Nspec) := mul_le_mul_of_nonneg_left hsum_le hCg_nn
    _ = (Cg * (k + 1)) * Nspec := by ring

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Jet/Bounds/PartitionOfUnityNormComparison.lean ======
