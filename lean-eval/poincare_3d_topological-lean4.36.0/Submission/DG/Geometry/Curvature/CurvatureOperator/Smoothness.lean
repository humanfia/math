-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Alternating/Section.lean, DifferentialGeometry/Geometry/Metric/TensorInner/FiberMetric/Tensor0SMetricPullback.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/KernelNaturality.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/EndomorphismNaturality.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Smoothness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Tensor.Alternating.BundleMaps
import Submission.DG.Tensor.Multilinear.Bundle.Section
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import Submission.DG.Tensor.RSTensor.Functoriality.Pullback
import Submission.DG.Geometry.Curvature.CurvatureOperator.Kernel
import Submission.DG.Tensor.Alternating.Composition
import Submission.DG.Geometry.Curvature.CurvatureOperator.Endomorphism
import Submission.DG.Geometry.Connection.MetricTrace.CovariantDerivative
import Submission.DG.Bundle.SmoothSubbundle.Range
import Submission.DG.Geometry.Connection.Realization.SmoothSections

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Alternating/Section.lean ======
section


noncomputable section

open Bundle Set
open scoped Manifold Topology Bundle ContDiff

namespace DifferentialGeometry

abbrev AlternatingSection
    (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (n : WithTop ℕ∞) [hSmooth : ContMDiffVectorBundle n F E IB] (s : ℕ) :=
  let _ := hSmooth
  ContMDiffSection IB (F [⋀^Fin s]→L[𝕜] 𝕜) n
    (Bundle.continuousAlternatingMap 𝕜 (Fin s) F E 𝕜 (Bundle.Trivial B 𝕜))

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB]
variable {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {n : WithTop ℕ∞} [ContMDiffVectorBundle n F E IB]

namespace AlternatingSection

noncomputable def toMultilinearSection {s : ℕ}
    (α : AlternatingSection 𝕜 F IB E n s) :
    MultilinearSection 𝕜 F IB E n s :=
  ⟨fun x => (α x).toContinuousMultilinearMap,
    α.contMDiff_toFun.alternating_bundle_toMultilinear⟩

@[simp] theorem toMultilinearSection_apply {s : ℕ}
    (α : AlternatingSection 𝕜 F IB E n s) (x : B) :
    α.toMultilinearSection x = (α x).toContinuousMultilinearMap :=
  rfl

end AlternatingSection

namespace MultilinearSection

noncomputable def alternatization {s : ℕ}
    (α : MultilinearSection 𝕜 F IB E n s) :
    AlternatingSection 𝕜 F IB E n s :=
  ⟨fun x => ContinuousMultilinearMap.alternatizationCLM (α x),
    α.contMDiff_toFun.multilinear_bundle_alternatization⟩

@[simp] theorem alternatization_apply {s : ℕ}
    (α : MultilinearSection 𝕜 F IB E n s) (x : B) :
    α.alternatization x = ContinuousMultilinearMap.alternatizationCLM (α x) :=
  rfl

@[simp] theorem alternatization_toMultilinearSection [CharZero 𝕜] {s : ℕ}
    (α : AlternatingSection 𝕜 F IB E n s) :
    α.toMultilinearSection.alternatization = α := by
  apply ContMDiffSection.ext
  intro x
  exact ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap (α x)

end MultilinearSection

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Section.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/FiberMetric/Tensor0SMetricPullback.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem tensor0SPullbackCLE_product
    {r s : Nat} {x y : M}
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (A : Tensor0SSpace r I y) (B : Tensor0SSpace s I y) :
    tensor0SPullbackCLE (I := I) (M := M) (r + s) e
        (Tensor0SSpace.product A B) =
      Tensor0SSpace.product
        (tensor0SPullbackCLE (I := I) (M := M) r e A)
        (tensor0SPullbackCLE (I := I) (M := M) s e B) := by
  apply tensor0SSpace_ext (r + s) x
  intro v
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply,
    Tensor0SSpace.product_apply]
  rfl

theorem inner0S_tensor0SPullbackCLE
    (gSource gTarget : SmoothRiemannianMetric I M) (x y : M) (s : Nat)
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) =
      gSource.inner x u v)
    (A B : Tensor0SSpace s I y) :
    inner0S (I := I) gSource x s
        (tensor0SPullbackCLE (I := I) (M := M) s e A)
        (tensor0SPullbackCLE (I := I) (M := M) s e B) =
      inner0S (I := I) gTarget y s A B := by
  classical
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (I := I) gSource x
  let targetBasis := basis.map e
  have htarget : ∀ i j, gTarget.inner y (targetBasis i) (targetBasis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    change gTarget.inner y (e (basis i)) (e (basis j)) = _
    rw [hiso, horth]
  rw [inner0S_identity_eq_sum (I := I) gSource x s basis
      (metricInverseInBasis_of_orthonormal (I := I) gSource basis horth),
    inner0S_identity_eq_sum (I := I) gTarget y s targetBasis
      (metricInverseInBasis_of_orthonormal (I := I) gTarget targetBasis htarget)]
  apply Finset.sum_congr rfl
  intro slots _
  simp only [component0S_apply, tensor0SPullbackCLE_apply,
    tensor0SPullbackCLM_apply]
  congr 2

end DifferentialGeometry.Tensor0SBundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/FiberMetric/Tensor0SMetricPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/KernelNaturality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [T2Space M] in
theorem tensor0SPullbackCLE_twoFormTensorAt_congrLeft
    {x y : M} (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    tensor0SPullbackCLE (I := I) (M := M) 2 e
        (twoFormTensorAt (I := I)
          (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
            (ι := Fin 2) a)) =
      twoFormTensorAt (I := I) a := by
  apply tensor0SSpace_ext 2 x
  intro v
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply,
    twoFormTensorAt_apply]
  change a (fun i => e.symm (e (v i))) = a v
  congr 1
  funext i
  rw [e.symm_apply_apply]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorPairingAt_congrLeft
    (gSource gTarget : SmoothRiemannianMetric I M) (x y : M)
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) =
      gSource.inner x u v)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) y)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) gTarget y A
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) a)
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) b) =
      curvatureOperatorPairingAt (I := I) gSource x
        (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) a b := by
  unfold curvatureOperatorPairingAt
  congr 1
  rw [← DifferentialGeometry.Tensor0SBundle.inner0S_tensor0SPullbackCLE
    (I := I) gSource gTarget x y 4 e hiso]
  have hproduct :
      tensor0SPullbackCLE (I := I) (M := M) 4 e
          (Tensor0SSpace.product
            (twoFormTensorAt (I := I)
              (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
                (ι := Fin 2) a))
            (twoFormTensorAt (I := I)
              (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
                (ι := Fin 2) b))) =
        Tensor0SSpace.product
          (tensor0SPullbackCLE (I := I) (M := M) 2 e
            (twoFormTensorAt (I := I)
              (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
                (ι := Fin 2) a)))
          (tensor0SPullbackCLE (I := I) (M := M) 2 e
            (twoFormTensorAt (I := I)
              (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
                (ι := Fin 2) b))) := by
    simpa using DifferentialGeometry.Tensor0SBundle.tensor0SPullbackCLE_product
      (I := I) (r := 2) (s := 2) e
      (twoFormTensorAt (I := I)
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) a))
      (twoFormTensorAt (I := I)
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) b))
  rw [hproduct,
    tensor0SPullbackCLE_twoFormTensorAt_congrLeft,
    tensor0SPullbackCLE_twoFormTensorAt_congrLeft]
  rfl

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorKernelAt_map_congrLeft
    (gSource gTarget : SmoothRiemannianMetric I M) (x y : M)
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) =
      gSource.inner x u v)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
    Submodule.map
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2)).toLinearMap
        (curvatureOperatorKernelAt (I := I) gSource x
          (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A)) =
      curvatureOperatorKernelAt (I := I) gTarget y A := by
  let F :
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) ≃L[Real]
        (TangentSpace I y [⋀^Fin 2]→L[Real] Real) :=
    e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft (ι := Fin 2)
  apply le_antisymm
  · rintro beta ⟨alpha, halpha, rfl⟩
    intro gamma
    let delta := F.symm gamma
    have hpair := curvatureOperatorPairingAt_congrLeft
      (I := I) gSource gTarget x y e hiso A alpha delta
    have hdelta :
        e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
            (ι := Fin 2) delta = gamma := by
      change F (F.symm gamma) = gamma
      exact F.apply_symm_apply gamma
    rw [hdelta] at hpair
    have hpair' :
        curvatureOperatorPairingAt (I := I) gTarget y A
            (F alpha) gamma =
          curvatureOperatorPairingAt (I := I) gSource x
            (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A)
            alpha delta := by
      exact hpair
    change curvatureOperatorPairingAt (I := I) gTarget y A (F alpha) gamma = 0
    rw [hpair']
    exact halpha delta
  · intro beta hbeta
    refine ⟨F.symm beta, ?_, F.apply_symm_apply beta⟩
    intro alpha
    have hpair := curvatureOperatorPairingAt_congrLeft
      (I := I) gSource gTarget x y e hiso A (F.symm beta) alpha
    have hbetaApply :
        e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
            (ι := Fin 2) (F.symm beta) = beta := by
      change F (F.symm beta) = beta
      exact F.apply_symm_apply beta
    rw [hbetaApply] at hpair
    have hpair' :
        curvatureOperatorPairingAt (I := I) gTarget y A beta (F alpha) =
          curvatureOperatorPairingAt (I := I) gSource x
            (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A)
            (F.symm beta) alpha := by
      exact hpair
    rw [← hpair']
    exact hbeta (F alpha)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/KernelNaturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/EndomorphismNaturality.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

noncomputable local instance twoFormFiniteDimensionalNaturality (x : M) :
    FiniteDimensional Real
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite

omit [CompleteSpace E] [T2Space M] in
theorem twoFormMetricData_inner_congrLeft
    (gSource gTarget : SmoothRiemannianMetric I M) (x y : M)
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) =
      gSource.inner x u v)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    (twoFormMetricData (I := I) gTarget y).inner
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) a)
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) b) =
      (twoFormMetricData (I := I) gSource x).inner a b := by
  rw [twoFormMetricData_inner, twoFormMetricData_inner]
  rw [← DifferentialGeometry.Tensor0SBundle.inner0S_tensor0SPullbackCLE
    (I := I) gSource gTarget x y 2 e hiso]
  rw [tensor0SPullbackCLE_twoFormTensorAt_congrLeft,
    tensor0SPullbackCLE_twoFormTensorAt_congrLeft]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorEndomorphismAt_congrLeft
    (gSource gTarget : SmoothRiemannianMetric I M) (x y : M)
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) =
      gSource.inner x u v)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) y)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
        (ι := Fin 2)
        (curvatureOperatorEndomorphismAt (I := I) gSource x
          (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) a) =
      curvatureOperatorEndomorphismAt (I := I) gTarget y A
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2) a) := by
  let F :
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) ≃L[Real]
        (TangentSpace I y [⋀^Fin 2]→L[Real] Real) :=
    e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft (ι := Fin 2)
  apply (twoFormMetricData (I := I) gTarget y).flat.injective
  ext c
  let b := F.symm c
  have hc : F b = c := F.apply_symm_apply c
  calc
    (twoFormMetricData (I := I) gTarget y).inner
        (F (curvatureOperatorEndomorphismAt (I := I) gSource x
          (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) a)) c =
      (twoFormMetricData (I := I) gSource x).inner
        (curvatureOperatorEndomorphismAt (I := I) gSource x
          (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) a) b := by
            rw [← hc]
            exact twoFormMetricData_inner_congrLeft
              (I := I) gSource gTarget x y e hiso _ _
    _ = curvatureOperatorPairingAt (I := I) gSource x
        (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) a b :=
      twoFormMetricData_inner_curvatureOperatorEndomorphismAt
        (I := I) gSource x _ a b
    _ = curvatureOperatorPairingAt (I := I) gTarget y A (F a) (F b) :=
      (curvatureOperatorPairingAt_congrLeft
        (I := I) gSource gTarget x y e hiso A a b).symm
    _ = (twoFormMetricData (I := I) gTarget y).inner
        (curvatureOperatorEndomorphismAt (I := I) gTarget y A (F a)) (F b) :=
      (twoFormMetricData_inner_curvatureOperatorEndomorphismAt
        (I := I) gTarget y A (F a) (F b)).symm
    _ = (twoFormMetricData (I := I) gTarget y).inner
        (curvatureOperatorEndomorphismAt (I := I) gTarget y A (F a)) c := by
      rw [hc]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorImageAt_map_congrLeft
    (gSource gTarget : SmoothRiemannianMetric I M) (x y : M)
    (e : TangentSpace I x ≃ₗ[Real] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) =
      gSource.inner x u v)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
    Submodule.map
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2)).toLinearMap
        (curvatureOperatorImageAt (I := I) gSource x
          (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A)) =
      curvatureOperatorImageAt (I := I) gTarget y A := by
  let F :
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) ≃L[Real]
        (TangentSpace I y [⋀^Fin 2]→L[Real] Real) :=
    e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft (ι := Fin 2)
  apply le_antisymm
  · rintro beta ⟨alpha, ⟨gamma, hgamma⟩, rfl⟩
    refine ⟨F gamma, ?_⟩
    change curvatureOperatorEndomorphismAt (I := I) gTarget y A (F gamma) = F alpha
    calc
      curvatureOperatorEndomorphismAt (I := I) gTarget y A (F gamma) =
          F (curvatureOperatorEndomorphismAt (I := I) gSource x
            (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) gamma) :=
        (curvatureOperatorEndomorphismAt_congrLeft
          (I := I) gSource gTarget x y e hiso A gamma).symm
      _ = F alpha := congrArg F hgamma
  · intro beta hbeta
    obtain ⟨gamma, hgamma⟩ := hbeta
    refine ⟨F.symm beta, ?_, F.apply_symm_apply beta⟩
    refine ⟨F.symm gamma, ?_⟩
    apply F.injective
    calc
      F (curvatureOperatorEndomorphismAt (I := I) gSource x
          (algebraicCurvatureTensorPullbackCLE (I := I) (M := M) e A) (F.symm gamma)) =
        curvatureOperatorEndomorphismAt (I := I) gTarget y A (F (F.symm gamma)) :=
          curvatureOperatorEndomorphismAt_congrLeft
            (I := I) gSource gTarget x y e hiso A (F.symm gamma)
      _ = curvatureOperatorEndomorphismAt (I := I) gTarget y A gamma := by
        rw [F.apply_symm_apply]
      _ = beta := hgamma
      _ = F (F.symm beta) := (F.apply_symm_apply beta).symm

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/EndomorphismNaturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Smoothness.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

noncomputable local instance twoFormModelFiniteDimensional :
    FiniteDimensional Real (E [⋀^Fin 2]→L[Real] Real) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real E)).finiteDimensional_of_finite

noncomputable local instance twoFormFiniteDimensionalSmoothness (x : M) :
    FiniteDimensional Real
      (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite

private def curvatureOperatorInterleave : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective ![0, 2, 4, 5, 1, 3] (by decide)

private def curvatureOperatorSlotEquiv {Idx : Type*} :
    (Fin 4 → Idx) ≃ Idx × Idx × (Fin 2 → Idx) where
  toFun s := (s 0, s 1, ![s 2, s 3])
  invFun p := ![p.1, p.2.1, p.2.2 0, p.2.2 1]
  left_inv s := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨i, j, tail⟩
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
    · funext q
      fin_cases q <;> simp

private theorem sum_curvatureOperatorSlotEquiv
    {Idx : Type*} [Fintype Idx]
    (f : (Fin 4 → Idx) → Real) :
    ∑ slots : Fin 4 → Idx, f slots =
      ∑ i : Idx, ∑ j : Idx, ∑ tail : Fin 2 → Idx,
        f ![i, j, tail 0, tail 1] := by
  classical
  have h := Equiv.sum_comp (curvatureOperatorSlotEquiv (Idx := Idx))
    (fun p => f (curvatureOperatorSlotEquiv.symm p))
  simp only [Equiv.symm_apply_apply] at h
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

private noncomputable def curvatureOperatorContractedTensorAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    Tensor0SSpace 2 I x :=
  (-1 / 2 : Real) •
    metricTraceFirstTwo0STensor (I := I) g
      (metricTraceFirstTwo0STensor (I := I) g
        ((Tensor0SSpace.product A (twoFormTensorAt (I := I) a)).domDomCongr
          curvatureOperatorInterleave))

omit [CompleteSpace E] [T2Space M] in
private theorem metricTraceFirstTwo0STensor_eq_sum_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    {s : ℕ} (T : Tensor0SSpace (s + 2) I x)
    (tail : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) g T tail =
      ∑ i : Idx, T (metricTraceInput (I := I) (basis i) (basis i) tail) := by
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Idx))
      (metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth)]
  unfold metricTrace0S2InBasis
  simp [identityInvMetric, diagonalInvMetric]

omit [CompleteSpace E] [T2Space M] in
private theorem tensor0SFieldProduct_apply_local
    {s q : ℕ}
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) s)
    (B : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) q)
    (x : M) :
    tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x =
      Tensor0SSpace.product (A x) (B x) := by
  apply tensor0SSpace_ext (s + q) x
  intro v
  change tensor0SSpaceFiberContinuousLinearEquiv (I := I) (s + q) x
      (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) v = _
  unfold tensor0SFieldProduct MultilinearSection.product
  change Bundle.continuousMultilinearMap.productFun
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x (A x))
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) q x (B x)) v = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply,
    Tensor0SSpace.product_apply]
  simp only [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]

omit [FiniteDimensional Real E] [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorInterleavedProduct_traceInput_apply
    {x : M} (A : Tensor0SSpace 4 I x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real)
    (U V : TangentSpace I x) (tail : Fin 2 → TangentSpace I x) :
    ((Tensor0SSpace.product A (twoFormTensorAt (I := I) a)).domDomCongr
        curvatureOperatorInterleave)
        (metricTraceInput (I := I) U U
          (metricTraceInput (I := I) V V tail)) =
      A ![U, V, tail 0, tail 1] * a ![U, V] := by
  have hslots :
      metricTraceInput (I := I) U U
          (metricTraceInput (I := I) V V tail) =
        ![U, U, V, V, tail 0, tail 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots]
  rw [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
  change A _ * a _ = A ![U, V, tail 0, tail 1] * a ![U, V]
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorContractedTensorAt_apply_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace 4 I x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real)
    (tail : Fin 2 → TangentSpace I x) :
    curvatureOperatorContractedTensorAt (I := I) g x A a tail =
      (-1 / 2 : Real) * ∑ i : Idx, ∑ j : Idx,
        A ![basis i, basis j, tail 0, tail 1] * a ![basis i, basis j] := by
  unfold curvatureOperatorContractedTensorAt
  rw [Tensor0SSpace.smul_apply]
  rw [metricTraceFirstTwo0STensor_eq_sum_orthonormal
    (I := I) g x basis horth]
  change (-1 / 2 : Real) * _ = _
  refine congrArg (fun z => (-1 / 2 : Real) * z) ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [metricTraceFirstTwo0STensor_eq_sum_orthonormal
    (I := I) g x basis horth]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact curvatureOperatorInterleavedProduct_traceInput_apply
    (I := I) A a (basis i) (basis j) tail

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorPairingAt_eq_sum_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorPairingAt (I := I) g x A a b =
      -(1 / 2 : Real) * ∑ i : Idx, ∑ j : Idx,
        ∑ tail : Fin 2 → Idx,
          (A : Tensor0SSpace 4 I x)
              ![basis i, basis j, basis (tail 0), basis (tail 1)] *
            a ![basis i, basis j] *
            b ![basis (tail 0), basis (tail 1)] := by
  rw [curvatureOperatorPairingAt,
    DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 4 basis
      (metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth),
    sum_curvatureOperatorSlotEquiv]
  refine congrArg (fun z => -(1 / 2 : Real) * z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun tail _ => ?_
  simp only [component0S_apply]
  rw [Tensor0SSpace.product_apply]
  let v : Fin 4 → TangentSpace I x :=
    fun q => basis (![i, j, tail 0, tail 1] q)
  change (A : Tensor0SSpace 4 I x) v *
      (twoFormTensorAt (I := I) a (v ∘ Fin.castAdd 2) *
        twoFormTensorAt (I := I) b (v ∘ Fin.natAdd 2)) = _
  have hv : v = ![basis i, basis j, basis (tail 0), basis (tail 1)] := by
    funext q
    fin_cases q <;> rfl
  rw [hv]
  change (A : Tensor0SSpace 4 I x)
      ![basis i, basis j, basis (tail 0), basis (tail 1)] *
      (a ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.castAdd 2) *
        b ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.natAdd 2)) = _
  have hfirst :
      ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.castAdd 2) =
        ![basis i, basis j] := by
    funext q
    fin_cases q <;> rfl
  have hlast :
      ((![basis i, basis j, basis (tail 0), basis (tail 1)] :
          Fin 4 → TangentSpace I x) ∘ Fin.natAdd 2) =
        ![basis (tail 0), basis (tail 1)] := by
    funext q
    fin_cases q <;> rfl
  rw [hfirst, hlast]
  ring

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorContractedTensorAt_skew
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real)
    (X Y : TangentSpace I x) :
    curvatureOperatorContractedTensorAt (I := I) g x A a ![X, Y] =
      -curvatureOperatorContractedTensorAt (I := I) g x A a ![Y, X] := by
  classical
  let addV : AddCommGroup (TangentSpace I x) := inferInstance
  let modV : Module Real (TangentSpace I x) := inferInstance
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ addV modV D.toCore
  let : AddCommGroup (TangentSpace I x) := addV
  let : Module Real (TangentSpace I x) := modV
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let basis := stdOrthonormalBasis Real (TangentSpace I x)
  have horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    change D.inner (basis i) (basis j) = if i = j then (1 : Real) else 0
    rw [← D.toCore_inner]
    exact basis.inner_eq_ite i j
  rw [curvatureOperatorContractedTensorAt_apply_orthonormal
      (I := I) g x basis.toBasis horth,
    curvatureOperatorContractedTensorAt_apply_orthonormal
      (I := I) g x basis.toBasis horth]
  have hlast := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp hA).2.1
  have hsum :
      (∑ i, ∑ j,
          A ![basis i, basis j, X, Y] * a ![basis i, basis j]) =
        -∑ i, ∑ j,
          A ![basis i, basis j, Y, X] * a ![basis i, basis j] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := hlast (basis i) (basis j) X Y
    unfold tensor04StandardAt at hij
    have hvecXY : ![basis i, basis j, X, Y] =
        vec4 (I := I) (basis i) (basis j) X Y := by
      funext q
      fin_cases q <;> rfl
    have hvecYX : ![basis i, basis j, Y, X] =
        vec4 (I := I) (basis i) (basis j) Y X := by
      funext q
      fin_cases q <;> rfl
    rw [hvecXY, hvecYX, hij]
    ring
  change (-1 / 2 : Real) *
      (∑ i, ∑ j, A ![basis i, basis j, X, Y] * a ![basis i, basis j]) =
    -((-1 / 2 : Real) *
      (∑ i, ∑ j, A ![basis i, basis j, Y, X] * a ![basis i, basis j]))
  rw [hsum]
  ring

private noncomputable def curvatureOperatorContractedFormAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    TangentSpace I x [⋀^Fin 2]→L[Real] Real :=
  ContinuousAlternatingMap.mk
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
      (curvatureOperatorContractedTensorAt (I := I) g x A a))
    (by
      intro v i j hv hij
      have h01 : v 0 = v 1 := by
        fin_cases i <;> fin_cases j <;> simp_all
      have hs := curvatureOperatorContractedTensorAt_skew
        (I := I) g x A hA a (v 0) (v 1)
      rw [h01] at hs
      have hvect : v = ![v 0, v 1] := by
        funext q
        fin_cases q <;> rfl
      change curvatureOperatorContractedTensorAt (I := I) g x A a v = 0
      rw [hvect, h01]
      linarith)

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorContractedFormAt_toMultilinear
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    (curvatureOperatorContractedFormAt (I := I) g x A hA a).toContinuousMultilinearMap =
      tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
        (curvatureOperatorContractedTensorAt (I := I) g x A a) :=
  rfl

private noncomputable def twoFormTensorSection
    (a : AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2) :
    Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 2 := by
  letI := tensor0SBundleTopology (I := I) (M := M) 2
  exact a.toMultilinearSection

omit [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorSection_apply
    (a : AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2)
    (x : M) :
    twoFormTensorSection (I := I) a x = twoFormTensorAt (I := I) (a x) := by
  unfold twoFormTensorSection AlternatingSection.toMultilinearSection twoFormTensorAt
  rfl

private noncomputable def curvatureOperatorContractedSection
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (a : AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2) :
    MultilinearSection Real E I (TangentSpace I : M → Type _) ∞ 2 :=
  (-1 / 2 : Real) •
    metricTraceFirstTwoField (I := I) (M := M) g
      (metricTraceFirstTwoField (I := I) (M := M) g
        (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) curvatureOperatorInterleave
          (tensor0SFieldProduct (∞ : WithTop ℕ∞) A
            (twoFormTensorSection (I := I) a))))

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorContractedSection_apply
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (a : AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2)
    (x : M) :
    curvatureOperatorContractedSection (I := I) g A a x =
      curvatureOperatorContractedTensorAt (I := I) g x (A x) (a x) := by
  unfold curvatureOperatorContractedSection curvatureOperatorContractedTensorAt
  change (-1 / 2 : Real) •
      metricTraceFirstTwoField (I := I) (M := M) g
        (metricTraceFirstTwoField (I := I) (M := M) g
          (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) curvatureOperatorInterleave
            (tensor0SFieldProduct (∞ : WithTop ℕ∞) A
              (twoFormTensorSection (I := I) a)))) x = _
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwoField_apply,
    Tensor0SField.domDomCongr_apply]
  rw [tensor0SFieldProduct_apply_local, twoFormTensorSection_apply]

private noncomputable def curvatureOperatorAppliedSection
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (a : AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2) :
    AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2 :=
  (curvatureOperatorContractedSection (I := I) g A a).alternatization

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorAppliedSection_apply
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : AlternatingSection Real E I (TangentSpace I : M → Type _) ∞ 2)
    (x : M) :
    curvatureOperatorAppliedSection (I := I) g A a x =
      curvatureOperatorContractedFormAt (I := I) g x (A x) (hA x) (a x) := by
  unfold curvatureOperatorAppliedSection
  rw [MultilinearSection.alternatization_apply]
  change ContinuousMultilinearMap.alternatizationCLM
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
        (curvatureOperatorContractedSection (I := I) g A a x)) = _
  rw [curvatureOperatorContractedSection_apply]
  rw [← curvatureOperatorContractedFormAt_toMultilinear]
  exact ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap _

omit [CompleteSpace E] [T2Space M] in
private theorem twoFormTensorAt_curvatureOperatorContractedFormAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    twoFormTensorAt (I := I)
        (curvatureOperatorContractedFormAt (I := I) g x A hA a) =
      curvatureOperatorContractedTensorAt (I := I) g x A a := by
  apply tensor0SSpace_ext 2 x
  intro v
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
      (curvatureOperatorContractedTensorAt (I := I) g x A a)) v = _
  exact tensor0SSpaceFiberContinuousLinearEquiv_apply_apply
    (I := I) (M := M) 2 x
    (curvatureOperatorContractedTensorAt (I := I) g x A a) v

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorContractedTensorAt_pairing
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    inner0S (I := I) g x 2
        (curvatureOperatorContractedTensorAt (I := I) g x A a)
        (twoFormTensorAt (I := I) b) =
      curvatureOperatorPairingAt (I := I) g x ⟨A, hA⟩ a b := by
  classical
  let addV : AddCommGroup (TangentSpace I x) := inferInstance
  let modV : Module Real (TangentSpace I x) := inferInstance
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ addV modV D.toCore
  let : AddCommGroup (TangentSpace I x) := addV
  let : Module Real (TangentSpace I x) := modV
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let basis := stdOrthonormalBasis Real (TangentSpace I x)
  have horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    change D.inner (basis i) (basis j) = if i = j then (1 : Real) else 0
    rw [← D.toCore_inner]
    exact basis.inner_eq_ite i j
  have hinv := metricInverseInBasis_identity_of_orthonormal
    (I := I) g basis.toBasis horth
  have hleft :
      inner0S (I := I) g x 2
          (curvatureOperatorContractedTensorAt (I := I) g x A a)
          (twoFormTensorAt (I := I) b) =
        (-1 / 2 : Real) *
          ∑ tail : Fin 2 → Fin (Module.finrank Real (TangentSpace I x)),
            ∑ i, ∑ j,
              A ![basis i, basis j, basis (tail 0), basis (tail 1)] *
                a ![basis i, basis j] *
                b ![basis (tail 0), basis (tail 1)] := by
    rw [DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum (I := I) g x 2 basis.toBasis hinv]
    simp only [component0S_apply, twoFormTensorAt_apply]
    simp_rw [curvatureOperatorContractedTensorAt_apply_orthonormal
      (I := I) g x basis.toBasis horth]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail _ => ?_
    have hb : (fun q : Fin 2 => basis.toBasis (tail q)) =
        ![basis (tail 0), basis (tail 1)] := by
      funext q
      fin_cases q <;> rfl
    rw [hb]
    have hsum :
        (∑ i, ∑ j,
            A ![basis.toBasis i, basis.toBasis j,
                basis.toBasis (tail 0), basis.toBasis (tail 1)] *
              a ![basis.toBasis i, basis.toBasis j]) =
          ∑ i, ∑ j,
            A ![basis i, basis j, basis (tail 0), basis (tail 1)] *
              a ![basis i, basis j] := by
      rfl
    rw [hsum]
    calc
      ((-1 / 2 : Real) * ∑ i, ∑ j,
            A ![basis i, basis j,
                basis (tail 0), basis (tail 1)] *
              a ![basis i, basis j]) *
          b ![basis (tail 0), basis (tail 1)] =
        (-1 / 2 : Real) *
          ((∑ i, ∑ j,
              A ![basis i, basis j, basis (tail 0), basis (tail 1)] *
                a ![basis i, basis j]) *
            b ![basis (tail 0), basis (tail 1)]) := by ring
      _ = _ := by
        rw [Finset.sum_mul]
        refine congrArg (fun z => (-1 / 2 : Real) * z) ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
  rw [hleft, curvatureOperatorPairingAt_eq_sum_orthonormal
    (I := I) g x basis.toBasis horth]
  rw [show (-1 / 2 : Real) = -(1 / 2 : Real) by ring]
  rw [Finset.sum_comm]
  refine congrArg (fun z => -(1 / 2 : Real) * z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun tail _ => ?_
  rfl

omit [CompleteSpace E] [T2Space M] in
private theorem curvatureOperatorContractedFormAt_eq_endomorphism
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 4 I x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real) :
    curvatureOperatorContractedFormAt (I := I) g x A hA a =
      curvatureOperatorEndomorphismAt (I := I) g x ⟨A, hA⟩ a := by
  apply (twoFormMetricData (I := I) g x).flat.injective
  ext b
  change (twoFormMetricData (I := I) g x).inner
      (curvatureOperatorContractedFormAt (I := I) g x A hA a) b =
    (twoFormMetricData (I := I) g x).inner
      (curvatureOperatorEndomorphismAt (I := I) g x ⟨A, hA⟩ a) b
  rw [twoFormMetricData_inner, twoFormTensorAt_curvatureOperatorContractedFormAt,
    curvatureOperatorContractedTensorAt_pairing,
    twoFormMetricData_inner_curvatureOperatorEndomorphismAt]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorEndomorphismAt_apply_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[Real] Real)
    (v w : TangentSpace I x) :
    curvatureOperatorEndomorphismAt (I := I) g x A a ![v, w] =
      (-1 / 2 : Real) * ∑ i : Idx, ∑ j : Idx,
        (A : Tensor0SSpace 4 I x) ![basis i, basis j, v, w] *
          a ![basis i, basis j] := by
  rw [← curvatureOperatorContractedFormAt_eq_endomorphism]
  change curvatureOperatorContractedTensorAt (I := I) g x A a ![v, w] = _
  exact curvatureOperatorContractedTensorAt_apply_orthonormal g x basis horth A a ![v, w]

omit [CompleteSpace E] [T2Space M] in
theorem curvatureOperatorEndomorphismAt_elementaryCovector_apply
    {n : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (i j : Fin n) (v w : TangentSpace I x) :
    curvatureOperatorEndomorphismAt (I := I) g x A
      (ContinuousAlternatingMap.elementaryCovector basis.cDualBasis ![i,j]) ![v,w] =
      -(A : Tensor0SSpace 4 I x) ![basis i,basis j,v,w] := by
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x basis horth A]
  have hbeta (p q : Fin n) :
      ContinuousAlternatingMap.elementaryCovector basis.cDualBasis ![i, j]
        ![basis p, basis q] =
        (if i = p then 1 else 0) * (if j = q then 1 else 0) -
          (if i = q then 1 else 0) * (if j = p then 1 else 0) := by
    rw [ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Module.Basis.cDualBasis_apply_self]
  simp only [hbeta, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]
  have hfirst := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp A.property).1
    (basis i) (basis j) v w
  have hvec (a b c d : TangentSpace I x) :
      tensor04StandardAt (A : Tensor0SSpace 4 I x) a b c d =
        (A : Tensor0SSpace 4 I x) ![a,b,c,d] := by
    unfold tensor04StandardAt
    congr 1
    funext q
    fin_cases q <;> rfl
  simp only [hvec] at hfirst
  linarith

noncomputable def curvatureOperatorEndomorphismField
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ∀ x : M, (TangentSpace I x [⋀^Fin 2]→L[Real] Real) →L[Real]
      TangentSpace I x [⋀^Fin 2]→L[Real] Real :=
  fun x => curvatureOperatorEndomorphismAt (I := I) g x ⟨A x, hA x⟩

omit [CompleteSpace E] [T2Space M] in
@[simp] theorem curvatureOperatorEndomorphismField_apply
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (x : M) :
    curvatureOperatorEndomorphismField (I := I) g A hA x =
      curvatureOperatorEndomorphismAt (I := I) g x ⟨A x, hA x⟩ :=
  rfl

omit [CompleteSpace E] in
theorem curvatureOperatorEndomorphismField_contMDiff
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ContMDiff I
      (I.prod 𝓘(Real,
        (E [⋀^Fin 2]→L[Real] Real) →L[Real] E [⋀^Fin 2]→L[Real] Real)) ∞
      (fun x => TotalSpace.mk'
        ((E [⋀^Fin 2]→L[Real] Real) →L[Real] E [⋀^Fin 2]→L[Real] Real)
        (E := fun y : M =>
          (TangentSpace I y [⋀^Fin 2]→L[Real] Real) →L[Real]
            TangentSpace I y [⋀^Fin 2]→L[Real] Real)
        x (curvatureOperatorEndomorphismField (I := I) g A hA x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E [⋀^Fin 2]→L[Real] Real)
    (V₁ := fun y : M => TangentSpace I y [⋀^Fin 2]→L[Real] Real)
    (F₂ := E [⋀^Fin 2]→L[Real] Real)
    (V₂ := fun y : M => TangentSpace I y [⋀^Fin 2]→L[Real] Real)
    (φ := curvatureOperatorEndomorphismField (I := I) g A hA)
  intro a
  refine (curvatureOperatorAppliedSection (I := I) g A a).contMDiff.congr ?_
  intro x
  rw [curvatureOperatorEndomorphismField_apply,
    curvatureOperatorAppliedSection_apply,
    curvatureOperatorContractedFormAt_eq_endomorphism]

noncomputable def curvatureOperatorImageSubbundle
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (k : ℕ)
    (hrank : ∀ x, Module.finrank Real
      (curvatureOperatorImageAt (I := I) g x ⟨A x, hA x⟩) = k) :
    ContMDiffVectorSubbundle
      (I := I) (F := E [⋀^Fin 2]→L[Real] Real)
      (V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[Real] Real)
      (n := (∞ : WithTop ℕ∞)) :=
  ContMDiffVectorSubbundle.range
    (curvatureOperatorEndomorphismField (I := I) g A hA)
    (curvatureOperatorEndomorphismField_contMDiff (I := I) g A hA)
    k (by
      intro x
      rw [curvatureOperatorEndomorphismField_apply]
      exact hrank x)

omit [CompleteSpace E] in
@[simp] theorem curvatureOperatorImageSubbundle_fiber
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (k : ℕ)
    (hrank : ∀ x, Module.finrank Real
      (curvatureOperatorImageAt (I := I) g x ⟨A x, hA x⟩) = k)
    (x : M) :
    (curvatureOperatorImageSubbundle (I := I) g A hA k hrank).fiber x =
      curvatureOperatorImageAt (I := I) g x ⟨A x, hA x⟩ := by
  rw [curvatureOperatorImageSubbundle,
    ContMDiffVectorSubbundle.range_fiber,
    curvatureOperatorEndomorphismField_apply]
  rfl

omit [CompleteSpace E] in
@[simp] theorem curvatureOperatorImageSubbundle_rank
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (∞ : WithTop ℕ∞) 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (k : ℕ)
    (hrank : ∀ x, Module.finrank Real
      (curvatureOperatorImageAt (I := I) g x ⟨A x, hA x⟩) = k) :
    (curvatureOperatorImageSubbundle (I := I) g A hA k hrank).rank = k := by
  rw [curvatureOperatorImageSubbundle,
    ContMDiffVectorSubbundle.range_rank]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Smoothness.lean ======
