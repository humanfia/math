-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/CometricRaise.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Metric/CometricRaiseCovariantDerivative.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/ParallelRaiseJetBounds.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/JetTower.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantOrderFibreNormBounds
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.InverseMetric
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Norm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/CometricRaise.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def cometricRaiseSlot0FieldFun (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) (x : M) : Tensor0SBundle.TensorRSSpace 1 (s + 1) I x :=
  cometricRaiseSlot0Fib g₀ s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
      (unitTensor (I := I) (M := M) x))

noncomputable def cometricRaiseSlot0FieldSection (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) :=
  letI : NormedAddCommGroup (TensorRSModel 1 (s + 1) ℝ E) :=
    Tensor0SBundle.tensorRSModelNormedAddCommGroup 1 (s + 1)
  letI : NormedSpace ℝ (TensorRSModel 1 (s + 1) ℝ E) :=
    Tensor0SBundle.tensorRSModelNormedSpace 1 (s + 1)
  letI : TopologicalSpace (TotalSpace (TensorRSModel 1 (s + 1) ℝ E)
      (fun y : M => TensorRSSpace 1 (s + 1) I y)) :=
    Tensor0SBundle.tensorRSBundleTopology 1 (s + 1)
  letI : FiberBundle (TensorRSModel 1 (s + 1) ℝ E)
      (fun y : M => TensorRSSpace 1 (s + 1) I y) :=
    Tensor0SBundle.tensorRSBundleFiber 1 (s + 1)
  letI : VectorBundle ℝ (TensorRSModel 1 (s + 1) ℝ E)
      (fun y : M => TensorRSSpace 1 (s + 1) I y) :=
    Tensor0SBundle.tensorRSBundle_vector 1 (s + 1)
  letI : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel 1 (s + 1) ℝ E)
      (fun y : M => TensorRSSpace 1 (s + 1) I y) I :=
    Tensor0SBundle.tensorRSBundle_smooth ∞ 1 (s + 1)
  (⟨cometricRaiseSlot0FieldFun (I := I) (M := M) g₀ s S,
      cometricRaiseSlot0Fib_section_contMDiff (I := I) g₀ s
        (fun x : M =>
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
            (unitTensor (I := I) (M := M) x))
        (contMDiff_unitEvalSection (I := I) (M := M) g₀ (s + 2) S)⟩ :
    ContMDiffSection I (TensorRSModel 1 (s + 1) ℝ E) ∞ (fun y : M => TensorRSSpace 1 (s + 1) I y))

def cometricRaiseSlot0Field (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) : SmoothCcTensor g₀ 1 (s + 1) where
  toSection := cometricRaiseSlot0FieldSection (I := I) (M := M) g₀ s S
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] lemma cometricRaiseSlot0Field_toSection (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) (x : M) :
    (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x =
      cometricRaiseSlot0Fib g₀ s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
          (unitTensor (I := I) (M := M) x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma cometricRaiseSlot0Fib_clm_apply (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (D : Tensor0SSpace (s + 2) I x) (om : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        cometricRaiseSlot0Fib g₀ s x D) om =
      Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x
        (inverseMetricSharpFib (I := I) g₀ x om) D := by
  rfl

noncomputable def koszulCovecCc (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 3 :=
  (1 / 2 : ℝ) •
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2)
          (ccTensor02SymmCovGrad3 (I := I) g₀ T)
        + domDomCongrSection (I := I) g₀ (finRotate 3) (ccTensor02SymmCovGrad3 (I := I) g₀ T)
        - domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (ccTensor02SymmCovGrad3 (I := I) g₀ T))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma koszulCovecCc_unitModel (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (x : M) (a b c : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      (1 / 2 : ℝ) *
        (unitModel (I := I) (M := M) g₀ 3 (ccTensor02SymmCovGrad3 (I := I) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x c]
          + unitModel (I := I) (M := M) g₀ 3 (ccTensor02SymmCovGrad3 (I := I) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x c]
          - unitModel (I := I) (M := M) g₀ 3 (ccTensor02SymmCovGrad3 (I := I) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a]) := by
  classical
  set W : SmoothCcTensor g₀ 0 3 := ccTensor02SymmCovGrad3 (I := I) g₀ T with hW
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E),
      unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀ σ W) x m =
        unitModel (I := I) (M := M) g₀ 3 W x (fun i => m (σ i)) := by
    intro σ m
    rw [domDomCongrSection_unitModel (I := I) g₀ σ W x,
      ContinuousMultilinearMap.domDomCongr_apply]
  have hlin : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      (1 / 2 : ℝ) *
        (unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 3) 2) W) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b]
          + unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀ (finRotate 3) W) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b]
          - unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀
              (Equiv.swap (1 : Fin 3) 2) W) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
              tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b]) := by
    simp only [koszulCovecCc, unitModel, SmoothCcTensor.toSection_smul,
      SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_smul, ContMDiffSection.coe_add,
      ContMDiffSection.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
]
    rfl
  rw [hlin, hperm, hperm, hperm]
  have e1 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
      tangentSpaceModelContinuousLinearEquiv (I := I) x a,
      tangentSpaceModelContinuousLinearEquiv (I := I) x b] : Fin 3 → E)
      ((Equiv.swap (0 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x b,
        tangentSpaceModelContinuousLinearEquiv (I := I) x a,
        tangentSpaceModelContinuousLinearEquiv (I := I) x c] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have e2 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
      tangentSpaceModelContinuousLinearEquiv (I := I) x a,
      tangentSpaceModelContinuousLinearEquiv (I := I) x b] : Fin 3 → E)
      ((finRotate 3) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
        tangentSpaceModelContinuousLinearEquiv (I := I) x b,
        tangentSpaceModelContinuousLinearEquiv (I := I) x c] := by
    funext i; fin_cases i <;> simp [finRotate_apply]
  have e3 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
      tangentSpaceModelContinuousLinearEquiv (I := I) x a,
      tangentSpaceModelContinuousLinearEquiv (I := I) x b] : Fin 3 → E)
      ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
        tangentSpaceModelContinuousLinearEquiv (I := I) x b,
        tangentSpaceModelContinuousLinearEquiv (I := I) x a] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e1, e2, e3]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/CometricRaise.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Metric/CometricRaiseCovariantDerivative.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma interior_toModel_eval (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (w : Fin s → E) :
    Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) w) := by
  have h1 : Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) =
      Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) s
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
        (Tensor0SSpace.toModel D) := rfl
  rw [h1]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma interior_product_eq_tensor0S_curry (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) :
    Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D =
      Tensor0SBundle.tensor0SCurry (I := I) (M := M) s x D v := by
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  rw [interior_toModel_eval (I := I) (M := M) s x v D w]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := D) (v0 := v) (vs := w)]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDeriv_one_eq_dualToCotangent_cotangentCov
    (g₀ : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun y : M => Tensor0SSpace 1 I y))
    (x : M) (v0 : TangentSpace I x) :
    Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
        (fun y : M => w y) x v0 =
      dualToCotangent (I := I)
        ((cotangentCov (LeviCivita (I := I) g₀)).toFun
          (fun b : M => cotangentToCLM (I := I) (w b)) x v0) := by
  classical
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro u
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent]
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
  have hDmd : TensorSectionMDiffAt (I := I) 1 (fun y : M => w y) x :=
    (w.contMDiff x).mdifferentiableAt (by norm_num)
  have hbridge := tensor0SCovariantDerivative_one_cotangentToCLM
    (I := I) g₀ (fun y : M => w y) hDmd Y v0
  have hθmd : MDiffAtCotangent (I := I) (fun b : M => cotangentToCLM (I := I) (w b)) x := by
    have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) b
          (cotangentToCLM (I := I) (w b))) :=
      cotangentToCLMField_contMDiff (I := I) w
    exact (h1 x).mdifferentiableAt (by norm_num)
  have hYmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing (LeviCivita (I := I) g₀)
    (θ := fun b : M => cotangentToCLM (I := I) (w b)) hθmd (Y := fun b : M => Y b) hYmd v0
  rw [show cotangentToDual (I := I)
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => w y) x v0) u
      = cotangentToCLM (I := I)
          (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
            (fun y : M => w y) x v0) u from rfl]
  rw [← hYx]
  rw [hbridge, hpair]
  simp only [add_sub_cancel_right, ContinuousLinearMap.coe_coe]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDeriv_sharp_field_eq (g₀ : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (Tensor0SModel 1 ℝ E) ∞ (fun y : M => Tensor0SSpace 1 I y))
    {x : M} (v0 : TangentSpace I x)
    (hsharp : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (inverseMetricSharpFib (I := I) g₀ y (w y))) x) :
    (LeviCivita (I := I) g₀).toFun
        (fun y : M => inverseMetricSharpFib (I := I) g₀ y (w y)) x v0 =
      inverseMetricSharpFib (I := I) g₀ x
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => w y) x v0) := by
  rw [inverseMetricSharpField_covGrad_eq_zero (I := I) g₀ (fun y : M => w y) hsharp v0]
  rw [covDeriv_one_eq_dualToCotangent_cotangentCov (I := I) (M := M) g₀ w x v0]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivAt_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) (x : M) (v : E) :
    tensorCovDerivAt (I := I) (M := M) g₀ 1 (s + 1)
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) x v =
      cometricRaiseSlot0Fib (I := I) g₀ s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x v)
          (unitTensor (I := I) (M := M) x)) := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y) (n := (⊤ : ℕ∞)) x D
  set Wsec : Π y : M, Tensor0SSpace (s + 2) I y :=
    fun y => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 2) I y from S.toSection y)
      (unitTensor (I := I) (M := M) y) with hWsec
  have hYsharp_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (inverseMetricSharpFib (I := I) g₀ y (w y))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (inverseMetricSharpField_contMDiff (I := I) g₀) w.contMDiff
  set Ysharp : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => inverseMetricSharpFib (I := I) g₀ y (w y), hYsharp_smooth⟩ with hYsharp_def
  have hYsharp_app : ∀ y : M, Ysharp y = inverseMetricSharpFib (I := I) g₀ y (w y) :=
    fun _ => rfl
  have hraiseToSection : ∀ y : M,
      (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection y) =
        cometricRaiseSlot0Fib (I := I) g₀ s y (Wsec y) := fun y =>
    cometricRaiseSlot0Field_toSection (I := I) (M := M) g₀ s S y
  have hWsec_at : TensorSectionMDiffAt (I := I) (s + 2) Wsec x :=
    (contMDiff_unitEvalSection (I := I) (M := M) g₀ (s + 2) S x).mdifferentiableAt (by norm_num)
  have hDderiv : Tensor0SNabla.tensor0SCovariantDerivative I M (s + 2)
      (LeviCivita (I := I) g₀) Wsec x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x v)
        (unitTensor (I := I) (M := M) x) := by
    rw [tensorCovDerivAt_def]
    exact (tensorRSCovariantDerivative_zeroS_unit_eval (I := I) (M := M) g₀ (s + 2)
      S.toSection x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)).symm
  rw [← hw]
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x _ (w x)]
  rw [interior_product_eq_tensor0S_curry (I := I) (M := M) (s + 1) x
    (inverseMetricSharpFib (I := I) g₀ x (w x)) _]
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 1 (s + 1)
    (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) x v]
  have hHL := TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) 1 (s + 1)
    (LeviCivita (I := I) g₀) (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection w x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
  rw [hHL]
  have hfun : (fun y : M => (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection y) (w y)) =
      (fun y : M => Tensor0SNabla.curriedSection I M Wsec y (Ysharp y)) := by
    funext y
    rw [hraiseToSection y]
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s y (Wsec y) (w y)]
    rw [interior_product_eq_tensor0S_curry (I := I) (M := M) (s + 1) y
      (inverseMetricSharpFib (I := I) g₀ y (w y)) (Wsec y)]
    rw [Tensor0SNabla.curriedSection_apply, hYsharp_app y]
  have hτD : (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x)
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => w y) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)) =
      Tensor0SNabla.curriedSection I M Wsec x
        (inverseMetricSharpFib (I := I) g₀ x
          (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
            (fun y : M => w y) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v))) := by
    rw [hraiseToSection x]
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x (Wsec x)
      (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
        (fun y : M => w y) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v))]
    rw [interior_product_eq_tensor0S_curry (I := I) (M := M) (s + 1) x
      (inverseMetricSharpFib (I := I) g₀ x
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => w y) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v))) (Wsec x)]
    rw [Tensor0SNabla.curriedSection_apply]
  rw [hfun]
  rw [tensor0SCovariantDerivative_curriedSection_hom_leibniz (I := I) (M := M) g₀ (s + 1)
    Wsec hWsec_at Ysharp ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)]
  rw [hτD]
  rw [show (fun y : M => Ysharp y) =
      (fun y : M => inverseMetricSharpFib (I := I) g₀ y (w y)) from funext hYsharp_app]
  rw [covDeriv_sharp_field_eq (I := I) (M := M) g₀ w
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
    (hYsharp_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  rw [add_sub_cancel_right, hDderiv, hYsharp_app x]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covGrad_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 (s + 2)) :
    covGrad (I := I) (M := M) g₀ 1 (s + 1) (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ (s + 1)
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin (s + 2 + 1)) 1)
          (covGrad (I := I) (M := M) g₀ 0 (s + 2) S)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SBundle.Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  set W' : SmoothCcTensor g₀ 0 (s + 2 + 1) :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin (s + 2 + 1)) 1)
      (covGrad (I := I) (M := M) g₀ 0 (s + 2) S) with hW'
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 (s + 1)
    (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S) x D m]
  rw [tensorCovDerivAt_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s S x (m 0)]
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x (m 0))
      (unitTensor (I := I) (M := M) x)) D]
  rw [interior_toModel_eval (I := I) (M := M) (s + 1) x (inverseMetricSharpFib (I := I) g₀ x D)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        tensorCovDerivAt (I := I) (M := M) g₀ 0 (s + 2) S x (m 0))
      (unitTensor (I := I) (M := M) x)) (Matrix.vecTail m)]
  rw [cometricRaiseSlot0Field_toSection (I := I) (M := M) g₀ (s + 1) W' x]
  rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ (s + 1) x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from W'.toSection x)
      (unitTensor (I := I) (M := M) x)) D]
  rw [interior_toModel_eval (I := I) (M := M) (s + 2) x (inverseMetricSharpFib (I := I) g₀ x D)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from W'.toSection x)
      (unitTensor (I := I) (M := M) x)) m]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from W'.toSection x)
          (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ (s + 2 + 1) W' x from rfl]
  rw [hW', domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin (s + 2 + 1)) 1)
    (covGrad (I := I) (M := M) g₀ 0 (s + 2) S) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show unitModel (I := I) (M := M) g₀ (s + 2 + 1)
        (covGrad (I := I) (M := M) g₀ 0 (s + 2) S) x =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2 + 1) I x from
            (covGrad (I := I) (M := M) g₀ 0 (s + 2) S).toSection x)
          (unitTensor (I := I) (M := M) x)) from rfl]
  have harg : (fun i : Fin (s + 2 + 1) =>
        (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x D))
            m : Fin (s + 2 + 1) → E)
          ((Equiv.swap (0 : Fin (s + 2 + 1)) 1) i)) =
      Fin.cons (m 0)
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x D))
          (Matrix.vecTail m)) := by
    have h1eq : (1 : Fin (s + 2 + 1)) = Fin.succ (0 : Fin (s + 2)) := by
      apply Fin.ext
      simp
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Equiv.swap_apply_left, h1eq, Fin.cons_succ, Fin.cons_zero]
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [h1eq]
        simp only [Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ]
      · have hne0 : (Fin.succ (Fin.succ k) : Fin (s + 2 + 1)) ≠ 0 := Fin.succ_ne_zero _
        have hne1 : (Fin.succ (Fin.succ k) : Fin (s + 2 + 1)) ≠ 1 := by
          rw [h1eq]
          exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp only [Fin.cons_succ, Matrix.vecTail, Function.comp_apply]
  rw [harg]
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 (s + 2) S x
    (unitTensor (I := I) (M := M) x)
    (Fin.cons (m 0)
      (Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₀ x D))
        (Matrix.vecTail m)))]
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Metric/CometricRaiseCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/ParallelRaiseJetBounds.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_eq_tensorInnerPointwise tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma real_quarter_scale_bound {S R : ℝ}
    (hS : S ≤ 4 * R ^ 2 + 4 * R ^ 2 + 2 * R ^ 2) :
    (1 / 2 : ℝ) ^ 2 * S ≤ 10 * R ^ 2 := by
  nlinarith [hS]

private lemma real_split_triple_bound {S AB A B C R : ℝ}
    (h1 : S ≤ 2 * AB + 2 * C) (h2 : AB ≤ 2 * A + 2 * B)
    (hA : A ≤ R ^ 2) (hB : B ≤ R ^ 2) (hC : C ≤ R ^ 2) :
    S ≤ 4 * R ^ 2 + 4 * R ^ 2 + 2 * R ^ 2 := by
  linarith

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma iteratedCovGrad_smul (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul' (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (k : ℕ) (hk : k ≤ a + 1) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
        ((iteratedCovGrad (I := I) g₀ 0 2 k (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
      R ^ 2 := by
  have hswap_inv : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
      ((iteratedCovGrad (I := I) g₀ 0 2 k
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
        ((iteratedCovGrad (I := I) g₀ 0 2 k T).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 2) 1) T k x
  set A := iteratedCovGrad (I := I) g₀ 0 2 k T with hA
  set B := iteratedCovGrad (I := I) g₀ 0 2 k
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) with hB
  have hiter : iteratedCovGrad (I := I) g₀ 0 2 k (ccTensor02Symm (I := I) (M := M) g₀ T) =
      (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by
    rw [hA, hB]; exact iteratedCovGrad_ccTensor02Symm_eq (I := I) (M := M) g₀ T k
  have htoSec : ((iteratedCovGrad (I := I) g₀ 0 2 k
        (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x : TensorRSSpace 0 (2 + k) I x) =
      (1 / 2 : ℝ) • (A.toSection x) + (1 / 2 : ℝ) • (B.toSection x) := by
    rw [hiter]
    rw [show (((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B).toSection x) =
        ((1 / 2 : ℝ) • A).toSection x + ((1 / 2 : ℝ) • B).toSection x from by
      rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add]; rfl]
    rw [show (((1 / 2 : ℝ) • A).toSection x) = (1 / 2 : ℝ) • (A.toSection x) from by
        rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul]; rfl,
      show (((1 / 2 : ℝ) • B).toSection x) = (1 / 2 : ℝ) • (B.toSection x) from by
        rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul]; rfl]
  rw [htoSec]
  have hRA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (A.toSection x) ≤ R ^ 2 :=
    hTjet k hk x
  have hRB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (B.toSection x) ≤ R ^ 2 := by
    rw [hswap_inv]; exact hTjet k hk x
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
          ((1 / 2 : ℝ) • (A.toSection x) + (1 / 2 : ℝ) • (B.toSection x))
      ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x ((1 / 2 : ℝ) • (A.toSection x)) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x
            ((1 / 2 : ℝ) • (B.toSection x)) :=
        riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (2 + k) x _ _
    _ = (1 / 2 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (A.toSection x) +
          (1 / 2 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + k) x (B.toSection x) := by
        rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul', DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul']; ring
    _ ≤ (1 / 2 : ℝ) * R ^ 2 + (1 / 2 : ℝ) * R ^ 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hRA (by norm_num)
        · exact mul_le_mul_of_nonneg_left hRB (by norm_num)
    _ = R ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (σ : Equiv.Perm (Fin 3)) (i : ℕ) (hi : i ≤ a) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i
          (domDomCongrSection (I := I) g₀ σ (ccTensor02SymmCovGrad3 (I := I) g₀ T))).toSection x) ≤
      R ^ 2 := by
  rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ
    (ccTensor02SymmCovGrad3 (I := I) g₀ T) i x]
  have hcomm := riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 0 2 i
    (ccTensor02Symm (I := I) g₀ T) x
  have hbnd := riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ a T hTjet (i + 1) (by omega) x
  exact le_trans (le_of_eq hcomm) hbnd

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    {R : ℝ}
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (i : ℕ) (hi : i ≤ a) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      10 * R ^ 2 := by
  set W : SmoothCcTensor g₀ 0 3 := ccTensor02SymmCovGrad3 (I := I) g₀ T with hW
  set DA : SmoothCcTensor g₀ 0 3 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2) W with hDA
  set DB : SmoothCcTensor g₀ 0 3 := domDomCongrSection (I := I) g₀ (finRotate 3) W with hDB
  set DC : SmoothCcTensor g₀ 0 3 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2) W with hDC
  have hkos : koszulCovecCc (I := I) g₀ T = (1 / 2 : ℝ) • (DA + DB - DC) := by
    rw [koszulCovecCc, hDA, hDB, hDC, hW]
  have hiter : iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T) =
      (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 3 i (DA + DB - DC) := by
    rw [hkos, iteratedCovGrad_smul]
  have hsub : iteratedCovGrad (I := I) g₀ 0 3 i (DA + DB - DC) =
      iteratedCovGrad (I := I) g₀ 0 3 i DA + iteratedCovGrad (I := I) g₀ 0 3 i DB -
        iteratedCovGrad (I := I) g₀ 0 3 i DC := by
    rw [sub_eq_add_neg, sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_neg]
  have htoSec : ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x :
        TensorRSSpace 0 (3 + i) I x) =
      (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x -
        (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) := by
    rw [hiter, hsub]
    simp only [SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_sub,
      SmoothCcTensor.toSection_add, ContMDiffSection.coe_smul, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
  set PA := (iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x with hPA
  set PB := (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x with hPB
  set PC := (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x with hPC
  have hbA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PA ≤ R ^ 2 :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le (I := I) (M := M) g₀ a T hTjet
      (Equiv.swap (0 : Fin 3) 2) i hi x
  have hbB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PB ≤ R ^ 2 :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le (I := I) (M := M) g₀ a T hTjet
      (finRotate 3) i hi x
  have hbC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC ≤ R ^ 2 :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongr_ccTensor02SymmCovGrad3_le (I := I) (M := M) g₀ a T hTjet
      (Equiv.swap (1 : Fin 3) 2) i hi x
  rw [htoSec, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul']
  have hnegC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (-PC) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC := by
    have hh := DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul' (I := I) (M := M) g₀ 0 (3 + i) x (-1 : ℝ) PC
    rw [neg_one_smul] at hh
    rw [hh]; norm_num
  have hsum : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB - PC) ≤
      4 * R ^ 2 + 4 * R ^ 2 + 2 * R ^ 2 := by
    have h1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    exact real_split_triple_bound h1 h2 hbA hbB hbC
  exact real_quarter_scale_bound hsum

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/ParallelRaiseJetBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/JetTower.lean ======
section


open DifferentialGeometry.TensorMetric (coframeS coframeS_apply coframeS_zero_eq_unitZeroSec
  exists_tangent_orthonormalBasis_with_norm_sum fiberNormSqComponent riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (metricCauchySchwarzBound
    ccTensorBilinSymm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def raisedKoszulJetBase (R δ : ℝ) : ℝ :=
  2 * ((Module.finrank ℝ E : ℝ) + 1) * (1 + R) * (1 / (1 - δ))

noncomputable def raisedKoszulComponentBound (R δ : ℝ) (i : ℕ) : ℝ :=
  raisedKoszulJetBase (E := E) R δ ^ (2 * (i + 1) ^ 2)

noncomputable def raisedKoszulJetBound (R δ : ℝ) (i : ℕ) : ℝ :=
  (Module.finrank ℝ E : ℝ) ^ (3 + i) * raisedKoszulComponentBound (E := E) R δ i

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma raisedKoszulJetBase_nonneg (R δ : ℝ) (hR : 0 ≤ R) (hδ1 : δ < 1) :
    0 ≤ raisedKoszulJetBase (E := E) R δ := by
  have h1 : 0 < 1 - δ := by linarith
  unfold raisedKoszulJetBase
  apply mul_nonneg
  · apply mul_nonneg
    · positivity
    · linarith
  · exact div_nonneg zero_le_one h1.le

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma raisedKoszulComponentBound_nonneg (R δ : ℝ) (hR : 0 ≤ R) (hδ1 : δ < 1) (i : ℕ) :
    0 ≤ raisedKoszulComponentBound (E := E) R δ i := by
  unfold raisedKoszulComponentBound
  exact pow_nonneg (raisedKoszulJetBase_nonneg R δ hR hδ1) _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma raisedKoszulJetBound_nonneg (R δ : ℝ) (hR : 0 ≤ R) (hδ1 : δ < 1) (i : ℕ) :
    0 ≤ raisedKoszulJetBound (E := E) R δ i := by
  unfold raisedKoszulJetBound
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (raisedKoszulComponentBound_nonneg R δ hR hδ1 i)

omit [FiniteDimensional ℝ E] in
lemma ten_R_sq_le_raisedKoszulComponentBound {R : ℝ} (hR : 0 ≤ R) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (i : ℕ) :
    10 * R ^ 2 ≤ raisedKoszulComponentBound (E := E) R δ i := by
  rw [raisedKoszulComponentBound]
  have hden : (0 : ℝ) < 1 - δ := by linarith
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    have hne : Module.finrank ℝ E ≠ 0 := NeZero.ne _
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hinv1 : (1 : ℝ) ≤ 1 / (1 - δ) := by
    rw [le_div_iff₀ hden]; linarith
  have hBR : (0 : ℝ) ≤ 1 + R := by linarith
  have hA : (4 : ℝ) ≤ 2 * ((Module.finrank ℝ E : ℝ) + 1) := by linarith
  have hbase_ge : 4 * (1 + R) ≤ raisedKoszulJetBase (E := E) R δ := by
    unfold raisedKoszulJetBase
    calc 4 * (1 + R) = 4 * (1 + R) * 1 := (mul_one _).symm
      _ ≤ 2 * ((Module.finrank ℝ E : ℝ) + 1) * (1 + R) * (1 / (1 - δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA hBR) hinv1 (by norm_num) (by positivity)
  have h4R0 : (0 : ℝ) ≤ 4 * (1 + R) := by positivity
  have hbase_sq : (4 * (1 + R)) ^ 2 ≤ raisedKoszulJetBase (E := E) R δ ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self h4R0 hbase_ge
  have h10 : 10 * R ^ 2 ≤ (4 * (1 + R)) ^ 2 := by nlinarith [sq_nonneg R, hR]
  have h4Rge1 : (1 : ℝ) ≤ 4 * (1 + R) := by nlinarith [hR]
  have hbase1 : (1 : ℝ) ≤ raisedKoszulJetBase (E := E) R δ := le_trans h4Rge1 hbase_ge
  have hexp : 2 ≤ 2 * (i + 1) ^ 2 := by
    have h1 : 1 ≤ (i + 1) ^ 2 := Nat.one_le_pow 2 (i + 1) (by omega)
    omega
  have hpow : raisedKoszulJetBase (E := E) R δ ^ 2 ≤
      raisedKoszulJetBase (E := E) R δ ^ (2 * (i + 1) ^ 2) :=
    pow_le_pow_right₀ hbase1 hexp
  calc 10 * R ^ 2 ≤ (4 * (1 + R)) ^ 2 := h10
    _ ≤ raisedKoszulJetBase (E := E) R δ ^ 2 := hbase_sq
    _ ≤ raisedKoszulJetBase (E := E) R δ ^ (2 * (i + 1) ^ 2) := hpow

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_eq_sum_componentSq_of_horth
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (S : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r s x S =
      ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J) ^ 2 := by
  classical
  have : Nonempty (Fin n) := by
    rw [hn]
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  have he_li : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g₀.inner x (e k) (∑ j ∈ fs, c j • e j) = 0 := by rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g₀.inner x (e k) (c j • e j) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [map_smul, horth k j, smul_eq_mul]
    rw [Finset.sum_congr rfl h_pull] at h_zero
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero])
      (fun hk => absurd hk_mem hk)] at h_zero
    rwa [ite_eq_left rfl, mul_one] at h_zero
  have hrank : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin, hrank]; exact hn
  set bse := basisOfLinearIndependentOfCardEqFinrank he_li hcard with hbse_def
  have hbse : ∀ i : Fin n, bse i = e i := by
    intro i; rw [hbse_def, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ r s x S e bse hn hbse
    horth

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_sq_le_riemannianFiberNormSq
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (S : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J) ^ 2 ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ r s x S := by
  classical
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_horth (I := I) (M := M) g₀ r s x S e hn horth]
  calc (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J) ^ 2
      ≤ ∑ J' : Fin s → Fin n,
          (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J') ^ 2 :=
        Finset.single_le_sum (fun J' _ => sq_nonneg _) (Finset.mem_univ J)
    _ ≤ ∑ K' : Fin r → Fin n, ∑ J' : Fin s → Fin n,
          (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K' J') ^ 2 :=
        Finset.single_le_sum
          (fun K' _ => Finset.sum_nonneg (fun J' _ => sq_nonneg _)) (Finset.mem_univ K)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma interior_product_toModel_eval (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (w : Fin s → E) :
    Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) w) := by
  have h1 : Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) =
      Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) s
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
        (Tensor0SSpace.toModel D) := rfl
  rw [h1]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma coframeS_one_eq_g0FlatCLM' (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 1 → Fin n) :
    coframeS (I := I) (M := M) g₀ x 1 e K = g0FlatCLM (I := I) g₀ x (e (K 0)) := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply, cotangentToDual_apply,
    cotangentToDual_apply]
  rw [show coframeS (I := I) (M := M) g₀ x 1 e K (fun _ : Fin 1 => w) =
      ∏ k : Fin 1, g₀.inner x (e (K k)) w from coframeS_apply (I := I) (M := M) g₀ x 1 e K _]
  rw [Fin.prod_univ_one]
  rw [g0FlatCLM_apply, dualToCotangent_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_zero_toModel
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 s)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 0 → Fin n) (L : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 0 s (S.toSection x) n e K L =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
          (unitTensor (I := I) (M := M) x))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (L k))) := by
  rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 0 s (S.toSection x) n e K L =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
        (coframeS (I := I) (M := M) g₀ x 0 e K) (fun k => e (L k)) from rfl]
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g₀ x e K]
  rw [Tensor0SSpace.toModel_apply_tangent]
  rw [show unitZeroSec (I := I) (M := M) x =
    unitTensor (I := I) (M := M) x from rfl]
  rw [Tensor0SSpace.eval_eq]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 (s + 2))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin (s + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J =
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
        (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J) := by
  classical
  set D : Tensor0SSpace (s + 2) I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
      (unitTensor (I := I) (M := M) x) with hD
  have hLHS : fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (K 0)))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
          ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J =
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x)
          (coframeS (I := I) (M := M) g₀ x 1 e K)
          (fun k => e (J k)) from rfl]
    rw [coframeS_one_eq_g0FlatCLM' (I := I) (M := M) g₀ x e K]
    rw [cometricRaiseSlot0Field_toSection]
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x D (g0FlatCLM (I := I) g₀ x (e (K 0)))]
    rw [inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x (e (K 0))]
    rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x (e (K 0)) D
            (fun k => e (J k)) : ℝ) =
        Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x (e (K 0)) D)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) from
      (Tensor0SSpace.toModel_apply_tangent _ _).symm]
    rw [interior_product_toModel_eval (I := I) (M := M) (s + 1) x (e (K 0)) D
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))]
  have hRHS : fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
        (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J) =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (K 0)))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))) := by
    rw [fiberNormSqComponent_zero_toModel (I := I) (M := M) g₀ (s + 2) x S e
      (fun k => k.elim0) (Fin.cons (K 0) J)]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  rw [hLHS, hRHS]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 (s + 2)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (s + 1) x
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 2) x (S.toSection x) := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ 1 (s + 1) x
    ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) e bse hnE hbse horth]
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ 0 (s + 2) x
    (S.toSection x) e bse hnE hbse horth]
  rw [show (∑ K : Fin 1 → Fin n, ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
          ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J) ^ 2) =
      ∑ K : Fin 1 → Fin n, ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J)) ^ 2 from by
    refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
    rw [fiberNormSqComponent_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s x S e K J]]
  rw [show (∑ K : Fin 0 → Fin n, ∑ L : Fin (s + 2) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2) (S.toSection x) n e K L) ^ 2) =
      ∑ L : Fin (s + 2) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) L) ^ 2 from by
    rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
    · intro K' _ hK'
      exact absurd (Subsingleton.elim _ _) hK'
    · intro h0
      exact absurd (Finset.mem_univ _) h0]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
      (fun K : Fin 1 → Fin n => ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J)) ^ 2)
      (fun k0 : Fin n => ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons k0 J)) ^ 2)
      (fun K => rfl)]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 2) => Fin n))
      (fun pr : Fin n × (Fin (s + 1) → Fin n) =>
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons pr.1 pr.2)) ^ 2)
      (fun L : Fin (s + 2) → Fin n =>
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) L) ^ 2)
      (fun pr => by simp only [Fin.consEquiv, Equiv.coe_fn_mk])]
  rw [Fintype.sum_prod_type]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma raisedKoszul_eq_cometricRaiseSlot0Field_koszulCovecCc
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    raisedKoszul (I := I) g₀ g₁ =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 1 (koszulCovecCc (I := I) g₀ T) := by
  apply Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [raisedKoszul_toSection, cometricRaiseSlot0Field_toSection]
  apply tensorRSSpace_ext 1 2 x
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x) om) YZ =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
            (koszulCovecCc (I := I) g₀ T).toSection x)
              (unitTensor (I := I) (M := M) x))) om) YZ
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om with hu
  set Δ : TangentSpace I x := PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1) with hΔ
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (koszulCovecCc (I := I) g₀ T).toSection x) (unitTensor (I := I) (M := M) x) with hDdef
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x) om) YZ =
      g₁.inner x Δ u := by
    rw [raisedKoszulFib_apply, Tensor0SSpace.eval_eq, raisedKoszulPairing_apply]
    set P : TangentSpace I x := raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1) with hP
    have hLom : om (fun _ : Fin 1 => P) = g₀.inner x u P := by
      rw [← cotangentToDual_apply (I := I) (x := x) om P]
      rw [show cotangentToDual (I := I) (x := x) om P =
          cotangentToDualLinear (I := I) (x := x) om P from rfl]
      rw [← inverseMetricSharpFib_inner (I := I) g₀ x om P, hu]
    rw [hLom, g₀.symm x u P]
    have hPval : P = inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x Δ) := by
      rw [hP, raisedKoszulVec_apply, hΔ]
    rw [hPval]
    rw [show g₀.inner x (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x Δ)) u =
        cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x Δ) u from
      inverseMetricSharpFib_inner (I := I) g₀ x (g0FlatCLM (I := I) g₁ x Δ) u]
    rw [show cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x Δ) u =
        cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₁ x Δ) u from rfl]
    rw [cotangentToDual_g0FlatCLM (I := I) g₁ x Δ u]
  have hRHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) := by
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D om]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    rw [interior_product_toModel_eval (I := I) (M := M) (1 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om) D
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k)), ← hu]
  rw [hLHS, hRHS]
  have hum : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x =
      Tensor0SSpace.toModel D := rfl
  have hunitModelEval (W : SmoothCcTensor g₀ 0 3) (a b c : TangentSpace I x) :
      unitModel (I := I) (M := M) g₀ 3 W x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
            tangentSpaceModelContinuousLinearEquiv (I := I) x b,
            tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
        Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3 W x) ![a, b, c] := by
    rw [unitModel, unitEvalSection_apply]
    rw [show unitTensor (I := I) (M := M) x =
      unitZeroSec (I := I) (M := M) x from rfl]
    rw [show ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![a, b, c] i)) from by
      funext i
      fin_cases i <;> rfl]
    rw [Tensor0SSpace.toModel_apply_tangent]
  rw [show Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) =
      unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] from by
    rw [hum]
    congr 1
    funext k
    fin_cases k <;> rfl]
  rw [koszulCovecCc_unitModel (I := I) g₀ T x (YZ 0) (YZ 1) u]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ T htie x (YZ 0) (YZ 1) u]
  rw [ccTensor02SymmCovGrad3]
  rw [hunitModelEval, hunitModelEval, hunitModelEval]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem riemannianFiberNormSq_heq_congr_rk (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) {Y : SmoothCcTensor g₀ r a} {Z : SmoothCcTensor g₀ r b} (hYZ : HEq Y Z) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r a x (Y.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ r b x (Z.toSection x) := by
  subst h; rw [eq_of_heq hYZ]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covGrad_heq_congr_rk (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) {Y : SmoothCcTensor g₀ r a} {Z : SmoothCcTensor g₀ r b} (hYZ : HEq Y Z) :
    HEq (covGrad (I := I) (M := M) g₀ r a Y) (covGrad (I := I) (M := M) g₀ r b Z) := by
  subst h; rw [eq_of_heq hYZ]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem riemannianFiberNormSq_castRankCc_rk (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (Y : SmoothCcTensor g₀ r a) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ r b x ((castRankCc g₀ r h Y).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ r a x (Y.toSection x) := by
  subst h; rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covGrad_castRankCc_eq (g₀ : SmoothRiemannianMetric I M) (r : ℕ) {a b : ℕ}
    (h : a = b) (Y : SmoothCcTensor g₀ r a) :
    covGrad (I := I) (M := M) g₀ r b (castRankCc g₀ r h Y) =
      castRankCc g₀ r (congrArg (· + 1) h) (covGrad (I := I) (M := M) g₀ r a Y) := by
  subst h; rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem domDomCongrSection_refl_rk (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 s) :
    domDomCongrSection (I := I) g₀ (Equiv.refl (Fin s)) S = S := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [domDomCongrSection_unitModel]
  ext m
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem domDomCongrSection_comp_rk (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (σ τ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) :
    domDomCongrSection (I := I) g₀ σ (domDomCongrSection (I := I) g₀ τ S) =
      domDomCongrSection (I := I) g₀ (τ.trans σ) S := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  ext m
  rw [ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covGrad_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) :
    ∃ σ' : Equiv.Perm (Fin (s + 1)),
      covGrad (I := I) (M := M) g₀ 0 s (domDomCongrSection (I := I) g₀ σ S) =
        domDomCongrSection (I := I) g₀ σ' (covGrad (I := I) (M := M) g₀ 0 s S) := by
  obtain ⟨σ', hσ'⟩ :=
    exists_iteratedCovGrad_unitModel_domDomCongrSection (I := I) (M := M) g₀ σ S 1
  refine ⟨σ', ?_⟩
  apply smoothCcTensor_ext_of_unitModel
  intro x
  have h1 := hσ' x
  rw [iteratedCovGrad_succ, iteratedCovGrad_zero, iteratedCovGrad_succ, iteratedCovGrad_zero] at h1
  rw [domDomCongrSection_unitModel]
  exact h1

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem riemannianFiberNormSq_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
        ((domDomCongrSection (I := I) g₀ σ S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (S.toSection x) := by
  have h := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ S 0 x
  simpa using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma iteratedCovGrad_cometricRaise_koszul_heq (g₀ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 3) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((1 + i) + 2)),
      HEq (iteratedCovGrad (I := I) g₀ 1 2 i
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1 W))
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ (1 + i)
          (domDomCongrSection (I := I) g₀ σ
            (castRankCc g₀ 0 (by omega : (3 : ℕ) + i = (1 + i) + 2)
              (iteratedCovGrad (I := I) g₀ 0 3 i W)))) := by
  induction i with
  | zero =>
      refine ⟨Equiv.refl _, ?_⟩
      simp only [iteratedCovGrad_zero]
      rw [domDomCongrSection_refl_rk]
      exact HEq.rfl
  | succ i ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨σ', hσ'⟩ := covGrad_domDomCongrSection_eq (I := I) (M := M) g₀ ((1 + i) + 2) σ
        (castRankCc g₀ 0 (by omega : (3 : ℕ) + i = (1 + i) + 2)
          (iteratedCovGrad (I := I) g₀ 0 3 i W))
      refine ⟨σ'.trans (Equiv.swap (0 : Fin ((1 + i) + 2 + 1)) 1), ?_⟩
      rw [iteratedCovGrad_succ]
      refine HEq.trans (covGrad_heq_congr_rk (I := I) (M := M) g₀ 1
        (by omega : 2 + i = (1 + i) + 1) hσ) ?_
      apply heq_of_eq
      rw [covGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (1 + i)]
      rw [hσ']
      rw [covGrad_castRankCc_eq]
      rw [← iteratedCovGrad_succ]
      rw [domDomCongrSection_comp_rk]
      rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_koszul_eq
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 2 i
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
            (koszulCovecCc (I := I) g₀ T))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x) := by
  obtain ⟨σ, hσ⟩ :=
    iteratedCovGrad_cometricRaise_koszul_heq (I := I) (M := M) g₀ (koszulCovecCc (I := I) g₀ T) i
  rw [riemannianFiberNormSq_heq_congr_rk (I := I) (M := M) g₀ 1 (by omega : 2 + i = (1 + i) + 1) hσ x]
  rw [riemannianFiberNormSq_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (1 + i) x]
  rw [riemannianFiberNormSq_domDomCongrSection_eq]
  rw [riemannianFiberNormSq_castRankCc_rk]

omit [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_sq_iteratedCovGrad_raisedKoszul_le_koszul_riemannianFiberNormSq
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (i : ℕ) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin 1 → Fin n) (J : Fin (2 + i) → Fin n) :
    (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (2 + i)
        ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
        n e K J) ^ 2 ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x) := by
  calc (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (2 + i)
          ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
          n e K J) ^ 2
      ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) :=
        fiberNormSqComponent_sq_le_riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x _ e hn horth K J
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 2 i
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
              (koszulCovecCc (I := I) g₀ T))).toSection x) := by
        rw [raisedKoszul_eq_cometricRaiseSlot0Field_koszulCovecCc (I := I) (M := M) g₀ g₁ T htie]
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
          ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_koszul_eq (I := I) (M := M) g₀
          T i x

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_perComponent_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {R : ℝ} (hR : 0 ≤ R) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2)
    (i : ℕ) (hi : i ≤ a) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin 1 → Fin n) (J : Fin (2 + i) → Fin n) :
    (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (2 + i)
        ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
        n e K J) ^ 2 ≤
      raisedKoszulComponentBound (E := E) R δ i := by
  calc (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (2 + i)
          ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
          n e K J) ^ 2
      ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
          ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x) :=
        fiberNormSqComponent_sq_iteratedCovGrad_raisedKoszul_le_koszul_riemannianFiberNormSq
          (I := I) g₀ g₁ T htie i x e hn horth K J
    _ ≤ 10 * R ^ 2 :=
        riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le (I := I) g₀ a T hTjet i hi x
    _ ≤ raisedKoszulComponentBound (E := E) R δ i :=
        ten_R_sq_le_raisedKoszulComponentBound (E := E) hR hδ0 hδ1 i

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (a : ℕ) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {R : ℝ} (hR : 0 ≤ R) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hTjet : ∀ j : ℕ, j ≤ a + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection y) ≤ R ^ 2) :
    ∀ i : ℕ, i ≤ a → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 2 i
            (raisedKoszul (I := I) g₀ g₁)).toSection x) ≤
        raisedKoszulJetBound (E := E) R δ i := by
  intro i hi x
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ 1 (2 + i) x
    ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
    e bse hnE hbse horth]
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin (2 + i) → Fin n,
          (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (2 + i)
            ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
            n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin (2 + i) → Fin n,
          raisedKoszulComponentBound (E := E) R δ i :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ =>
          riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_perComponent_le (I := I) g₀ g₁ a T htie
            hR hδ0 hδ1
            hTjet i hi x e hnE horth K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin (2 + i) → Fin n) : ℝ) *
          raisedKoszulComponentBound (E := E) R δ i := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = raisedKoszulJetBound (E := E) R δ i := by
        rw [raisedKoszulJetBound]
        have hcard : (Fintype.card (Fin 1 → Fin n) : ℝ) *
              (Fintype.card (Fin (2 + i) → Fin n) : ℝ)
            = (Module.finrank ℝ E : ℝ) ^ (3 + i) := by
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [← hnE]
          push_cast
          rw [← pow_add, show 1 + (2 + i) = 3 + i from by omega]
        rw [hcard]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/RaisedKoszul/JetTower.lean ======
