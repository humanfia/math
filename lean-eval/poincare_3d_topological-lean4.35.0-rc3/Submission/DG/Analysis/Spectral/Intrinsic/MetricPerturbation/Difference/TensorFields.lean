-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Differentiability.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Tensoriality.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/CovariantDerivative.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Calculus.lean, DifferentialGeometry/Analysis/Spectral/Tensor/PointwiseBundleInstances.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/Jets.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/CovariantSmoothness.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/TensorFields.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Submission.DG.Bundle.Equiv
import Submission.DG.Bundle.Frame
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Tensor
import Submission.DG.Tensor.Multilinear.Curry.FiniteNorm
import Submission.DG.Geometry.Coordinates.Frame.Chart
import Submission.DG.Tensor.Mixed.Field

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Differentiability.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

noncomputable local instance modelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance modelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance modelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance modelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance modelTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance modelTrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tangentDualNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tangentDualNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance tangentDualSMulCommClass (x : M) :
    SMulCommClass ℝ ℝ (TangentSpace I x →L[ℝ] ℝ) where
  smul_comm a b f := by
    ext v
    change a * (b * f v) = b * (a * f v)
    ring

noncomputable local instance tangentBilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tangentBilinearNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] ℝ) _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _
      (tangentDualNormedSpace (I := I) x) (tangentDualSMulCommClass (I := I) x)

local instance tangentBilinearSMulCommClass (x : M) :
    SMulCommClass ℝ ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) where
  smul_comm a b f := by
    ext v w
    change a * (b * f v w) = b * (a * f v w)
    ring

noncomputable local instance tangentTrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      _ (tangentBilinearNormedAddCommGroup (I := I) x) _ _ _
        (tangentBilinearNormedSpace (I := I) x) (RingHom.id ℝ) _

noncomputable local instance tangentTrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      _ (tangentBilinearNormedAddCommGroup (I := I) x).toSeminormedAddCommGroup
        _ _ _ (tangentBilinearNormedSpace (I := I) x) (RingHom.id ℝ) _ ℝ _
          (tangentBilinearNormedSpace (I := I) x)
            (tangentBilinearSMulCommClass (I := I) x)

section mkHom₃

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
variable {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle 1 F₁ V₁ I]
variable {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle 1 F₂ V₂ I]
variable {V₃ : M → Type*} [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [TopologicalSpace (TotalSpace F₃ V₃)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle 1 F₃ V₃ I]

private noncomputable def mkHom₃FirstSlot
    (Φ : (Π x : M, V₁ x) → (Π x : M, V₂ x) → (Π x : M, V₃ x) → ℝ) (x : M)
    (hΦ₁ : ∀ σ₂ σ₃, MDiffAt (T% σ₂) x → MDiffAt (T% σ₃) x →
      TensorialAt I F₁ (Φ · σ₂ σ₃) x)
    (hΦ₂ : ∀ σ₁ σ₃, MDiffAt (T% σ₁) x → MDiffAt (T% σ₃) x →
      TensorialAt I F₂ (Φ σ₁ · σ₃) x)
    (hΦ₃ : ∀ σ₁ σ₂, MDiffAt (T% σ₁) x → MDiffAt (T% σ₂) x →
      TensorialAt I F₃ (Φ σ₁ σ₂) x) :
    V₁ x →ₗ[ℝ] (V₂ x →L[ℝ] V₃ x →L[ℝ] ℝ) where
  toFun v :=
    TensorialAt.mkHom₂ (Φ (FiberBundle.extend F₁ v)) x
      (fun σ₃ hσ₃ => hΦ₂ (FiberBundle.extend F₁ v) σ₃ (mdifferentiableAt_extend ..) hσ₃)
      (fun σ₂ hσ₂ => hΦ₃ (FiberBundle.extend F₁ v) σ₂ (mdifferentiableAt_extend ..) hσ₂)
  map_add' v v' := by
    classical
    ext y z
    set σ₂ : Π x : M, V₂ x := FiberBundle.extend F₂ y
    set σ₃ : Π x : M, V₃ x := FiberBundle.extend F₃ z
    have hσ₂ : MDiffAt (T% σ₂) x := mdifferentiableAt_extend ..
    have hσ₃ : MDiffAt (T% σ₃) x := mdifferentiableAt_extend ..
    have hσ₂x : σ₂ x = y := FiberBundle.extend_apply_self F₂ y
    have hσ₃x : σ₃ x = z := FiberBundle.extend_apply_self F₃ z
    rw [show y = σ₂ x from hσ₂x.symm, show z = σ₃ x from hσ₃x.symm]
    rw [add_apply, add_apply]
    simp only [TensorialAt.mkHom₂_apply _ _ hσ₂ hσ₃]
    have h1 : (FiberBundle.extend F₁ (v + v') : Π x : M, V₁ x) x = v + v' :=
      FiberBundle.extend_apply_self F₁ (v + v')
    have h2 : (FiberBundle.extend F₁ v : Π x : M, V₁ x) x = v :=
      FiberBundle.extend_apply_self F₁ v
    have h3 : (FiberBundle.extend F₁ v' : Π x : M, V₁ x) x = v' :=
      FiberBundle.extend_apply_self F₁ v'
    set τ : Π x : M, V₁ x :=
      (FiberBundle.extend F₁ v : Π x : M, V₁ x) + FiberBundle.extend F₁ v' with hτ_def
    have hτ : MDiffAt (T% τ) x :=
      mdifferentiableAt_add_section (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)
    have hτx : τ x = v + v' := by
      change (FiberBundle.extend F₁ v : Π x : M, V₁ x) x
        + (FiberBundle.extend F₁ v' : Π x : M, V₁ x) x = v + v'
      rw [h2, h3]
    have hpt := (hΦ₁ σ₂ σ₃ hσ₂ hσ₃).pointwise
      (mdifferentiableAt_extend ..) hτ (by rw [h1, hτx])
    rw [hpt]
    rw [hτ_def, (hΦ₁ σ₂ σ₃ hσ₂ hσ₃).add (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)]
  map_smul' c v := by
    classical
    ext y z
    set σ₂ : Π x : M, V₂ x := FiberBundle.extend F₂ y
    set σ₃ : Π x : M, V₃ x := FiberBundle.extend F₃ z
    have hσ₂ : MDiffAt (T% σ₂) x := mdifferentiableAt_extend ..
    have hσ₃ : MDiffAt (T% σ₃) x := mdifferentiableAt_extend ..
    have hσ₂x : σ₂ x = y := FiberBundle.extend_apply_self F₂ y
    have hσ₃x : σ₃ x = z := FiberBundle.extend_apply_self F₃ z
    rw [show y = σ₂ x from hσ₂x.symm, show z = σ₃ x from hσ₃x.symm]
    rw [RingHom.id_apply, smul_apply, smul_apply]
    simp only [TensorialAt.mkHom₂_apply _ _ hσ₂ hσ₃]
    have h1 : (FiberBundle.extend F₁ (c • v) : Π x : M, V₁ x) x = c • v :=
      FiberBundle.extend_apply_self F₁ (c • v)
    have h2 : (FiberBundle.extend F₁ v : Π x : M, V₁ x) x = v :=
      FiberBundle.extend_apply_self F₁ v
    set τ : Π x : M, V₁ x := (fun _ : M => c) • (FiberBundle.extend F₁ v : Π x : M, V₁ x)
      with hτ_def
    have hτ : MDiffAt (T% τ) x :=
      (mdifferentiableAt_const (c := c)).smul_section (mdifferentiableAt_extend ..)
    have hτx : τ x = c • v := by
      change c • (FiberBundle.extend F₁ v : Π x : M, V₁ x) x = c • v
      rw [h2]
    have hpt := (hΦ₁ σ₂ σ₃ hσ₂ hσ₃).pointwise
      (mdifferentiableAt_extend ..) hτ (by rw [h1, hτx])
    rw [hpt]
    rw [hτ_def, (hΦ₁ σ₂ σ₃ hσ₂ hσ₃).smul (f := fun _ => c) (mdifferentiable_const ..)
        (mdifferentiableAt_extend ..)]

noncomputable def mkHom₃
    (Φ : (Π x : M, V₁ x) → (Π x : M, V₂ x) → (Π x : M, V₃ x) → ℝ) (x : M)
    (hΦ₁ : ∀ σ₂ σ₃, MDiffAt (T% σ₂) x → MDiffAt (T% σ₃) x →
      TensorialAt I F₁ (Φ · σ₂ σ₃) x)
    (hΦ₂ : ∀ σ₁ σ₃, MDiffAt (T% σ₁) x → MDiffAt (T% σ₃) x →
      TensorialAt I F₂ (Φ σ₁ · σ₃) x)
    (hΦ₃ : ∀ σ₁ σ₂, MDiffAt (T% σ₁) x → MDiffAt (T% σ₂) x →
      TensorialAt I F₃ (Φ σ₁ σ₂) x) :
    V₁ x →L[ℝ] V₂ x →L[ℝ] V₃ x →L[ℝ] ℝ :=
  have : T2Space (V₁ x) := FiberBundle.t2Space F₁ V₁ x
  have : FiniteDimensional ℝ (V₁ x) := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  have : IsTopologicalAddGroup (V₁ x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₁ V₁ x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul ℝ (V₁ x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₁ V₁ x).continuousSMul
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V₁ x)
    (F' := V₂ x →L[ℝ] V₃ x →L[ℝ] ℝ))
      (mkHom₃FirstSlot Φ x hΦ₁ hΦ₂ hΦ₃)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mkHom₃_apply
    {Φ : (Π x : M, V₁ x) → (Π x : M, V₂ x) → (Π x : M, V₃ x) → ℝ} {x : M}
    (hΦ₁ : ∀ σ₂ σ₃, MDiffAt (T% σ₂) x → MDiffAt (T% σ₃) x →
      TensorialAt I F₁ (Φ · σ₂ σ₃) x)
    (hΦ₂ : ∀ σ₁ σ₃, MDiffAt (T% σ₁) x → MDiffAt (T% σ₃) x →
      TensorialAt I F₂ (Φ σ₁ · σ₃) x)
    (hΦ₃ : ∀ σ₁ σ₂, MDiffAt (T% σ₁) x → MDiffAt (T% σ₂) x →
      TensorialAt I F₃ (Φ σ₁ σ₂) x)
    {σ₁ : Π x : M, V₁ x} {σ₂ : Π x : M, V₂ x} {σ₃ : Π x : M, V₃ x}
    (hσ₁ : MDiffAt (T% σ₁) x) (hσ₂ : MDiffAt (T% σ₂) x) (hσ₃ : MDiffAt (T% σ₃) x) :
    mkHom₃ Φ x hΦ₁ hΦ₂ hΦ₃ (σ₁ x) (σ₂ x) (σ₃ x) = Φ σ₁ σ₂ σ₃ := by
  classical
  have hcoe : (mkHom₃ Φ x hΦ₁ hΦ₂ hΦ₃) (σ₁ x) =
      mkHom₃FirstSlot Φ x hΦ₁ hΦ₂ hΦ₃ (σ₁ x) := rfl
  rw [hcoe]
  have hstep : (mkHom₃FirstSlot Φ x hΦ₁ hΦ₂ hΦ₃ (σ₁ x)) (σ₂ x) (σ₃ x) =
      Φ (FiberBundle.extend F₁ (σ₁ x)) σ₂ σ₃ := by
    change (TensorialAt.mkHom₂ (Φ (FiberBundle.extend F₁ (σ₁ x))) x
      (fun σ₃ hσ₃ => hΦ₂ (FiberBundle.extend F₁ (σ₁ x)) σ₃ (mdifferentiableAt_extend ..) hσ₃)
      (fun σ₂ hσ₂ => hΦ₃ (FiberBundle.extend F₁ (σ₁ x)) σ₂ (mdifferentiableAt_extend ..) hσ₂))
      (σ₂ x) (σ₃ x) = _
    exact TensorialAt.mkHom₂_apply _ _ hσ₂ hσ₃
  rw [hstep]
  exact (hΦ₁ σ₂ σ₃ hσ₂ hσ₃).pointwise (mdifferentiableAt_extend ..) hσ₁ (by simp)

end mkHom₃

local instance tensor01TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance tensor01FiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance tensor01VectorBundle :
    VectorBundle ℝ (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance tensor01ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance tensor02TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance iteratedTensor02FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance iteratedTensor02VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance iteratedTensor02ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance tensor03TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance tensor03FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance tensor03VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance tensor03ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

def MDiffAtTensor03
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) : Prop :=
  MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ))
    (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (T b)) x

def tensor03Scalar
    (cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (X Y Z W : Π x : M, TangentSpace I x) : ℝ :=
  mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x (X x)
    - T x (cov Y x (X x)) (Z x) (W x)
    - T x (Y x) (cov Z x (X x)) (W x)
    - T x (Y x) (Z x) (cov W x (X x))

omit [FiniteDimensional ℝ E] in
lemma mdifferentiableAt_tensor03_apply_one
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hT : MDiffAtTensor03 T x) (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (T b (Y b))) x :=
  MDifferentiableAt.clm_bundle_apply
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (b := fun b : M => b)
    (ϕ := fun b => T b) (v := fun b => Y b) hT hY

omit [FiniteDimensional ℝ E] in
lemma mdifferentiableAt_tensor03_apply_two
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hT : MDiffAtTensor03 T x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (T b (Y b) (Z b))) x :=
  MDifferentiableAt.clm_bundle_apply
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (b := fun b : M => b)
    (ϕ := fun b => T b (Y b)) (v := fun b => Z b)
    (mdifferentiableAt_tensor03_apply_one hT hY) hZ

omit [FiniteDimensional ℝ E] in
lemma mdifferentiableAt_tensor03_pairing
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {Y Z W : Π x : M, TangentSpace I x} {x : M}
    (hT : MDiffAtTensor03 T x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hW : MDiffAt (T% W) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z b) (W b)) x := by
  have h2 : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
      (fun m => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) m (T m (Y m) (Z m) (W m))) x :=
    MDifferentiableAt.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun _ : M => ℝ)
      (b := fun b : M => b)
      (ϕ := fun b => T b (Y b) (Z b)) (v := fun b => W b)
      (mdifferentiableAt_tensor03_apply_two hT hY hZ) hW
  rw [mdifferentiableAt_totalSpace] at h2
  exact h2.2

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Differentiability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Tensoriality.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

noncomputable local instance tensorialityModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensorialityModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensorialityModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensorialityModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensorialityModelTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensorialityModelTrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensorialityTangentDualNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensorialityTangentDualNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance tensorialityTangentDualSMulCommClass (x : M) :
    SMulCommClass ℝ ℝ (TangentSpace I x →L[ℝ] ℝ) where
  smul_comm a b f := by
    ext v
    change a * (b * f v) = b * (a * f v)
    ring

noncomputable local instance tensorialityTangentBilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensorialityTangentBilinearNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] ℝ) _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _
      (tensorialityTangentDualNormedSpace (I := I) x)
        (tensorialityTangentDualSMulCommClass (I := I) x)

local instance tensorialityTangentBilinearSMulCommClass (x : M) :
    SMulCommClass ℝ ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) where
  smul_comm a b f := by
    ext v w
    change a * (b * f v w) = b * (a * f v w)
    ring

noncomputable local instance tensorialityTangentTrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      _ (tensorialityTangentBilinearNormedAddCommGroup (I := I) x) _ _ _
        (tensorialityTangentBilinearNormedSpace (I := I) x) (RingHom.id ℝ) _

noncomputable local instance tensorialityTangentTrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (TangentSpace I x)
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      _ (tensorialityTangentBilinearNormedAddCommGroup (I := I) x).toSeminormedAddCommGroup
        _ _ _ (tensorialityTangentBilinearNormedSpace (I := I) x) (RingHom.id ℝ) _ ℝ _
          (tensorialityTangentBilinearNormedSpace (I := I) x)
            (tensorialityTangentBilinearSMulCommClass (I := I) x)

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [FiniteDimensional ℝ E] in
lemma tensor03Scalar_tensorialAt_X
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (Y Z W : Π x : M, TangentSpace I x)
    :
    TensorialAt I E (tensor03Scalar cov T x · Y Z W) x where
  smul {f X} _hf _hX := by
    classical
    unfold tensor03Scalar
    have hfX : (f • X) x = f x • X x := rfl
    rw [hfX]
    rw [(mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x).map_smul]
    rw [(cov.toFun Y x).map_smul, (cov.toFun Z x).map_smul, (cov.toFun W x).map_smul]
    rw [(T x).map_smul, smul_apply, smul_apply,
        ContinuousLinearMap.map_smul, smul_apply,
        ContinuousLinearMap.map_smul]
    rw [smul_sub, smul_sub, smul_sub]
  add {X X'} _hX _hX' := by
    classical
    unfold tensor03Scalar
    have hXX' : (X + X') x = X x + X' x := rfl
    rw [hXX']
    rw [map_add, (cov.toFun Y x).map_add, (cov.toFun Z x).map_add, (cov.toFun W x).map_add]
    rw [(T x).map_add, add_apply, add_apply,
        ContinuousLinearMap.map_add, add_apply,
        ContinuousLinearMap.map_add]
    abel

omit [FiniteDimensional ℝ E] in
lemma tensor03Scalar_tensorialAt_Y
    (covOn : IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (cov : (Π x : M, TangentSpace I x) →
        (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)) Set.univ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hT : MDiffAtTensor03 T x)
    (X : Π x : M, TangentSpace I x)
    (Z W : Π x : M, TangentSpace I x) (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x) :
    TensorialAt I E (tensor03Scalar cov T x X · Z W) x where
  smul {g Y} hg hY := by
    classical
    set h : M → ℝ := fun b => T b (Y b) (Z b) (W b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hfun : (fun b : M => T b ((g • Y) b) (Z b) (W b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • Y) b = g b • Y b := rfl
      rw [this, ContinuousLinearMap.map_smul, smul_apply,
        smul_apply, smul_eq_mul]
    change mvfderiv (I := I) (fun b => T b ((g • Y) b) (Z b) (W b)) x (X x)
        - T x (cov.toFun (g • Y) x (X x)) (Z x) (W x)
        - T x ((g • Y) x) (cov.toFun Z x (X x)) (W x)
        - T x ((g • Y) x) (Z x) (cov.toFun W x (X x)) =
      g x • (mvfderiv (I := I) h x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x)))
    rw [hfun, mvfderiv_mul_apply hg' hh, covOn.leibniz hY hg (Set.mem_univ x)]
    have h_gY_x : (g • Y) x = g x • Y x := rfl
    rw [h_gY_x]
    have hhx : h x = T x (Y x) (Z x) (W x) := rfl
    rw [hhx]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  add {Y Y'} hY hY' := by
    classical
    change mvfderiv (I := I) (fun b => T b ((Y + Y') b) (Z b) (W b)) x (X x)
        - T x (cov.toFun (Y + Y') x (X x)) (Z x) (W x)
        - T x ((Y + Y') x) (cov.toFun Z x (X x)) (W x)
        - T x ((Y + Y') x) (Z x) (cov.toFun W x (X x)) =
      (mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x))) +
      (mvfderiv (I := I) (fun b => T b (Y' b) (Z b) (W b)) x (X x)
        - T x (cov.toFun Y' x (X x)) (Z x) (W x)
        - T x (Y' x) (cov.toFun Z x (X x)) (W x)
        - T x (Y' x) (Z x) (cov.toFun W x (X x)))
    have hadd_fun : (fun b : M => T b ((Y + Y') b) (Z b) (W b)) =
        (fun b : M => T b (Y b) (Z b) (W b)) + (fun b : M => T b (Y' b) (Z b) (W b)) := by
      funext b
      change T b ((Y + Y') b) (Z b) (W b) = T b (Y b) (Z b) (W b) + T b (Y' b) (Z b) (W b)
      have : (Y + Y') b = Y b + Y' b := rfl
      rw [this, ContinuousLinearMap.map_add, add_apply,
        add_apply]
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y' b) (Z b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT hY' hZ hW
    have hext_add : mvfderiv (I := I) (fun b => T b ((Y + Y') b) (Z b) (W b)) x =
        mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x +
        mvfderiv (I := I) (fun b => T b (Y' b) (Z b) (W b)) x := by
      rw [hadd_fun, mvfderiv_add h1 h2]
    rw [hext_add]
    rw [covOn.add hY hY' (Set.mem_univ x)]
    have h_YY' : (Y + Y') x = Y x + Y' x := rfl
    rw [h_YY']
    simp only [add_apply, ContinuousLinearMap.map_add]
    abel

omit [FiniteDimensional ℝ E] in
lemma tensor03Scalar_tensorialAt_Z
    (covOn : IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (cov : (Π x : M, TangentSpace I x) →
        (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)) Set.univ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hT : MDiffAtTensor03 T x)
    (X : Π x : M, TangentSpace I x)
    (Y W : Π x : M, TangentSpace I x) (hY : MDiffAt (T% Y) x) (hW : MDiffAt (T% W) x) :
    TensorialAt I E (tensor03Scalar cov T x X Y · W) x where
  smul {g Z} hg hZ := by
    classical
    set h : M → ℝ := fun b => T b (Y b) (Z b) (W b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hfun : (fun b : M => T b (Y b) ((g • Z) b) (W b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • Z) b = g b • Z b := rfl
      rw [this, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
    change mvfderiv (I := I) (fun b => T b (Y b) ((g • Z) b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) ((g • Z) x) (W x)
        - T x (Y x) (cov.toFun (g • Z) x (X x)) (W x)
        - T x (Y x) ((g • Z) x) (cov.toFun W x (X x)) =
      g x • (mvfderiv (I := I) h x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x)))
    rw [hfun, mvfderiv_mul_apply hg' hh, covOn.leibniz hZ hg (Set.mem_univ x)]
    have h_gZ_x : (g • Z) x = g x • Z x := rfl
    rw [h_gZ_x]
    have hhx : h x = T x (Y x) (Z x) (W x) := rfl
    rw [hhx]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  add {Z Z'} hZ hZ' := by
    classical
    change mvfderiv (I := I) (fun b => T b (Y b) ((Z + Z') b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) ((Z + Z') x) (W x)
        - T x (Y x) (cov.toFun (Z + Z') x (X x)) (W x)
        - T x (Y x) ((Z + Z') x) (cov.toFun W x (X x)) =
      (mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x))) +
      (mvfderiv (I := I) (fun b => T b (Y b) (Z' b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z' x) (W x)
        - T x (Y x) (cov.toFun Z' x (X x)) (W x)
        - T x (Y x) (Z' x) (cov.toFun W x (X x)))
    have hadd_fun : (fun b : M => T b (Y b) ((Z + Z') b) (W b)) =
        (fun b : M => T b (Y b) (Z b) (W b)) + (fun b : M => T b (Y b) (Z' b) (W b)) := by
      funext b
      change T b (Y b) ((Z + Z') b) (W b) = T b (Y b) (Z b) (W b) + T b (Y b) (Z' b) (W b)
      have : (Z + Z') b = Z b + Z' b := rfl
      rw [this, ContinuousLinearMap.map_add, add_apply]
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z' b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ' hW
    have hext_add : mvfderiv (I := I) (fun b => T b (Y b) ((Z + Z') b) (W b)) x =
        mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x +
        mvfderiv (I := I) (fun b => T b (Y b) (Z' b) (W b)) x := by
      rw [hadd_fun, mvfderiv_add h1 h2]
    rw [hext_add]
    rw [covOn.add hZ hZ' (Set.mem_univ x)]
    have h_ZZ' : (Z + Z') x = Z x + Z' x := rfl
    rw [h_ZZ']
    simp only [add_apply, ContinuousLinearMap.map_add]
    abel

omit [FiniteDimensional ℝ E] in
lemma tensor03Scalar_tensorialAt_W
    (covOn : IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (cov : (Π x : M, TangentSpace I x) →
        (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)) Set.univ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hT : MDiffAtTensor03 T x)
    (X : Π x : M, TangentSpace I x)
    (Y Z : Π x : M, TangentSpace I x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E (tensor03Scalar cov T x X Y Z) x where
  smul {g W} hg hW := by
    classical
    set h : M → ℝ := fun b => T b (Y b) (Z b) (W b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hfun : (fun b : M => T b (Y b) (Z b) ((g • W) b)) = (fun b : M => g b * h b) := by
      funext b
      have : (g • W) b = g b • W b := rfl
      rw [this, ContinuousLinearMap.map_smul, smul_eq_mul]
    change mvfderiv (I := I) (fun b => T b (Y b) (Z b) ((g • W) b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) ((g • W) x)
        - T x (Y x) (cov.toFun Z x (X x)) ((g • W) x)
        - T x (Y x) (Z x) (cov.toFun (g • W) x (X x)) =
      g x • (mvfderiv (I := I) h x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x)))
    rw [hfun, mvfderiv_mul_apply hg' hh, covOn.leibniz hW hg (Set.mem_univ x)]
    have h_gW_x : (g • W) x = g x • W x := rfl
    rw [h_gW_x]
    have hhx : h x = T x (Y x) (Z x) (W x) := rfl
    rw [hhx]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  add {W W'} hW hW' := by
    classical
    change mvfderiv (I := I) (fun b => T b (Y b) (Z b) ((W + W') b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) ((W + W') x)
        - T x (Y x) (cov.toFun Z x (X x)) ((W + W') x)
        - T x (Y x) (Z x) (cov.toFun (W + W') x (X x)) =
      (mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x))) +
      (mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W' b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W' x)
        - T x (Y x) (cov.toFun Z x (X x)) (W' x)
        - T x (Y x) (Z x) (cov.toFun W' x (X x)))
    have hadd_fun : (fun b : M => T b (Y b) (Z b) ((W + W') b)) =
        (fun b : M => T b (Y b) (Z b) (W b)) + (fun b : M => T b (Y b) (Z b) (W' b)) := by
      funext b
      change T b (Y b) (Z b) ((W + W') b) = T b (Y b) (Z b) (W b) + T b (Y b) (Z b) (W' b)
      have : (W + W') b = W b + W' b := rfl
      rw [this, ContinuousLinearMap.map_add]
    have h1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z b) (W' b)) x :=
      mdifferentiableAt_tensor03_pairing hT hY hZ hW'
    have hext_add : mvfderiv (I := I) (fun b => T b (Y b) (Z b) ((W + W') b)) x =
        mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x +
        mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W' b)) x := by
      rw [hadd_fun, mvfderiv_add h1 h2]
    rw [hext_add]
    rw [covOn.add hW hW' (Set.mem_univ x)]
    have h_WW' : (W + W') x = W x + W' x := rfl
    rw [h_WW']
    simp only [add_apply, ContinuousLinearMap.map_add]
    abel

private noncomputable def tensor03TrilinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (v : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  mkHom₃ (fun Y Z W => tensor03Scalar (cov.toFun) T x (FiberBundle.extend E v) Y Z W) x
    (fun Z W hZ hW =>
      tensor03Scalar_tensorialAt_Y cov.isCovariantDerivativeOnUniv hT
        (FiberBundle.extend E v) Z W hZ hW)
    (fun Y W hY hW =>
      tensor03Scalar_tensorialAt_Z cov.isCovariantDerivativeOnUniv hT
        (FiberBundle.extend E v) Y W hY hW)
    (fun Y Z hY hZ =>
      tensor03Scalar_tensorialAt_W cov.isCovariantDerivativeOnUniv hT
        (FiberBundle.extend E v) Y Z hY hZ)

private lemma tensor03TrilinAt_apply_extend
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (v : TangentSpace I x)
    {Y Z W : Π x : M, TangentSpace I x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x) :
    tensor03TrilinAt cov hT v (Y x) (Z x) (W x) =
      tensor03Scalar (cov.toFun) T x (FiberBundle.extend E v) Y Z W := by
  classical
  unfold tensor03TrilinAt
  exact mkHom₃_apply _ _ _ hY hZ hW

private noncomputable def tensor03XSlot
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) :
    TangentSpace I x →ₗ[ℝ]
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) where
  toFun v := tensor03TrilinAt cov hT v
  map_add' v v' := by
    classical
    ext y z w
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    set Z : Π x : M, TangentSpace I x := FiberBundle.extend E z
    set W : Π x : M, TangentSpace I x := FiberBundle.extend E w
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend ..
    have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
    have hYx : Y x = y := FiberBundle.extend_apply_self E y
    have hZx : Z x = z := FiberBundle.extend_apply_self E z
    have hWx : W x = w := FiberBundle.extend_apply_self E w
    rw [show y = Y x from hYx.symm, show z = Z x from hZx.symm, show w = W x from hWx.symm]
    rw [add_apply, add_apply,
        add_apply]
    rw [tensor03TrilinAt_apply_extend cov hT (v + v') hY hZ hW,
        tensor03TrilinAt_apply_extend cov hT v hY hZ hW,
        tensor03TrilinAt_apply_extend cov hT v' hY hZ hW]
    have h1 : (FiberBundle.extend E (v + v') : Π x : M, TangentSpace I x) x = v + v' :=
      FiberBundle.extend_apply_self E (v + v')
    have h2 : (FiberBundle.extend E v : Π x : M, TangentSpace I x) x = v :=
      FiberBundle.extend_apply_self E v
    have h3 : (FiberBundle.extend E v' : Π x : M, TangentSpace I x) x = v' :=
      FiberBundle.extend_apply_self E v'
    unfold tensor03Scalar
    rw [h1, h2, h3]
    rw [(mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x).map_add]
    rw [(cov.toFun Y x).map_add, (cov.toFun Z x).map_add, (cov.toFun W x).map_add]
    rw [(T x).map_add, add_apply, add_apply,
        ContinuousLinearMap.map_add, add_apply,
        ContinuousLinearMap.map_add]
    abel
  map_smul' c v := by
    classical
    ext y z w
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    set Z : Π x : M, TangentSpace I x := FiberBundle.extend E z
    set W : Π x : M, TangentSpace I x := FiberBundle.extend E w
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend ..
    have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
    have hYx : Y x = y := FiberBundle.extend_apply_self E y
    have hZx : Z x = z := FiberBundle.extend_apply_self E z
    have hWx : W x = w := FiberBundle.extend_apply_self E w
    rw [show y = Y x from hYx.symm, show z = Z x from hZx.symm, show w = W x from hWx.symm]
    rw [RingHom.id_apply, smul_apply, smul_apply,
        smul_apply]
    rw [tensor03TrilinAt_apply_extend cov hT (c • v) hY hZ hW,
        tensor03TrilinAt_apply_extend cov hT v hY hZ hW]
    have h1 : (FiberBundle.extend E (c • v) : Π x : M, TangentSpace I x) x = c • v :=
      FiberBundle.extend_apply_self E (c • v)
    have h2 : (FiberBundle.extend E v : Π x : M, TangentSpace I x) x = v :=
      FiberBundle.extend_apply_self E v
    unfold tensor03Scalar
    rw [h1, h2]
    rw [(mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x).map_smul]
    rw [(cov.toFun Y x).map_smul, (cov.toFun Z x).map_smul, (cov.toFun W x).map_smul]
    rw [(T x).map_smul, smul_apply, smul_apply,
        ContinuousLinearMap.map_smul, smul_apply,
        ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul]
    ring

def tensor03CovAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    TangentSpace I x →L[ℝ]
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  classical
  by_cases hT : MDiffAtTensor03 T x
  · exact LinearMap.toContinuousLinearMap (tensor03XSlot cov hT)
  · exact 0

lemma tensor03CovAt_apply_of_diff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (v : TangentSpace I x) :
    tensor03CovAt cov T x v = tensor03TrilinAt cov hT v := by
  classical
  unfold tensor03CovAt
  rw [dite_eq_left hT]
  rfl

lemma tensor03CovAt_apply_of_diff_extend
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) {X Y Z W : Π x : M, TangentSpace I x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hW : MDiffAt (T% W) x) :
    tensor03CovAt cov T x (X x) (Y x) (Z x) (W x) =
      tensor03Scalar (cov.toFun) T x X Y Z W := by
  classical
  rw [tensor03CovAt_apply_of_diff cov hT (X x)]
  rw [tensor03TrilinAt_apply_extend cov hT (X x) hY hZ hW]
  unfold tensor03Scalar
  have hext : (FiberBundle.extend E (X x) : Π x : M, TangentSpace I x) x = X x :=
    FiberBundle.extend_apply_self E (X x)
  rw [hext]

@[simp] lemma tensor03CovAt_of_not_diff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : ¬ MDiffAtTensor03 T x) :
    tensor03CovAt cov T x = 0 := by
  classical
  unfold tensor03CovAt
  rw [dite_eq_right hT]

def tensor03CovFun
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →
      (Π x : M, TangentSpace I x →L[ℝ]
        (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  fun T x => tensor03CovAt cov T x

@[simp] lemma tensor03CovFun_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    tensor03CovFun cov T x = tensor03CovAt cov T x := rfl

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Tensoriality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/CovariantDerivative.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

noncomputable local instance covariantDerivativeModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance covariantDerivativeModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance covariantDerivativeModelTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeModelTrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance covariantDerivativeModelQuadrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeModelQuadrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance covariantDerivativeTangentDualNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeTangentDualNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance covariantDerivativeTangentBilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeTangentBilinearNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance covariantDerivativeTangentTrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeTangentTrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance covariantDerivativeTangentTrilinearAddCommGroup (x : M) :
    AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (covariantDerivativeTangentTrilinearNormedAddCommGroup x).toAddCommGroup

local instance covariantDerivativeTangentTrilinearModule (x : M) :
    Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    covariantDerivativeTangentTrilinearNormedAddCommGroup x
  letI : NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    covariantDerivativeTangentTrilinearNormedSpace x
  exact NormedSpace.toModule

local instance covariantDerivativeTangentTrilinearSMul (x : M) :
    SMul ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (covariantDerivativeTangentTrilinearModule
    x).toDistribMulAction.toMulAction.toSemigroupAction.toSMul

local instance covariantDerivativeTangentTrilinearTopology (x : M) :
    TopologicalSpace
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    covariantDerivativeTangentTrilinearNormedAddCommGroup x
  infer_instance

noncomputable local instance covariantDerivativeTangentQuadrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance covariantDerivativeTangentQuadrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance covariantDerivativeTensor01TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance covariantDerivativeTensor01FiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance covariantDerivativeTensor01VectorBundle :
    VectorBundle ℝ (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance covariantDerivativeTensor01ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance covariantDerivativeTensor02TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance covariantDerivativeIteratedTensor02FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance covariantDerivativeIteratedTensor02VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance covariantDerivativeIteratedTensor02ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance covariantDerivativeTensor03TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance covariantDerivativeTensor03FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance covariantDerivativeTensor03VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance covariantDerivativeTensor03ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

private lemma tensor03CovFun_add_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T T' : Π x : M,
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (hT' : MDiffAtTensor03 T' x)
    (v y z w : TangentSpace I x) :
    tensor03CovFun cov (T + T') x v y z w =
      tensor03CovFun cov T x v y z w + tensor03CovFun cov T' x v y z w := by
    classical
    have hT_t : MDiffAtTensor03 T x := hT
    have hT'_t : MDiffAtTensor03 T' x := hT'
    have hsum_T : MDiffAtTensor03 (T + T') x := mdifferentiableAt_add_section hT hT'
    set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    set Z : Π x : M, TangentSpace I x := FiberBundle.extend E z
    set W : Π x : M, TangentSpace I x := FiberBundle.extend E w
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend ..
    have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
    have hXx : X x = v := by simp [X]
    have hYx : Y x = y := by simp [Y]
    have hZx : Z x = z := by simp [Z]
    have hWx : W x = w := by simp [W]
    rw [show v = X x from hXx.symm, show y = Y x from hYx.symm,
        show z = Z x from hZx.symm, show w = W x from hWx.symm]
    rw [tensor03CovFun_apply, tensor03CovFun_apply, tensor03CovFun_apply]
    rw [tensor03CovAt_apply_of_diff_extend cov hsum_T hY hZ hW,
        tensor03CovAt_apply_of_diff_extend cov hT_t hY hZ hW,
        tensor03CovAt_apply_of_diff_extend cov hT'_t hY hZ hW]
    change mvfderiv (I := I) (fun b => (T + T') b (Y b) (Z b) (W b)) x (X x)
        - (T + T') x (cov.toFun Y x (X x)) (Z x) (W x)
        - (T + T') x (Y x) (cov.toFun Z x (X x)) (W x)
        - (T + T') x (Y x) (Z x) (cov.toFun W x (X x)) =
      (mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x))) +
      (mvfderiv (I := I) (fun b => T' b (Y b) (Z b) (W b)) x (X x)
        - T' x (cov.toFun Y x (X x)) (Z x) (W x)
        - T' x (Y x) (cov.toFun Z x (X x)) (W x)
        - T' x (Y x) (Z x) (cov.toFun W x (X x)))
    have hpair_T : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T b (Y b) (Z b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT_t hY hZ hW
    have hpair_T' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => T' b (Y b) (Z b) (W b)) x :=
      mdifferentiableAt_tensor03_pairing hT'_t hY hZ hW
    have hpair_eq : (fun b : M => (T + T') b (Y b) (Z b) (W b)) =
        (fun b : M => T b (Y b) (Z b) (W b)) +
          (fun b : M => T' b (Y b) (Z b) (W b)) := by
      funext b
      simp only [Pi.add_apply, add_apply]
    have hext_add : mvfderiv (I := I) (fun b => (T + T') b (Y b) (Z b) (W b)) x =
        mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x +
        mvfderiv (I := I) (fun b => T' b (Y b) (Z b) (W b)) x := by
      rw [hpair_eq, mvfderiv_add hpair_T hpair_T']
    rw [hext_add]
    simp only [Pi.add_apply, add_apply]
    ring

private lemma tensor03CovFun_add
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T T' : Π x : M,
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (hT' : MDiffAtTensor03 T' x) :
    tensor03CovFun cov (T + T') x =
      tensor03CovFun cov T x + tensor03CovFun cov T' x := by
  ext v y z w
  exact tensor03CovFun_add_apply cov hT hT' v y z w

private lemma tensor03CovFun_leibniz_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M,
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {g : M → ℝ} {x : M} (hT : MDiffAtTensor03 T x) (hg : MDiffAt g x)
    (v y z w : TangentSpace I x) :
    tensor03CovFun cov (g • T) x v y z w =
      g x • tensor03CovFun cov T x v y z w +
        mvfderiv (I := I) g x v • T x y z w := by
    classical
    have hT_t : MDiffAtTensor03 T x := hT
    have hsum_T : MDiffAtTensor03 (g • T) x := hg.smul_section hT
    set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
    set Y : Π x : M, TangentSpace I x := FiberBundle.extend E y
    set Z : Π x : M, TangentSpace I x := FiberBundle.extend E z
    set W : Π x : M, TangentSpace I x := FiberBundle.extend E w
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend ..
    have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
    have hXx : X x = v := by simp [X]
    have hYx : Y x = y := by simp [Y]
    have hZx : Z x = z := by simp [Z]
    have hWx : W x = w := by simp [W]
    rw [show v = X x from hXx.symm, show y = Y x from hYx.symm,
        show z = Z x from hZx.symm, show w = W x from hWx.symm]
    rw [tensor03CovFun_apply, tensor03CovFun_apply]
    rw [tensor03CovAt_apply_of_diff_extend cov hsum_T hY hZ hW]
    rw [tensor03CovAt_apply_of_diff_extend cov hT_t hY hZ hW]
    change mvfderiv (I := I) (fun b => (g • T) b (Y b) (Z b) (W b)) x (X x)
        - (g • T) x (cov.toFun Y x (X x)) (Z x) (W x)
        - (g • T) x (Y x) (cov.toFun Z x (X x)) (W x)
        - (g • T) x (Y x) (Z x) (cov.toFun W x (X x)) =
      g x • (mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x (X x)
        - T x (cov.toFun Y x (X x)) (Z x) (W x)
        - T x (Y x) (cov.toFun Z x (X x)) (W x)
        - T x (Y x) (Z x) (cov.toFun W x (X x))) +
      mvfderiv (I := I) g x (X x) • T x (Y x) (Z x) (W x)
    set h : M → ℝ := fun b => T b (Y b) (Z b) (W b) with hh_def
    have hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x :=
      mdifferentiableAt_tensor03_pairing hT_t hY hZ hW
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g x := hg
    have hpair_eq : (fun b : M => (g • T) b (Y b) (Z b) (W b)) = (fun b : M => g b * h b) := by
      funext b
      simp only [Pi.smul_apply', smul_apply, smul_eq_mul, hh_def]
    rw [hpair_eq, mvfderiv_mul_apply hg' hh]
    simp only [Pi.smul_apply', smul_apply]
    have hhx : h x = T x (Y x) (Z x) (W x) := rfl
    rw [hhx]
    simp only [smul_eq_mul]
    ring

private lemma tensor03CovFun_leibniz
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M,
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {g : M → ℝ} {x : M} (hT : MDiffAtTensor03 T x) (hg : MDiffAt g x) :
    tensor03CovFun cov (g • T) x =
      g x • tensor03CovFun cov T x + (mvfderiv (I := I) g x).smulRight (T x) := by
  ext v y z w
  simpa only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply] using tensor03CovFun_leibniz_apply cov hT hg v y z w

lemma tensor03CovFun_isCovariantDerivativeOn
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    IsCovariantDerivativeOn (V := (fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (tensor03CovFun cov) Set.univ where
  add hT hT' _hx := tensor03CovFun_add cov hT hT'
  leibniz hT hg _hx := tensor03CovFun_leibniz cov hT hg

def tensor03Cov
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) where
  toFun := tensor03CovFun cov
  isCovariantDerivativeOnUniv := tensor03CovFun_isCovariantDerivativeOn cov

lemma tensor03Cov_toFun
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (tensor03Cov cov).toFun = tensor03CovFun cov := rfl

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/CovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Calculus.lean ======
section



open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

noncomputable local instance tensor03CalculusModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensor03CalculusModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensor03CalculusModelTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusModelTrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensor03CalculusModelQuadrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusModelQuadrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensor03CalculusTangentDualNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusTangentDualNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensor03CalculusTangentBilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusTangentBilinearNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance tensor03CalculusTangentTrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusTangentTrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance tensor03CalculusTangentTrilinearAddCommGroup (x : M) :
    AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (tensor03CalculusTangentTrilinearNormedAddCommGroup x).toAddCommGroup

local instance tensor03CalculusTangentTrilinearModule (x : M) :
    Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    tensor03CalculusTangentTrilinearNormedAddCommGroup x
  letI : NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    tensor03CalculusTangentTrilinearNormedSpace x
  exact NormedSpace.toModule

local instance tensor03CalculusTangentTrilinearSMul (x : M) :
    SMul ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (tensor03CalculusTangentTrilinearModule x).toDistribMulAction.toMulAction.toSemigroupAction.toSMul

local instance tensor03CalculusTangentTrilinearTopology (x : M) :
    TopologicalSpace
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    tensor03CalculusTangentTrilinearNormedAddCommGroup x
  infer_instance

local instance tensor03CalculusSectionAddCommGroup :
    AddCommGroup
      (Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.addCommGroup

local instance tensor03CalculusSectionModule :
    Module ℝ
      (Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.module M _ ℝ

noncomputable local instance tensor03CalculusTangentQuadrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance tensor03CalculusTangentQuadrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance tensor03CalculusTensor01TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance tensor03CalculusTensor01FiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance tensor03CalculusTensor01VectorBundle :
    VectorBundle ℝ (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance tensor03CalculusTensor01ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance tensor03CalculusTensor02TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance tensor03CalculusIteratedTensor02FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance tensor03CalculusIteratedTensor02VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance tensor03CalculusIteratedTensor02ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance tensor03CalculusTensor03TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance tensor03CalculusTensor03FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance tensor03CalculusTensor03VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance tensor03CalculusTensor03ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

theorem tensor03Cov_pairing
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x)
    {Y Z W : Π x : M, TangentSpace I x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x)
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun b => T b (Y b) (Z b) (W b)) x v =
      ((tensor03Cov cov).toFun T x v) (Y x) (Z x) (W x)
        + T x (cov.toFun Y x v) (Z x) (W x)
        + T x (Y x) (cov.toFun Z x v) (W x)
        + T x (Y x) (Z x) (cov.toFun W x v) := by
  classical
  set X : Π x : M, TangentSpace I x := FiberBundle.extend E v
  have hXx : X x = v := by simp [X]
  rw [show v = X x from hXx.symm]
  rw [tensor03Cov_toFun, tensor03CovFun_apply,
      tensor03CovAt_apply_of_diff_extend cov hT hY hZ hW]
  unfold tensor03Scalar
  ring

def tensor02CovIterate
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →
      (Π x : M, TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  fun T => (tensor03Cov cov).toFun ((tensor02Cov cov).toFun T)

@[simp] lemma tensor02CovIterate_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    tensor02CovIterate cov T x =
      (tensor03Cov cov).toFun ((tensor02Cov cov).toFun T) x := rfl

theorem tensor03Cov_add
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T T' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (hT' : MDiffAtTensor03 T' x) :
    (tensor03Cov cov).toFun (T + T') x =
      (tensor03Cov cov).toFun T x + (tensor03Cov cov).toFun T' x := by
  set D := tensor03Cov cov
  exact D.isCovariantDerivativeOnUniv.add hT hT' (Set.mem_univ x)

theorem tensor03Cov_smul
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (a : ℝ) (hT : MDiffAtTensor03 T x) :
    (tensor03Cov cov).toFun (a • T) x = a • (tensor03Cov cov).toFun T x := by
  set D := tensor03Cov cov
  exact D.isCovariantDerivativeOnUniv.smul_const a hT (Set.mem_univ x)

theorem tensor03Cov_sub
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T T' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {x : M} (hT : MDiffAtTensor03 T x) (hT' : MDiffAtTensor03 T' x) :
    (tensor03Cov cov).toFun (T - T') x =
      (tensor03Cov cov).toFun T x - (tensor03Cov cov).toFun T' x := by
  have hT'neg : MDiffAtTensor03 (-T') x := mdifferentiableAt_neg_section hT'
  have hneg : (tensor03Cov cov).toFun (-T') x = -(tensor03Cov cov).toFun T' x := by
    simpa only [neg_one_smul] using tensor03Cov_smul cov (-1) hT'
  rw [sub_eq_add_neg, tensor03Cov_add cov hT hT'neg, hneg, sub_eq_add_neg]

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor03/Calculus.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/PointwiseBundleInstances.lean ======
section


noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable local instance pointwiseModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance pointwiseModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance pointwiseModelTrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseModelTrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance pointwiseModelQuadrilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseModelQuadrilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance pointwiseTangentDualNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseTangentDualNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance pointwiseTangentBilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseTangentBilinearNormedSpace (x : M) :
    NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance pointwiseTangentTrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseTangentTrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance pointwiseTangentTrilinearAddCommGroup (x : M) :
    AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentTrilinearNormedAddCommGroup x).toAddCommGroup

local instance pointwiseTangentTrilinearModule (x : M) :
    Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentTrilinearNormedAddCommGroup x
  letI : NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentTrilinearNormedSpace x
  exact NormedSpace.toModule

local instance pointwiseTangentTrilinearSMul (x : M) :
    SMul ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentTrilinearModule x).toDistribMulAction.toMulAction.toSemigroupAction.toSMul

local instance pointwiseTangentTrilinearTopology (x : M) :
    TopologicalSpace
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentTrilinearNormedAddCommGroup x
  infer_instance

local instance pointwiseSectionAddCommGroup :
    AddCommGroup
      (Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.addCommGroup

local instance pointwiseSectionModule :
    Module ℝ
      (Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.module M _ ℝ

noncomputable local instance pointwiseTangentQuadrilinearNormedAddCommGroup (x : M) :
    NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance pointwiseTangentQuadrilinearNormedSpace (x : M) :
    NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance pointwiseTangentQuadrilinearAddCommGroup (x : M) :
    AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentQuadrilinearNormedAddCommGroup x).toAddCommGroup

local instance pointwiseTangentQuadrilinearModule (x : M) :
    Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentQuadrilinearNormedAddCommGroup x
  letI : NormedSpace ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentQuadrilinearNormedSpace x
  exact NormedSpace.toModule

local instance pointwiseTangentBilinearAddCommGroup (x : M) :
    AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (pointwiseTangentBilinearNormedAddCommGroup x).toAddCommGroup

local instance pointwiseTangentBilinearModule (x : M) :
    Module ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentBilinearNormedAddCommGroup x
  letI : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    pointwiseTangentBilinearNormedSpace x
  exact NormedSpace.toModule

local instance pointwiseBilinearSectionAddCommGroup :
    AddCommGroup (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.addCommGroup

local instance pointwiseBilinearSectionModule :
    Module ℝ (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Pi.module M _ ℝ

local instance pointwiseTensor0SModelNormedAddCommGroup {s : ℕ} :
    NormedAddCommGroup (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.instNormedAddCommGroupTensor0SModel s

local instance pointwiseTensor0SModelNormedSpace {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

local instance pointwiseTensorRSModelNormedAddCommGroup {r s : ℕ} :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

local instance pointwiseTensorRSModelNormedSpace {r s : ℕ} :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

local instance pointwiseTensor01TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance pointwiseTensor01FiberBundle :
    FiberBundle (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance pointwiseTensor01VectorBundle :
    VectorBundle ℝ (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) ℝ (fun _ : M => ℝ)

local instance pointwiseTensor01ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance pointwiseTensor02TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseIteratedTensor02FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseIteratedTensor02VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] ℝ) (fun x : M => TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseIteratedTensor02ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance pointwiseTensor03TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseTensor03FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseTensor03VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseTensor03ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance pointwiseTensor04TotalSpaceTopology :
    TopologicalSpace
      (TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseTensor04FiberBundle :
    FiberBundle (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseTensor04VectorBundle :
    VectorBundle ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    E (TangentSpace I) (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] ℝ)

local instance pointwiseTensor04ContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) I :=
  ContMDiffVectorBundle.continuousLinearMap

local instance pointwiseTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

local instance pointwiseTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/PointwiseBundleInstances.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/Jets.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [local instance]
  pointwiseModelDualNormedAddCommGroup
  pointwiseModelDualNormedSpace
  pointwiseModelBilinearNormedAddCommGroup
  pointwiseModelBilinearNormedSpace
  pointwiseModelTrilinearNormedAddCommGroup
  pointwiseModelTrilinearNormedSpace
  pointwiseModelQuadrilinearNormedAddCommGroup
  pointwiseModelQuadrilinearNormedSpace
  pointwiseTangentDualNormedAddCommGroup
  pointwiseTangentDualNormedSpace
  pointwiseTangentBilinearNormedAddCommGroup
  pointwiseTangentBilinearNormedSpace
  pointwiseTangentTrilinearNormedAddCommGroup
  pointwiseTangentTrilinearNormedSpace
  pointwiseTangentTrilinearAddCommGroup
  pointwiseTangentTrilinearModule
  pointwiseTangentTrilinearSMul
  pointwiseTangentTrilinearTopology
  pointwiseSectionAddCommGroup
  pointwiseSectionModule
  pointwiseTangentQuadrilinearNormedAddCommGroup
  pointwiseTangentQuadrilinearNormedSpace
  pointwiseTangentQuadrilinearAddCommGroup
  pointwiseTangentQuadrilinearModule
  pointwiseTangentBilinearAddCommGroup
  pointwiseTangentBilinearModule
  pointwiseBilinearSectionAddCommGroup
  pointwiseBilinearSectionModule
  pointwiseTensor0SModelNormedAddCommGroup
  pointwiseTensor0SModelNormedSpace
  pointwiseTensorRSModelNormedAddCommGroup
  pointwiseTensorRSModelNormedSpace
  pointwiseTensor01TotalSpaceTopology
  pointwiseTensor01FiberBundle
  pointwiseTensor01VectorBundle
  pointwiseTensor01ContMDiffVectorBundle
  pointwiseTensor02TotalSpaceTopology
  pointwiseIteratedTensor02FiberBundle
  pointwiseIteratedTensor02VectorBundle
  pointwiseIteratedTensor02ContMDiffVectorBundle
  pointwiseTensor03TotalSpaceTopology
  pointwiseTensor03FiberBundle
  pointwiseTensor03VectorBundle
  pointwiseTensor03ContMDiffVectorBundle
  pointwiseTensor04TotalSpaceTopology
  pointwiseTensor04FiberBundle
  pointwiseTensor04VectorBundle
  pointwiseTensor04ContMDiffVectorBundle
  pointwiseTensorRSTotalSpaceTopology
  pointwiseTensorRSFiberBundle

def metricDifference02 (g₁ g₂ : SmoothRiemannianMetric I M) :
    Π b : M, TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ :=
  fun b => metricTensor02 (I := I) g₁ b - metricTensor02 (I := I) g₂ b

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem metricDifference02_apply
    (g₁ g₂ : SmoothRiemannianMetric I M) (b : M) (v w : TangentSpace I b) :
    metricDifference02 (I := I) g₁ g₂ b v w =
      g₁.inner b v w - g₂.inner b v w := by
  change (metricTensor02 (I := I) g₁ b - metricTensor02 (I := I) g₂ b) v w =
    g₁.inner b v w - g₂.inner b v w
  rw [sub_apply, sub_apply]
  rfl

def metricDifference02Cov (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (b : M) :
    TangentSpace I b →L[ℝ]
      (TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) :=
  (tensor02Cov (LeviCivita (I := I) g₀)).toFun
    (metricDifference02 (I := I) g₁ g₂) b

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem metricDifference02Cov_eq_sub
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (b : M) :
    metricDifference02Cov (I := I) g₀ g₁ g₂ b =
      (tensor02Cov (LeviCivita (I := I) g₀)).toFun
          (metricTensor02 (I := I) g₁) b
        - (tensor02Cov (LeviCivita (I := I) g₀)).toFun
          (metricTensor02 (I := I) g₂) b := by
  classical
  set cov := tensor02Cov (LeviCivita (I := I) g₀) with hcov_def
  have hcovOn := cov.isCovariantDerivativeOnUniv
  have hT₁ : MDiffAtTensor02 (metricTensor02 (I := I) g₁) b :=
    metricTensor02_mdiff (I := I) g₁ b
  have hT₂ : MDiffAtTensor02 (metricTensor02 (I := I) g₂) b :=
    metricTensor02_mdiff (I := I) g₂ b
  have hT₂neg : MDiffAtTensor02 (-(metricTensor02 (I := I) g₂)) b :=
    mdifferentiableAt_neg_section hT₂
  have hneg : cov.toFun (-(metricTensor02 (I := I) g₂)) b =
      - cov.toFun (metricTensor02 (I := I) g₂) b := by
    have hsum : cov.toFun (metricTensor02 (I := I) g₂
          + (-(metricTensor02 (I := I) g₂))) b =
        cov.toFun (metricTensor02 (I := I) g₂) b
          + cov.toFun (-(metricTensor02 (I := I) g₂)) b :=
      hcovOn.add hT₂ hT₂neg (Set.mem_univ b)
    rw [add_neg_cancel] at hsum
    have hzero : cov.toFun (0 : Π x : M,
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b = 0 :=
      hcovOn.zero (Set.mem_univ b)
    rw [hzero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  have hadd : cov.toFun (metricTensor02 (I := I) g₁
        + (-(metricTensor02 (I := I) g₂))) b =
      cov.toFun (metricTensor02 (I := I) g₁) b
        + cov.toFun (-(metricTensor02 (I := I) g₂)) b :=
    hcovOn.add hT₁ hT₂neg (Set.mem_univ b)
  have hdiff_eq : metricDifference02 (I := I) g₁ g₂ =
      metricTensor02 (I := I) g₁ + (-(metricTensor02 (I := I) g₂)) := by
    funext c
    simp only [metricDifference02, metricTensor02, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  calc metricDifference02Cov (I := I) g₀ g₁ g₂ b
      = cov.toFun (metricDifference02 (I := I) g₁ g₂) b := rfl
    _ = cov.toFun (metricTensor02 (I := I) g₁
          + (-(metricTensor02 (I := I) g₂))) b := by rw [hdiff_eq]
    _ = cov.toFun (metricTensor02 (I := I) g₁) b
          + cov.toFun (-(metricTensor02 (I := I) g₂)) b := hadd
    _ = cov.toFun (metricTensor02 (I := I) g₁) b
          - cov.toFun (metricTensor02 (I := I) g₂) b := by rw [hneg]; abel

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricTensor02Cov_mdiffAtTensor03
    (g₀ g : SmoothRiemannianMetric I M) (x : M) :
    MDiffAtTensor03 (I := I)
      ((tensor02Cov (LeviCivita (I := I) g₀)).toFun (metricTensor02 (I := I) g)) x := by
  classical
  have hmetric : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricTensor02 (I := I) g b)) := g.contMDiff
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative
      (tensor02Cov (LeviCivita (I := I) g₀)) ∞ :=
    tensor02Cov_isContMDiff (LeviCivita (I := I) g₀)
  have h_le : (∞ : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) + 1 := by rw [ENat.coe_top_add_one]
  have hmetric₁ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((∞ : WithTop ℕ∞) + 1)
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricTensor02 (I := I) g b)) Set.univ :=
    contMDiffOn_univ.mpr (hmetric.of_le h_le)
  have hcovOn := hcov.contMDiff
  have hsmooth :=
    hcovOn.contMDiff (σ := metricTensor02 (I := I) g) hmetric₁
  exact (contMDiffOn_univ.mp hsmooth x).mdifferentiableAt (by simp)

def metricDifference02CovIterate (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (b : M) :
    TangentSpace I b →L[ℝ]
      (TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) :=
  tensor02CovIterate (LeviCivita (I := I) g₀) (metricDifference02 (I := I) g₁ g₂) b

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricDifference02CovIterate_eq_sub
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (b : M) :
    metricDifference02CovIterate (I := I) g₀ g₁ g₂ b =
      tensor02CovIterate (LeviCivita (I := I) g₀) (metricTensor02 (I := I) g₁) b
        - tensor02CovIterate (LeviCivita (I := I) g₀) (metricTensor02 (I := I) g₂) b := by
  classical
  set cov := LeviCivita (I := I) g₀ with hcov_def
  have hinner_eq : (tensor02Cov cov).toFun (metricDifference02 (I := I) g₁ g₂) =
      (tensor02Cov cov).toFun (metricTensor02 (I := I) g₁)
        - (tensor02Cov cov).toFun (metricTensor02 (I := I) g₂) := by
    funext c
    have h := metricDifference02Cov_eq_sub (I := I) g₀ g₁ g₂ c
    have hlhs : metricDifference02Cov (I := I) g₀ g₁ g₂ c =
        (tensor02Cov cov).toFun (metricDifference02 (I := I) g₁ g₂) c := rfl
    rw [hlhs] at h
    rw [h]
    rfl
  have hS₁ : MDiffAtTensor03 (I := I)
      ((tensor02Cov cov).toFun (metricTensor02 (I := I) g₁)) b :=
    metricTensor02Cov_mdiffAtTensor03 (I := I) g₀ g₁ b
  have hS₂ : MDiffAtTensor03 (I := I)
      ((tensor02Cov cov).toFun (metricTensor02 (I := I) g₂)) b :=
    metricTensor02Cov_mdiffAtTensor03 (I := I) g₀ g₂ b
  calc metricDifference02CovIterate (I := I) g₀ g₁ g₂ b
      = (tensor03Cov cov).toFun
          ((tensor02Cov cov).toFun (metricDifference02 (I := I) g₁ g₂)) b := rfl
    _ = (tensor03Cov cov).toFun
          ((tensor02Cov cov).toFun (metricTensor02 (I := I) g₁)
            - (tensor02Cov cov).toFun (metricTensor02 (I := I) g₂)) b := by
        rw [hinner_eq]
    _ = (tensor03Cov cov).toFun
          ((tensor02Cov cov).toFun (metricTensor02 (I := I) g₁)) b
        - (tensor03Cov cov).toFun
          ((tensor02Cov cov).toFun (metricTensor02 (I := I) g₂)) b :=
        tensor03Cov_sub cov hS₁ hS₂
    _ = tensor02CovIterate cov (metricTensor02 (I := I) g₁) b
        - tensor02CovIterate cov (metricTensor02 (I := I) g₂) b := rfl

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/Jets.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/CovariantSmoothness.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [local instance]
  pointwiseModelDualNormedAddCommGroup
  pointwiseModelDualNormedSpace
  pointwiseModelBilinearNormedAddCommGroup
  pointwiseModelBilinearNormedSpace
  pointwiseModelTrilinearNormedAddCommGroup
  pointwiseModelTrilinearNormedSpace
  pointwiseModelQuadrilinearNormedAddCommGroup
  pointwiseModelQuadrilinearNormedSpace
  pointwiseTangentDualNormedAddCommGroup
  pointwiseTangentDualNormedSpace
  pointwiseTangentBilinearNormedAddCommGroup
  pointwiseTangentBilinearNormedSpace
  pointwiseTangentTrilinearNormedAddCommGroup
  pointwiseTangentTrilinearNormedSpace
  pointwiseTangentTrilinearAddCommGroup
  pointwiseTangentTrilinearModule
  pointwiseTangentTrilinearSMul
  pointwiseTangentTrilinearTopology
  pointwiseSectionAddCommGroup
  pointwiseSectionModule
  pointwiseTangentQuadrilinearNormedAddCommGroup
  pointwiseTangentQuadrilinearNormedSpace
  pointwiseTangentQuadrilinearAddCommGroup
  pointwiseTangentQuadrilinearModule
  pointwiseTangentBilinearAddCommGroup
  pointwiseTangentBilinearModule
  pointwiseBilinearSectionAddCommGroup
  pointwiseBilinearSectionModule
  pointwiseTensor0SModelNormedAddCommGroup
  pointwiseTensor0SModelNormedSpace
  pointwiseTensorRSModelNormedAddCommGroup
  pointwiseTensorRSModelNormedSpace
  pointwiseTensor01TotalSpaceTopology
  pointwiseTensor01FiberBundle
  pointwiseTensor01VectorBundle
  pointwiseTensor01ContMDiffVectorBundle
  pointwiseTensor02TotalSpaceTopology
  pointwiseIteratedTensor02FiberBundle
  pointwiseIteratedTensor02VectorBundle
  pointwiseIteratedTensor02ContMDiffVectorBundle
  pointwiseTensor03TotalSpaceTopology
  pointwiseTensor03FiberBundle
  pointwiseTensor03VectorBundle
  pointwiseTensor03ContMDiffVectorBundle
  pointwiseTensor04TotalSpaceTopology
  pointwiseTensor04FiberBundle
  pointwiseTensor04VectorBundle
  pointwiseTensor04ContMDiffVectorBundle
  pointwiseTensorRSTotalSpaceTopology
  pointwiseTensorRSFiberBundle

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensor03_pairing_contMDiff
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    {Y Z W : Π x : M, TangentSpace I x}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (Y b)))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (Z b)))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (W b))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => S b (Y b) (Z b) (W b)) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b (Y b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (b := fun b : M => b) (ϕ := fun b => S b) (v := fun b => Y b) hS hY
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (S b (Y b) (Z b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (b := fun b : M => b) (ϕ := fun b => S b (Y b)) (v := fun b => Z b) h1 hZ
  have h3 : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) b (S b (Y b) (Z b) (W b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun _ : M => ℝ)
      (b := fun b : M => b) (ϕ := fun b => S b (Y b) (Z b)) (v := fun b => W b) h2 hW
  intro x
  exact (contMDiffAt_section (F := ℝ) (E := fun _ : M => ℝ) x).mp (h3 x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem tensor03Cov_quad_apply_smooth
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    (Y Z W U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => ((((tensor03Cov cov).toFun S x (Y x)) (Z x)) (W x)) (U x)) := by
  have h_eq : ∀ x : M,
      ((((tensor03Cov cov).toFun S x (Y x)) (Z x)) (W x)) (U x) =
        mvfderiv (I := I) (fun b => S b (Z b) (W b) (U b)) x (Y x)
          - S x (cov.toFun Z x (Y x)) (W x) (U x)
          - S x (Z x) (cov.toFun W x (Y x)) (U x)
          - S x (Z x) (W x) (cov.toFun U x (Y x)) := by
    intro x
    have hSx : MDiffAtTensor03 S x := (hS x).mdifferentiableAt (by simp)
    have hZx := (Z.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hWx := (W.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hUx := (U.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h := tensor03CovAt_apply_of_diff_extend cov hSx
      (X := fun x => Y x) hZx hWx hUx
    rw [tensor03Cov_toFun, tensor03CovFun_apply, h]
    rfl
  have h_pair : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => S b (Z b) (W b) (U b)) :=
    tensor03_pairing_contMDiff hS Z.contMDiff W.contMDiff U.contMDiff
  have h_extDeriv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] (Bundle.Trivial M ℝ) x)
        x (mvfderiv (I := I) (fun b => S b (Z b) (W b) (U b)) x)) :=
    cotangentCov_mvfderiv_smooth h_pair
  have h_extDeriv_Y : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := I) (fun b => S b (Z b) (W b) (U b)) x (Y x)) := by
    have hap : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x
          (mvfderiv (I := I) (fun b => S b (Z b) (W b) (U b)) x (Y x))) :=
      ContMDiff.clm_bundle_apply
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => (Bundle.Trivial M ℝ) x)
        (b := fun x : M => x)
        (ϕ := fun x => mvfderiv (I := I) (fun b => S b (Z b) (W b) (U b)) x)
        (v := fun x => Y x) h_extDeriv Y.contMDiff
    intro x
    exact (contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ) x).mp (hap x)
  have h_covApp : ∀ (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x => TotalSpace.mk' E (E := TangentSpace I) x (cov.toFun (fun y => V y) x (Y x))) := by
    intro V
    have hcovV : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x
          (cov.toFun (fun y => V y) x)) :=
      cotangentCov_covApply_smooth cov V.contMDiff
    exact ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := fun x : M => x) (ϕ := fun x => cov.toFun (fun y => V y) x)
      (v := fun x => Y x) hcovV Y.contMDiff
  have h_t1 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => S x (cov.toFun Z x (Y x)) (W x) (U x)) :=
    tensor03_pairing_contMDiff hS (h_covApp Z) W.contMDiff U.contMDiff
  have h_t2 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => S x (Z x) (cov.toFun W x (Y x)) (U x)) :=
    tensor03_pairing_contMDiff hS Z.contMDiff (h_covApp W) U.contMDiff
  have h_t3 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => S x (Z x) (W x) (cov.toFun U x (Y x))) :=
    tensor03_pairing_contMDiff hS Z.contMDiff W.contMDiff (h_covApp U)
  have h_combined : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := I) (fun b => S b (Z b) (W b) (U b)) x (Y x)
        - S x (cov.toFun Z x (Y x)) (W x) (U x)
        - S x (Z x) (cov.toFun W x (Y x)) (U x)
        - S x (Z x) (W x) (cov.toFun U x (Y x))) :=
    ((h_extDeriv_Y.sub h_t1).sub h_t2).sub h_t3
  exact h_combined.congr (fun x => h_eq x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
private theorem tensor03Cov_output_apply3_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    (Y Z W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) x
        ((tensor03Cov cov).toFun S x (Y x) (Z x) (W x))) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x => (tensor03Cov cov).toFun S x (Y x) (Z x) (W x))
  intro U
  have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => ((((tensor03Cov cov).toFun S x (Y x)) (Z x)) (W x)) (U x)) :=
    tensor03Cov_quad_apply_smooth cov hS Y Z W U
  intro x
  rw [contMDiffAt_section]
  refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change ((((tensor03Cov cov).toFun S y (Y y)) (Z y)) (W y)) (U y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x
      ⟨y, ((((tensor03Cov cov).toFun S y (Y y)) (Z y)) (W y)) (U y)⟩).2
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
private theorem tensor03Cov_output_apply2_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((tensor03Cov cov).toFun S x (Y x) (Z x))) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x => (tensor03Cov cov).toFun S x (Y x) (Z x))
  intro W
  exact tensor03Cov_output_apply3_contMDiff cov hS Y Z W

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem tensor03Cov_output_apply_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((tensor03Cov cov).toFun S x (Y x))) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))
    (φ := fun x => (tensor03Cov cov).toFun S x (Y x))
  intro Z
  exact tensor03Cov_output_apply2_contMDiff cov hS Y Z

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem tensor03Cov_output_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))) ∞
      (fun x : M => TotalSpace.mk'
        (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) x
        ((tensor03Cov cov).toFun S x)) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ]
      (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))
    (φ := fun x => (tensor03Cov cov).toFun S x)
  intro Y
  exact tensor03Cov_output_apply_contMDiff cov hS Y

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem tensor02CovIterate_metric_contMDiff
    (g₀ g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))) ∞
      (fun x : M => TotalSpace.mk'
        (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) x
        (tensor02CovIterate (LeviCivita (I := I) g₀) (metricTensor02 (I := I) g) x)) := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative
      (LeviCivita (I := I) g₀) ∞ := inferInstance
  have h_metric : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricTensor02 (I := I) g b)) := g.contMDiff
  have h_le : (∞ : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) + 1 := by rw [ENat.coe_top_add_one]
  have h_metric₁ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((∞ : WithTop ℕ∞) + 1)
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricTensor02 (I := I) g b)) Set.univ :=
    contMDiffOn_univ.mpr (h_metric.of_le h_le)
  have hS₃ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((tensor02Cov (LeviCivita (I := I) g₀)).toFun (metricTensor02 (I := I) g) x)) :=
    contMDiffOn_univ.mp
      ((tensor02Cov_isContMDiff (LeviCivita (I := I) g₀)).contMDiff.contMDiff
        (σ := metricTensor02 (I := I) g) h_metric₁)
  exact tensor03Cov_output_contMDiff (LeviCivita (I := I) g₀) hS₃

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensor02Cov_metric_contMDiff
    (g₀ g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((tensor02Cov (LeviCivita (I := I) g₀)).toFun (metricTensor02 (I := I) g) x)) := by
  have h_metric : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricTensor02 (I := I) g b)) := g.contMDiff
  have h_le : (∞ : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) + 1 := by rw [ENat.coe_top_add_one]
  have h_metric₁ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((∞ : WithTop ℕ∞) + 1)
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun (x : M) => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricTensor02 (I := I) g b)) Set.univ :=
    contMDiffOn_univ.mpr (h_metric.of_le h_le)
  exact contMDiffOn_univ.mp
    ((tensor02Cov_isContMDiff (LeviCivita (I := I) g₀)).contMDiff.contMDiff
      (σ := metricTensor02 (I := I) g) h_metric₁)

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/CovariantSmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/TensorFields.lean ======
section


open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [hIBoundaryless : I.Boundaryless] [hT2Space : T2Space M]
  [SigmaCompactSpace M]

attribute [local instance]
  pointwiseModelDualNormedAddCommGroup
  pointwiseModelDualNormedSpace
  pointwiseModelBilinearNormedAddCommGroup
  pointwiseModelBilinearNormedSpace
  pointwiseModelTrilinearNormedAddCommGroup
  pointwiseModelTrilinearNormedSpace
  pointwiseModelQuadrilinearNormedAddCommGroup
  pointwiseModelQuadrilinearNormedSpace
  pointwiseTangentDualNormedAddCommGroup
  pointwiseTangentDualNormedSpace
  pointwiseTangentBilinearNormedAddCommGroup
  pointwiseTangentBilinearNormedSpace
  pointwiseTangentTrilinearNormedAddCommGroup
  pointwiseTangentTrilinearNormedSpace
  pointwiseTangentTrilinearAddCommGroup
  pointwiseTangentTrilinearModule
  pointwiseTangentTrilinearSMul
  pointwiseTangentTrilinearTopology
  pointwiseSectionAddCommGroup
  pointwiseSectionModule
  pointwiseTangentQuadrilinearNormedAddCommGroup
  pointwiseTangentQuadrilinearNormedSpace
  pointwiseTangentQuadrilinearAddCommGroup
  pointwiseTangentQuadrilinearModule
  pointwiseTangentBilinearAddCommGroup
  pointwiseTangentBilinearModule
  pointwiseBilinearSectionAddCommGroup
  pointwiseBilinearSectionModule
  pointwiseTensor0SModelNormedAddCommGroup
  pointwiseTensor0SModelNormedSpace
  pointwiseTensorRSModelNormedAddCommGroup
  pointwiseTensorRSModelNormedSpace
  pointwiseTensor01TotalSpaceTopology
  pointwiseTensor01FiberBundle
  pointwiseTensor01VectorBundle
  pointwiseTensor01ContMDiffVectorBundle
  pointwiseTensor02TotalSpaceTopology
  pointwiseIteratedTensor02FiberBundle
  pointwiseIteratedTensor02VectorBundle
  pointwiseIteratedTensor02ContMDiffVectorBundle
  pointwiseTensor03TotalSpaceTopology
  pointwiseTensor03FiberBundle
  pointwiseTensor03VectorBundle
  pointwiseTensor03ContMDiffVectorBundle
  pointwiseTensor04TotalSpaceTopology
  pointwiseTensor04FiberBundle
  pointwiseTensor04VectorBundle
  pointwiseTensor04ContMDiffVectorBundle
  pointwiseTensorRSTotalSpaceTopology
  pointwiseTensorRSFiberBundle

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensor02_pairing_contMDiff
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    {Y Z : Π x : M, TangentSpace I x}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (Y b)))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (Z b))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => S b (Y b) (Z b)) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (S b (Y b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (b := fun b : M => b) (ϕ := fun b => S b) (v := fun b => Y b) hS hY
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) b (S b (Y b) (Z b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun _ : M => ℝ)
      (b := fun b : M => b) (ϕ := fun b => S b (Y b)) (v := fun b => Z b) h1 hZ
  intro x
  exact (contMDiffAt_section (F := ℝ) (E := fun _ : M => ℝ) x).mp (h2 x)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensor04_pairing_contMDiff
    {S : Π x : M, TangentSpace I x →L[ℝ]
      (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) b (S b)))
    {Y Z W U : Π x : M, TangentSpace I x}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (Y b)))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (Z b)))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (W b)))
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b (U b))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => S b (Y b) (Z b) (W b) (U b)) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b (Y b))) :=
    ContMDiff.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (b := fun b : M => b) (ϕ := fun b => S b) (v := fun b => Y b) hS hY
  exact tensor03_pairing_contMDiff h1 hZ hW hU

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem chartFrame_component_contMDiffOn
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => S x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  classical
  intro x₀ hx₀
  have h_frame_on : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b))
        (chartAt H α).source := fun k => DifferentialGeometry.Tensor.Coordinates.chartAlphaFrame_section_contMDiffOn (I := I) α k
  obtain ⟨Sf, hSf_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun k : Fin (Module.finrank ℝ E) => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)
      (u := (chartAt H α).source) (p := x₀)
      h_frame_on ((chartAt H α).open_source) hx₀
  have hSf_smooth : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b ((Sf k) b : TangentSpace I b)) :=
    fun k => (Sf k).contMDiff
  have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => S b ((Sf i) b) ((Sf j) b)) :=
    tensor02_pairing_contMDiff hS (hSf_smooth i) (hSf_smooth j)
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => S x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)) x₀ := by
    refine (h_scalar x₀).congr_of_eventuallyEq ?_
    filter_upwards [hSf_eq] with b hb
    rw [hb i, hb j]
  exact h_chart_at.contMDiffWithinAt

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem metricDifference02_contMDiff (g₁ g₂ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricDifference02 (I := I) g₁ g₂ b)) := by
  have hsub :
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (metricDifference02 (I := I) g₁ g₂ b)) =
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b
        (g₁.inner b - g₂.inner b)) := by
    funext c; rfl
  rw [hsub]
  exact g₁.contMDiff.sub_section g₂.contMDiff

private def metricDifference02ModelFun (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x :=
  Tensor0SSpace.ofModel (I := I)
    (biForm₂ToModel (TangentSpace I x) (metricDifference02 (I := I) g₁ g₂ x))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem metricDifference02ModelFun_toModel_apply
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel (metricDifference02ModelFun (I := I) g₁ g₂ x) v =
      metricDifference02 (I := I) g₁ g₂ x (v 0) (v 1) := by
  unfold metricDifference02ModelFun
  change (biForm₂ToModel (TangentSpace I x)
    (metricDifference02 (I := I) g₁ g₂ x)) v = _
  exact biForm₂ToModel_apply (TangentSpace I x) (metricDifference02 (I := I) g₁ g₂ x) v

def metricDifference02Field (g₁ g₂ : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 2 :=
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
  ⟨fun x => metricDifference02ModelFun (I := I) g₁ g₂ x, by
    let d := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
    refine (contMDiff_multilinearSection_iff_coord
      (𝕜 := ℝ) (F := E) (E := (TangentSpace I : M → Type _)) (IB := I)
      (n := (∞ : WithTop ℕ∞)) b _).mpr
      fun σ x₀ => ?_
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x : M => metricDifference02 (I := I) g₁ g₂ x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 0) x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 1) x))
        (chartAt H x₀).source :=
      chartFrame_component_contMDiffOn (I := I)
        (metricDifference02_contMDiff (I := I) g₁ g₂) x₀ (σ 0) (σ 1)
    have hx₀_source : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have h_source_nhd : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds hx₀_source
    refine ((hcomp x₀ hx₀_source).contMDiffAt h_source_nhd).congr_of_eventuallyEq ?_
    have h_base_nhd :
        (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀_base
    filter_upwards [h_base_nhd] with x hx
    rw [continuousMultilinearMap_basis_repr]
    change Tensor0SSpace.toModel (metricDifference02ModelFun (I := I) g₁ g₂ x)
        (fun j => (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (b (σ j))) = _
    rw [metricDifference02ModelFun_toModel_apply]
    rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
include hT2Space in
@[simp] theorem metricDifference02Field_toModel_apply
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) (v : Fin 2 → TangentSpace I x) :
    metricDifference02Field (I := I) g₁ g₂ x v =
      metricDifference02 (I := I) g₁ g₂ x (v 0) (v 1) :=
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem metricDifference02Cov_contMDiff (g₀ g₁ g₂ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (metricDifference02Cov (I := I) g₀ g₁ g₂ x)) := by
  have hsub :
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (metricDifference02Cov (I := I) g₀ g₁ g₂ x)) =
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((tensor02Cov (LeviCivita (I := I) g₀)).toFun (metricTensor02 (I := I) g₁) x
          - (tensor02Cov (LeviCivita (I := I) g₀)).toFun (metricTensor02 (I := I) g₂) x)) := by
    funext c
    exact congrArg _ (metricDifference02Cov_eq_sub (I := I) g₀ g₁ g₂ c)
  rw [hsub]
  exact (tensor02Cov_metric_contMDiff (I := I) g₀ g₁).sub_section
    (tensor02Cov_metric_contMDiff (I := I) g₀ g₂)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem chartFrame_component3_contMDiffOn
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M =>
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) b (S b)))
    (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => S x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x))
      (chartAt H α).source := by
  classical
  intro x₁ hx₁
  have h_frame_on : ∀ m : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun c : M => TotalSpace.mk' E c (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m c))
        (chartAt H α).source := fun m => DifferentialGeometry.Tensor.Coordinates.chartAlphaFrame_section_contMDiffOn (I := I) α m
  obtain ⟨Sf, hSf_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun m : Fin (Module.finrank ℝ E) => fun c : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m c)
      (u := (chartAt H α).source) (p := x₁)
      h_frame_on ((chartAt H α).open_source) hx₁
  have hSf_smooth : ∀ m : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun c : M => TotalSpace.mk' E c ((Sf m) c : TangentSpace I c)) :=
    fun m => (Sf m).contMDiff
  have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun c : M => S c ((Sf i) c) ((Sf j) c) ((Sf k) c)) :=
    tensor03_pairing_contMDiff hS (hSf_smooth i) (hSf_smooth j) (hSf_smooth k)
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => S x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)) x₁ := by
    refine (h_scalar x₁).congr_of_eventuallyEq ?_
    filter_upwards [hSf_eq] with c hc
    rw [hc i, hc j, hc k]
  exact h_chart_at.contMDiffWithinAt

private def metricDifference02CovModelFun (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 3 I x :=
  Tensor0SSpace.ofModel (I := I)
    (triFormToModel (TangentSpace I x) (metricDifference02Cov (I := I) g₀ g₁ g₂ x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
private theorem metricDifference02CovModelFun_toModel_apply
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M) (v : Fin 3 → TangentSpace I x) :
    Tensor0SSpace.toModel (metricDifference02CovModelFun (I := I) g₀ g₁ g₂ x) v =
      metricDifference02Cov (I := I) g₀ g₁ g₂ x (v 0) (v 1) (v 2) := by
  unfold metricDifference02CovModelFun
  change (triFormToModel (TangentSpace I x)
    (metricDifference02Cov (I := I) g₀ g₁ g₂ x)) v = _
  exact triFormToModel_apply (TangentSpace I x) (metricDifference02Cov (I := I) g₀ g₁ g₂ x) v

def metricDifference02CovField (g₀ g₁ g₂ : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
  ⟨fun x => metricDifference02CovModelFun (I := I) g₀ g₁ g₂ x, by
    let d := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
    refine (contMDiff_multilinearSection_iff_coord
      (𝕜 := ℝ) (F := E) (E := (TangentSpace I : M → Type _)) (IB := I)
      (n := (∞ : WithTop ℕ∞)) b _).mpr
      fun σ x₀ => ?_
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x : M => metricDifference02Cov (I := I) g₀ g₁ g₂ x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 0) x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 1) x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 2) x))
        (chartAt H x₀).source :=
      chartFrame_component3_contMDiffOn (I := I)
        (metricDifference02Cov_contMDiff (I := I) g₀ g₁ g₂) x₀ (σ 0) (σ 1) (σ 2)
    have hx₀_source : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have h_source_nhd : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds hx₀_source
    refine ((hcomp x₀ hx₀_source).contMDiffAt h_source_nhd).congr_of_eventuallyEq ?_
    have h_base_nhd :
        (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀_base
    filter_upwards [h_base_nhd] with x hx
    rw [continuousMultilinearMap_basis_repr]
    change Tensor0SSpace.toModel (metricDifference02CovModelFun (I := I) g₀ g₁ g₂ x)
        (fun j => (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (b (σ j))) = _
    rw [metricDifference02CovModelFun_toModel_apply]
    rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
include hIBoundaryless hT2Space in
@[simp] theorem metricDifference02CovField_toModel_apply
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M) (v : Fin 3 → TangentSpace I x) :
    metricDifference02CovField (I := I) g₀ g₁ g₂ x v =
      metricDifference02Cov (I := I) g₀ g₁ g₂ x (v 0) (v 1) (v 2) :=
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem metricDifference02CovIterate_contMDiff (g₀ g₁ g₂ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) x
        (metricDifference02CovIterate (I := I) g₀ g₁ g₂ x)) := by
  have hS₁ := tensor02CovIterate_metric_contMDiff (I := I) g₀ g₁
  have hS₂ := tensor02CovIterate_metric_contMDiff (I := I) g₀ g₂
  have hsub :
      (fun x : M => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) x
        (metricDifference02CovIterate (I := I) g₀ g₁ g₂ x)) =
      (fun x : M => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) x
        (tensor02CovIterate (LeviCivita (I := I) g₀) (metricTensor02 (I := I) g₁) x
          - tensor02CovIterate (LeviCivita (I := I) g₀) (metricTensor02 (I := I) g₂) x)) := by
    funext c
    exact congrArg _ (metricDifference02CovIterate_eq_sub (I := I) g₀ g₁ g₂ c)
  rw [hsub]
  exact hS₁.sub_section hS₂

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem chartFrame_component4_contMDiffOn
    {S : Π x : M, TangentSpace I x →L[ℝ]
      (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))))
        (E := fun x : M => TangentSpace I x →L[ℝ]
          (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)))) b (S b)))
    (α : M) (i j k l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => S x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x))
      (chartAt H α).source := by
  classical
  intro x₁ hx₁
  have h_frame_on : ∀ m : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun c : M => TotalSpace.mk' E c (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m c))
        (chartAt H α).source := fun m => DifferentialGeometry.Tensor.Coordinates.chartAlphaFrame_section_contMDiffOn (I := I) α m
  obtain ⟨Sf, hSf_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun m : Fin (Module.finrank ℝ E) => fun c : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m c)
      (u := (chartAt H α).source) (p := x₁)
      h_frame_on ((chartAt H α).open_source) hx₁
  have hSf_smooth : ∀ m : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun c : M => TotalSpace.mk' E c ((Sf m) c : TangentSpace I c)) :=
    fun m => (Sf m).contMDiff
  have h_scalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun c : M => S c ((Sf i) c) ((Sf j) c) ((Sf k) c) ((Sf l) c)) :=
    tensor04_pairing_contMDiff hS (hSf_smooth i) (hSf_smooth j) (hSf_smooth k) (hSf_smooth l)
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => S x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x)) x₁ := by
    refine (h_scalar x₁).congr_of_eventuallyEq ?_
    filter_upwards [hSf_eq] with c hc
    rw [hc i, hc j, hc k, hc l]
  exact h_chart_at.contMDiffWithinAt

private def metricDifference02CovIterateModelFun (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 4 I x :=
  Tensor0SSpace.ofModel (I := I)
    (quadFormToModel (TangentSpace I x) (metricDifference02CovIterate (I := I) g₀ g₁ g₂ x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
private theorem metricDifference02CovIterateModelFun_toModel_apply
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M) (v : Fin 4 → TangentSpace I x) :
    Tensor0SSpace.toModel (metricDifference02CovIterateModelFun (I := I) g₀ g₁ g₂ x) v =
      metricDifference02CovIterate (I := I) g₀ g₁ g₂ x (v 0) (v 1) (v 2) (v 3) := by
  unfold metricDifference02CovIterateModelFun
  change (quadFormToModel (TangentSpace I x)
    (metricDifference02CovIterate (I := I) g₀ g₁ g₂ x)) v = _
  exact quadFormToModel_apply (TangentSpace I x) (metricDifference02CovIterate (I := I) g₀ g₁ g₂ x) v

def metricDifference02CovIterateField (g₀ g₁ g₂ : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  letI := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := ∞)
  ⟨fun x => metricDifference02CovIterateModelFun (I := I) g₀ g₁ g₂ x, by
    let d := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
    refine (contMDiff_multilinearSection_iff_coord
      (𝕜 := ℝ) (F := E) (E := (TangentSpace I : M → Type _)) (IB := I)
      (n := (∞ : WithTop ℕ∞)) b _).mpr
      fun σ x₀ => ?_
    have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun x : M => metricDifference02CovIterate (I := I) g₀ g₁ g₂ x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 0) x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 1) x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 2) x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (σ 3) x))
        (chartAt H x₀).source :=
      chartFrame_component4_contMDiffOn (I := I)
        (metricDifference02CovIterate_contMDiff (I := I) g₀ g₁ g₂) x₀ (σ 0) (σ 1) (σ 2) (σ 3)
    have hx₀_source : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have h_source_nhd : (chartAt H x₀).source ∈ 𝓝 x₀ :=
      (chartAt H x₀).open_source.mem_nhds hx₀_source
    refine ((hcomp x₀ hx₀_source).contMDiffAt h_source_nhd).congr_of_eventuallyEq ?_
    have h_base_nhd :
        (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀_base
    filter_upwards [h_base_nhd] with x hx
    rw [continuousMultilinearMap_basis_repr]
    change Tensor0SSpace.toModel (metricDifference02CovIterateModelFun (I := I) g₀ g₁ g₂ x)
        (fun j => (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (b (σ j))) = _
    rw [metricDifference02CovIterateModelFun_toModel_apply]
    rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
include hIBoundaryless hT2Space in
@[simp] theorem metricDifference02CovIterateField_toModel_apply
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M) (v : Fin 4 → TangentSpace I x) :
    metricDifference02CovIterateField (I := I) g₀ g₁ g₂ x v =
      metricDifference02CovIterate (I := I) g₀ g₁ g₂ x (v 0) (v 1) (v 2) (v 3) :=
  rfl

def metricDifference02MixedSection (g₁ g₂ : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun x : M => TensorRSSpace 0 2 I x)⟯ :=
  MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ (metricDifference02Field (I := I) g₁ g₂)

def metricDifference02CovMixedSection (g₀ g₁ g₂ : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 3 ℝ E, (fun x : M => TensorRSSpace 0 3 I x)⟯ :=
  MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ (metricDifference02CovField (I := I) g₀ g₁ g₂)

def metricDifference02CovIterateMixedSection (g₀ g₁ g₂ : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 4 ℝ E, (fun x : M => TensorRSSpace 0 4 I x)⟯ :=
  MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ (metricDifference02CovIterateField (I := I) g₀ g₁ g₂)

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Difference/TensorFields.lean ======
