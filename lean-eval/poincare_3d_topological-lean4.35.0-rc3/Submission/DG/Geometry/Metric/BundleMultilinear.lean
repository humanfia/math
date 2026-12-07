-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Multilinear/Bundle/Dual.lean, DifferentialGeometry/Geometry/Metric/BundlePullbackSmooth.lean, DifferentialGeometry/Geometry/Metric/BundleMultilinear.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Submission.DG.Tensor.Multilinear.PredualBasis
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Tensor.Multilinear.BundleComp
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Tensor.Multilinear.Bundle.Section
import Submission.DG.Bundle.Dual
import Submission.DG.Bundle.Equiv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Submission.DG.Bundle.Hom
import Submission.DG.Geometry.Metric.BundlePullback
import Submission.DG.Geometry.Metric.BundleHom
import Submission.DG.Bundle.Hom.Regularity
import Submission.DG.Tensor.Multilinear.BundleCurry

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Multilinear/Bundle/Dual.lean ======
section


open DifferentialGeometry.Tensor.Multilinear

noncomputable section

open Module

namespace ContinuousMultilinearMap

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

noncomputable def tensorOfDualLinearForms (r : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
  ContinuousMultilinearMap.compContinuousLinearMapLRight (E := fun _ : Fin r => F)
    (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin r) 𝕜)

variable {𝕜 F}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
@[simp]
theorem tensorOfDualLinearForms_apply (r : ℕ) (α : Fin r → (F →L[𝕜] 𝕜))
    (v : Fin r → F) :
    tensorOfDualLinearForms 𝕜 F r α v = ∏ i, α i (v i) := by
  simp [tensorOfDualLinearForms,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

variable (𝕜 F)

noncomputable def dualMultilinearLinearMap (r : ℕ) :
    ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) →L[𝕜] 𝕜) →ₗ[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 where
  toFun φ := φ.compContinuousMultilinearMap (tensorOfDualLinearForms 𝕜 F r)
  map_add' φ ψ := by
    ext α
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      add_apply, add_apply,
      Function.comp_apply]
  map_smul' c φ := by
    ext α
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      smul_apply, smul_apply,
      Function.comp_apply, RingHom.id_apply]

variable {𝕜 F}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
@[simp]
theorem dualMultilinearLinearMap_apply (r : ℕ)
    (φ : (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) →L[𝕜] 𝕜)
    (α : Fin r → (F →L[𝕜] 𝕜)) :
    dualMultilinearLinearMap 𝕜 F r φ α =
      φ ((tensorOfDualLinearForms 𝕜 F r) α) := rfl

variable (𝕜 F)

theorem basisElem_eq_tensorOfDualLinearForms {d : ℕ}
    (b : Module.Basis (Fin d) 𝕜 F) (r : ℕ) (σ : Fin r → Fin d) :
    continuousMultilinearMapBasisElem (𝕜 := 𝕜) (F := F) b r σ
      = tensorOfDualLinearForms 𝕜 F r
        (fun i => LinearMap.toContinuousLinearMap (b.coord (σ i))) := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorOfDualLinearForms_apply]
  simp [continuousMultilinearMapBasisElem,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]

private noncomputable def dualMultilinearInverse (r : ℕ)
    (Ψ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :
    haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
      continuousMultilinearMap_finiteDimensional r
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) →L[𝕜] 𝕜 :=
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  LinearMap.toContinuousLinearMap
    ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) (Module.finBasis 𝕜 F) r).constr 𝕜
      (fun σ => Ψ (fun i =>
        LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 F).coord (σ i)))))

variable {𝕜 F}

private theorem dualMultilinearInverse_basisElem (r : ℕ)
    (Ψ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (σ : Fin r → Fin (Module.finrank 𝕜 F)) :
    dualMultilinearInverse 𝕜 F r Ψ
        (continuousMultilinearMapBasisElem (𝕜 := 𝕜) (F := F) (Module.finBasis 𝕜 F) r σ) =
      Ψ (fun i =>
        LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 F).coord (σ i))) := by
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  let b := Module.finBasis 𝕜 F
  let bMLF := continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) b r
  have hb_eq : (bMLF σ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) =
      continuousMultilinearMapBasisElem b r σ :=
    congr_fun (Module.Basis.coe_mk
      (continuousMultilinearMap_basisElem_linearIndependent b r) _) σ
  change LinearMap.toContinuousLinearMap
      (bMLF.constr 𝕜 (fun σ => Ψ (fun i =>
        LinearMap.toContinuousLinearMap (b.coord (σ i)))))
      (continuousMultilinearMapBasisElem b r σ) = _
  rw [LinearMap.coe_toContinuousLinearMap', ← hb_eq, Basis.constr_basis]

variable (𝕜 F)

noncomputable def dualMultilinearInverseMap (r : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 →ₗ[𝕜]
    ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) →L[𝕜] 𝕜) where
  toFun := dualMultilinearInverse 𝕜 F r
  map_add' Ψ₁ Ψ₂ := by
    have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
      continuousMultilinearMap_finiteDimensional r
    apply ContinuousLinearMap.ext
    intro x
    let b := Module.finBasis 𝕜 F
    let bMLF := continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) b r
    have h_basis : ∀ σ,
        dualMultilinearInverse 𝕜 F r (Ψ₁ + Ψ₂) (bMLF σ) =
          (dualMultilinearInverse 𝕜 F r Ψ₁ + dualMultilinearInverse 𝕜 F r Ψ₂)
            (bMLF σ) := by
      intro σ
      have hb_eq : (bMLF σ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) =
          continuousMultilinearMapBasisElem b r σ :=
        congr_fun (Module.Basis.coe_mk
          (continuousMultilinearMap_basisElem_linearIndependent b r) _) σ
      rw [hb_eq, add_apply,
        dualMultilinearInverse_basisElem,
        dualMultilinearInverse_basisElem,
        dualMultilinearInverse_basisElem]
      rfl
    have hLHS : ∀ x, dualMultilinearInverse 𝕜 F r (Ψ₁ + Ψ₂) x =
        (dualMultilinearInverse 𝕜 F r Ψ₁ + dualMultilinearInverse 𝕜 F r Ψ₂) x := by
      have := bMLF.ext (f₁ := (dualMultilinearInverse 𝕜 F r (Ψ₁ + Ψ₂)).toLinearMap)
        (f₂ := ((dualMultilinearInverse 𝕜 F r Ψ₁ +
          dualMultilinearInverse 𝕜 F r Ψ₂).toLinearMap)) h_basis
      intro x
      exact congrFun (congrArg DFunLike.coe this) x
    exact hLHS x
  map_smul' c Ψ := by
    have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
      continuousMultilinearMap_finiteDimensional r
    apply ContinuousLinearMap.ext
    intro x
    let b := Module.finBasis 𝕜 F
    let bMLF := continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) b r
    have h_basis : ∀ σ,
        dualMultilinearInverse 𝕜 F r (c • Ψ) (bMLF σ) =
          (c • dualMultilinearInverse 𝕜 F r Ψ) (bMLF σ) := by
      intro σ
      have hb_eq : (bMLF σ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) =
          continuousMultilinearMapBasisElem b r σ :=
        congr_fun (Module.Basis.coe_mk
          (continuousMultilinearMap_basisElem_linearIndependent b r) _) σ
      rw [hb_eq, smul_apply,
        dualMultilinearInverse_basisElem,
        dualMultilinearInverse_basisElem]
      rfl
    have hLHS : ∀ x, dualMultilinearInverse 𝕜 F r (c • Ψ) x =
        (c • dualMultilinearInverse 𝕜 F r Ψ) x := by
      have := bMLF.ext (f₁ := (dualMultilinearInverse 𝕜 F r (c • Ψ)).toLinearMap)
        (f₂ := ((c • dualMultilinearInverse 𝕜 F r Ψ).toLinearMap)) h_basis
      intro x
      exact congrFun (congrArg DFunLike.coe this) x
    exact hLHS x

variable {𝕜 F}

theorem dualMultilinearInverseMap_basisElem (r : ℕ)
    (Ψ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (σ : Fin r → Fin (Module.finrank 𝕜 F)) :
    dualMultilinearInverseMap 𝕜 F r Ψ
        (continuousMultilinearMapBasisElem (𝕜 := 𝕜) (F := F) (Module.finBasis 𝕜 F) r σ) =
      Ψ (fun i =>
        LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 F).coord (σ i))) :=
  dualMultilinearInverse_basisElem r Ψ σ

variable (𝕜 F)

theorem dualMultilinearInverseMap_dualMultilinearLinearMap (r : ℕ) :
    (dualMultilinearInverseMap 𝕜 F r).comp (dualMultilinearLinearMap 𝕜 F r) =
      LinearMap.id := by
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  apply LinearMap.ext
  intro φ
  change ((dualMultilinearInverseMap 𝕜 F r) ((dualMultilinearLinearMap 𝕜 F r) φ) : _ →L[𝕜] _)
    = φ
  apply ContinuousLinearMap.ext
  intro x
  let b := Module.finBasis 𝕜 F
  let bMLF := continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) b r
  have h_basis : ∀ σ,
      ((dualMultilinearInverseMap 𝕜 F r) ((dualMultilinearLinearMap 𝕜 F r) φ) :
          _ →L[𝕜] _) (bMLF σ) = φ (bMLF σ) := by
    intro σ
    have hb_eq : (bMLF σ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) =
        continuousMultilinearMapBasisElem b r σ :=
      congr_fun (Module.Basis.coe_mk
        (continuousMultilinearMap_basisElem_linearIndependent b r) _) σ
    rw [hb_eq, dualMultilinearInverseMap_basisElem,
      show (dualMultilinearLinearMap 𝕜 F r φ) (fun i =>
          LinearMap.toContinuousLinearMap (b.coord (σ i))) =
        φ ((tensorOfDualLinearForms 𝕜 F r) (fun i =>
            LinearMap.toContinuousLinearMap (b.coord (σ i)))) from rfl,
      ← basisElem_eq_tensorOfDualLinearForms]
  have hAll : ∀ x, ((dualMultilinearInverseMap 𝕜 F r) ((dualMultilinearLinearMap 𝕜 F r) φ) :
        _ →L[𝕜] _) x = φ x := by
    have :=
      bMLF.ext (f₁ := ((dualMultilinearInverseMap 𝕜 F r) ((dualMultilinearLinearMap 𝕜 F r) φ)
          : _ →L[𝕜] _).toLinearMap)
        (f₂ := (φ : _ →L[𝕜] _).toLinearMap) h_basis
    intro y
    exact congrFun (congrArg DFunLike.coe this) y
  exact hAll x

theorem dualMultilinearLinearMap_dualMultilinearInverseMap (r : ℕ) :
    (dualMultilinearLinearMap 𝕜 F r).comp (dualMultilinearInverseMap 𝕜 F r) =
      LinearMap.id := by
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional r
  apply LinearMap.ext
  intro Ψ
  apply ContinuousMultilinearMap.ext
  intro α
  let b := Module.finBasis 𝕜 F
  have hα : ∀ i, α i = ∑ k, α i (b k) •
      LinearMap.toContinuousLinearMap (b.coord k) := fun i =>
    (cdual_sum_repr (𝕜 := 𝕜) (E := F) b (α i)).symm
  have hα_funext : α = (fun i => ∑ k, α i (b k) •
      LinearMap.toContinuousLinearMap (b.coord k)) := funext hα
  change ((dualMultilinearLinearMap 𝕜 F r) ((dualMultilinearInverseMap 𝕜 F r) Ψ)) α = Ψ α
  rw [dualMultilinearLinearMap_apply]
  change (dualMultilinearInverse 𝕜 F r Ψ : _ →L[𝕜] _)
      ((tensorOfDualLinearForms 𝕜 F r) α) = Ψ α
  change LinearMap.toContinuousLinearMap
      ((continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) b r).constr 𝕜
        (fun σ => Ψ (fun i => LinearMap.toContinuousLinearMap (b.coord (σ i)))))
      ((tensorOfDualLinearForms 𝕜 F r) α) = Ψ α
  rw [LinearMap.coe_toContinuousLinearMap',
    Basis.constr_apply_fintype]
  set bMLF := continuousMultilinearMapBasis (𝕜 := 𝕜) (F := F) b r
  have hcoord : ∀ σ, bMLF.equivFun ((tensorOfDualLinearForms 𝕜 F r) α) σ
      = ∏ i, α i (b (σ i)) := by
    intro σ
    rw [Basis.equivFun_apply, continuousMultilinearMap_basis_repr,
      tensorOfDualLinearForms_apply]
  simp_rw [hcoord]
  conv_rhs => rw [hα_funext, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (fun i => α i (b (σ i)) •
        LinearMap.toContinuousLinearMap (b.coord (σ i))) =
      (fun i => (α i (b (σ i))) •
        (fun j => LinearMap.toContinuousLinearMap (b.coord (σ j))) i) from rfl,
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

noncomputable def dualMultilinearEquivMultilinearOfDual (r : ℕ) :
    ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜) →L[𝕜] 𝕜) ≃ₗ[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜 :=
  LinearEquiv.ofLinearMap
    (dualMultilinearLinearMap 𝕜 F r)
    (dualMultilinearInverseMap 𝕜 F r)
    (dualMultilinearLinearMap_dualMultilinearInverseMap 𝕜 F r)
    (dualMultilinearInverseMap_dualMultilinearLinearMap 𝕜 F r)

end ContinuousMultilinearMap

open Bundle

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]

noncomputable def dualMultilinearLinearEquivAt (r : ℕ) (x : B) :
    ((ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) →L[𝕜] 𝕜) ≃ₗ[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r => (E x →L[𝕜] 𝕜)) 𝕜 :=
  haveI : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 (E x) r

theorem dualMultilinearLinearEquivAt_apply (r : ℕ) (x : B)
    (φ : (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜) →L[𝕜] 𝕜)
    (α : Fin r → (E x →L[𝕜] 𝕜)) :
    dualMultilinearLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x φ α =
      φ ((ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (E x) r) α) := rfl

end Bundle.continuousMultilinearMap


open Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {r : ℕ}

noncomputable instance dualBundleTopology (r : ℕ) :
    TopologicalSpace (TotalSpace
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    𝕜
    (fun _ : B => 𝕜)

noncomputable instance dualBundleFiberBundle (r : ℕ) :
    @FiberBundle B
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
      _ (by infer_instance : TopologicalSpace _)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)
      (dualBundleTopology r) _ :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    𝕜
    (fun _ : B => 𝕜)

noncomputable instance dualBundleVectorBundle (r : ℕ) :
    @VectorBundle 𝕜 B
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)
      _
      (fun x => by infer_instance) (fun x => by infer_instance)
      inferInstance inferInstance _
      (dualBundleTopology r) _
      (dualBundleFiberBundle r) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    𝕜
    (fun _ : B => 𝕜)

section smooth

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB]
variable (IB : ModelWithCorners 𝕜 EB HB)
variable [ChartedSpace HB B]
variable (n : WithTop ℕ∞)
variable [ContMDiffVectorBundle n F E IB]

noncomputable instance dualBundleSmoothVectorBundle (r : ℕ) :
    @ContMDiffVectorBundle n 𝕜 B
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)
      _ EB _ _ HB _ IB _ _ _ _ _ _
      (dualBundleTopology r) _
      (dualBundleFiberBundle r)
      (dualBundleVectorBundle r) :=
  ContMDiffVectorBundle.continuousLinearMap

end smooth

private theorem dualBundleFiber_type_eq (r : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) =
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜 →L[𝕜] 𝕜) := by
  unfold Bundle.continuousMultilinearMap
  congr 1
  exact topology_eq (𝕜 := 𝕜) (F := F) (E := E) _ x

private def dualBundleFiber_normedInstances (r : ℕ) (x : B) :
    Σ' (ng : NormedAddCommGroup
          (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)),
      @NormedSpace 𝕜
        (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)
        _ ng.toSeminormedAddCommGroup :=
  (dualBundleFiber_type_eq (𝕜 := 𝕜) (F := F) (E := E) r x) ▸ ⟨inferInstance, inferInstance⟩

instance dualBundleFiberInstNormedAddCommGroup (r : ℕ) (x : B) :
    NormedAddCommGroup (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) :=
  (dualBundleFiber_normedInstances (𝕜 := 𝕜) (F := F) (E := E) r x).1

instance dualBundleFiberInstNormedSpace (r : ℕ) (x : B) :
    NormedSpace 𝕜 (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) :=
  (dualBundleFiber_normedInstances (𝕜 := 𝕜) (F := F) (E := E) r x).2

instance dualBundleFiber_instContinuousSMul (r : ℕ) (x : B) :
    ContinuousSMul 𝕜 (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) :=
  inferInstanceAs (ContinuousSMul 𝕜
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜))

def dualBundleContinuousLinearEquivAt (r : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) ≃L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) :=
  (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x).arrowCongr
    (ContinuousLinearEquiv.refl 𝕜 𝕜)

theorem dualBundle_triv_symmL_eq_comp (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (ζ : F →L[𝕜] 𝕜) (v : E x) :
    ((trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x₀).symmL 𝕜 x ζ) v =
      ζ ((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x v) := by
  set e := trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x₀ with he_def
  have hbase : x ∈ e.baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, by simp [trivializationAt, FiberBundle.trivializationAt']⟩
  have hsymmL : (e.symmL 𝕜 x ζ : Bundle.dual 𝕜 E x) = e.symm x ζ := by
    exact Trivialization.symmL_apply e hbase ζ
  rw [hsymmL]
  have h_rt : (e ⟨x, e.symm x ζ⟩ : B × _) = (x, ζ) := e.apply_mk_symm hbase ζ
  have h_snd : (e ⟨x, e.symm x ζ⟩ : B × _).2 = ζ := congrArg Prod.snd h_rt
  have hxTriv : x ∈ (trivializationAt 𝕜 (fun _ : B => 𝕜) x₀).baseSet := by
    change x ∈ Set.univ; trivial
  have h_fwd : (e ⟨x, e.symm x ζ⟩).2
      ((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x v) =
    ((Trivialization.continuousLinearEquivAt 𝕜 (trivializationAt 𝕜 (Trivial B 𝕜) x₀) x hxTriv)
      ((e.symm x ζ)
        ((Trivialization.continuousLinearEquivAt 𝕜 (trivializationAt F E x₀) x hx).symm
          ((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x v)))) := by
    rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates_eq hx hxTriv]
    rfl
  rw [h_snd] at h_fwd
  have h_triv : ∀ (z : 𝕜),
      ((Trivialization.continuousLinearEquivAt 𝕜 (trivializationAt 𝕜 (Trivial B 𝕜) x₀) x hxTriv
        : 𝕜 →L[𝕜] 𝕜) : 𝕜 → 𝕜) z = z := by intro z; rfl
  conv at h_fwd => rhs; rw [show (Trivialization.continuousLinearEquivAt 𝕜
    (trivializationAt 𝕜 (Trivial B 𝕜) x₀) x hxTriv) _ = _ from h_triv _]
  conv_lhs => rw [show v = ((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx).symm
    ((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x v) from
    by
      rw [← (trivializationAt F E x₀).coe_continuousLinearEquivAt_eq' hx]
      exact (((trivializationAt F E x₀).continuousLinearEquivAt 𝕜 x hx).symm_apply_apply v).symm]
  exact h_fwd.symm

end Bundle.continuousMultilinearMap




namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

local notation "MLF" => fun r => ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜

local notation "MLF_dual" => fun r =>
  ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem tensorOfDualLinearForms_compContinuousLinearMap_naturality
    {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (r : ℕ) (L : G →L[𝕜] F)
    (β : Fin r → (F →L[𝕜] 𝕜)) :
    (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r β).compContinuousLinearMap
        (fun _ : Fin r => L) =
      ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 G r (fun i => (β i).comp L) := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.tensorOfDualLinearForms_apply,
      ContinuousMultilinearMap.tensorOfDualLinearForms_apply]
  rfl

variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

noncomputable def dualLiftFiber (r : ℕ) (x : B)
    (a : Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) :
    Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜 :=
  (dualBundleContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x).symm
    ((ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).symm
      (continuousLinearEquivAt (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x a))

theorem dualLiftFiber_apply (r : ℕ) (x : B)
    (a : Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x) :
    dualLiftFiber (F := F) r x a T =
      (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).symm
        (continuousLinearEquivAt (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x a)
        (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x T) := by
  rfl

noncomputable def dualUnliftFiber (r : ℕ) (x : B)
    (ψ : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) :
    Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x :=
  (continuousLinearEquivAt (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x).symm
    ((ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r)
      (dualBundleContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x ψ))

end Bundle.continuousMultilinearMap

abbrev DualBundleSection
    (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (n : WithTop ℕ∞) (r : ℕ) :=
  @ContMDiffSection 𝕜 _ EB _ _ HB _ IB B _ _
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
    _ _ n
    (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)
    (Bundle.continuousMultilinearMap.dualBundleTopology r)
    (fun _ => inferInstance)
    (Bundle.continuousMultilinearMap.dualBundleFiberBundle r)

namespace DifferentialGeometry.MultilinearSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]
variable {r : ℕ}

local instance dualMultilinearInstNormedAddCommGroup :
    NormedAddCommGroup (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
  inferInstance

local instance dualMultilinearInstNormedSpace :
    NormedSpace 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
  inferInstance

local instance dualOfMultilinearInstNormedAddCommGroup :
    NormedAddCommGroup (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) :=
  inferInstance

local instance dualOfMultilinearInstNormedSpace :
    NormedSpace 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) :=
  inferInstance

noncomputable def Bundle.continuousMultilinearMap.modelDualLiftCLM (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (r : ℕ) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) →L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) :=
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) := inferInstance
  letI : NormedSpace 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) := inferInstance
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := inferInstance
  letI : NormedSpace 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := inferInstance
  haveI : FiniteDimensional 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
    continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) r
  LinearMap.toContinuousLinearMap
    (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual
      (𝕜 := 𝕜) (F := F) r).symm.toLinearMap

theorem dualLiftFiber_triv_eq {r : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (a : Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) x₀
        ⟨x, Bundle.continuousMultilinearMap.dualLiftFiber (F := F) r x a⟩).2 =
    Bundle.continuousMultilinearMap.modelDualLiftCLM 𝕜 F r
      ((trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) x₀
        ⟨x, a⟩).2) := by
  have : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  apply (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual
    (𝕜 := 𝕜) (F := F) r).injective
  rw [show (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual (𝕜 := 𝕜) (F := F) r)
        ((Bundle.continuousMultilinearMap.modelDualLiftCLM 𝕜 F r) _) = _ from
      (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual
        (𝕜 := 𝕜) (F := F) r).apply_symm_apply _]
  apply ContinuousMultilinearMap.ext
  intro β
  change (ContinuousMultilinearMap.dualMultilinearLinearMap 𝕜 F r
    (_ : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)) β = _
  rw [ContinuousMultilinearMap.dualMultilinearLinearMap_apply]
  rw [hom_trivializationAt_apply]
  have hxTriv : x ∈ (trivializationAt 𝕜 (fun _ : B => 𝕜) x₀).baseSet := by
    change x ∈ Set.univ; trivial
  have hxMlb : x ∈ (trivializationAt
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x) x₀).baseSet := hx
  rw [ContinuousLinearMap.inCoordinates_eq hxMlb hxTriv]
  change ((Trivialization.continuousLinearEquivAt 𝕜
      (trivializationAt 𝕜 (Trivial B 𝕜) x₀) x hxTriv : 𝕜 →L[𝕜] 𝕜).comp
    ((Bundle.continuousMultilinearMap.dualLiftFiber (F := F) r x a).comp
      ((Trivialization.continuousLinearEquivAt 𝕜
        (trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 r F E) x₀) x hxMlb).symm : _ →L[𝕜] _)))
    (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r β) =
    (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) x₀
      ⟨x, a⟩).2 β
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h_cle_triv : ∀ (z : 𝕜),
      ((Trivialization.continuousLinearEquivAt 𝕜
        (trivializationAt 𝕜 (Trivial B 𝕜) x₀) x hxTriv : 𝕜 →L[𝕜] 𝕜) : 𝕜 → 𝕜) z = z := by
    intro z; rfl
  rw [h_cle_triv]
  rw [Trivialization.symm_continuousLinearEquivAt_eq']
  change (Bundle.continuousMultilinearMap.dualLiftFiber (F := F) r x a)
    ((trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 r F E) x₀).symmL 𝕜 x
      (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r β)) = _
  rw [Bundle.continuousMultilinearMap.triv_symmL_eq_compContinuousLinearMap x₀ x hx]
  rw [Bundle.continuousMultilinearMap.dualLiftFiber_apply]
  conv_lhs =>
    rw [show Bundle.continuousMultilinearMap.continuousLinearEquivAt
          (𝕜 := 𝕜) (F := F) (E := E) r x
          (((ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r) β).compContinuousLinearMap
            (fun _ => (trivializationAt F E x₀).continuousLinearMapAt 𝕜 x)) =
        ((ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r) β).compContinuousLinearMap
          (fun _ => ((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x).comp
            ((trivializationAt F E x).symmL 𝕜 x)) from rfl]
  rw [Bundle.continuousMultilinearMap.tensorOfDualLinearForms_compContinuousLinearMap_naturality]
  show (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).symm
    (Bundle.continuousMultilinearMap.continuousLinearEquivAt
      (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x a)
    (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r
      (fun i => (β i).comp (((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x).comp
        ((trivializationAt F E x).symmL 𝕜 x)))) = _
  have h_rt : ∀ (m : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
      (γ : Fin r → (F →L[𝕜] 𝕜)),
      (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).symm m
        (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F r γ) = m γ := by
    intro m γ
    have := (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).apply_symm_apply
      m
    have h2 := congr_fun (congr_arg DFunLike.coe this) γ
    exact h2
  rw [h_rt]
  change (Bundle.continuousMultilinearMap.continuousLinearEquivAt
      (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x a)
    (fun i => (β i).comp (((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x).comp
      ((trivializationAt F E x).symmL 𝕜 x))) = _
  change a (fun i => (trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x).symmL 𝕜 x
    ((β i).comp (((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x).comp
      ((trivializationAt F E x).symmL 𝕜 x)))) = _
  change a (fun i => (trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x).symmL 𝕜 x
    ((β i).comp (((trivializationAt F E x₀).continuousLinearMapAt 𝕜 x).comp
      ((trivializationAt F E x).symmL 𝕜 x)))) =
    a (fun i => (trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x₀).symmL 𝕜 x (β i))
  congr 1
  funext i
  apply ContinuousLinearMap.ext
  intro v
  rw [Bundle.continuousMultilinearMap.dualBundle_triv_symmL_eq_comp x₀ x hx,
    Bundle.continuousMultilinearMap.dualBundle_triv_symmL_eq_comp x x
      (mem_baseSet_trivializationAt F E x)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [(trivializationAt F E x).symmL_continuousLinearMapAt
    (mem_baseSet_trivializationAt F E x)]

noncomputable def Bundle.continuousMultilinearMap.modelDualUnliftCLM (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (r : ℕ) :
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) →L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) := inferInstance
  letI : NormedSpace 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) := inferInstance
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := inferInstance
  letI : NormedSpace 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := inferInstance
  haveI : FiniteDimensional 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := by
    have : FiniteDimensional 𝕜
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) :=
      continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) r
    exact (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual
      (𝕜 := 𝕜) (F := F) r).symm.finiteDimensional
  LinearMap.toContinuousLinearMap
    (ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual
      (𝕜 := 𝕜) (F := F) r).toLinearMap

theorem dualUnliftFiber_triv_eq {r : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (ψ : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) :
    (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) x₀
        ⟨x, Bundle.continuousMultilinearMap.dualUnliftFiber (F := F) r x ψ⟩).2 =
    Bundle.continuousMultilinearMap.modelDualUnliftCLM 𝕜 F r
      ((trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) x₀
        ⟨x, ψ⟩).2) := by
  have h_rt_fiber : Bundle.continuousMultilinearMap.dualLiftFiber (F := F) r x
      (Bundle.continuousMultilinearMap.dualUnliftFiber (F := F) r x ψ) = ψ := by
    change (Bundle.continuousMultilinearMap.dualBundleContinuousLinearEquivAt
          (𝕜 := 𝕜) (F := F) (E := E) r x).symm
        ((ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).symm
          ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
              (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x)
            ((Bundle.continuousMultilinearMap.continuousLinearEquivAt
                (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) r x).symm
              ((ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r)
                ((Bundle.continuousMultilinearMap.dualBundleContinuousLinearEquivAt
                    (𝕜 := 𝕜) (F := F) (E := E) r x) ψ))))) = ψ
    simp only [ContinuousLinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have h_triv := dualLiftFiber_triv_eq x₀ x hx
    (Bundle.continuousMultilinearMap.dualUnliftFiber (F := F) r x ψ)
  rw [h_rt_fiber] at h_triv
  set triv_mlbdual := (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) x₀
    ⟨x, Bundle.continuousMultilinearMap.dualUnliftFiber (F := F) r x ψ⟩).2
  rw [h_triv]
  exact ((ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual
    (𝕜 := 𝕜) (F := F) r).apply_symm_apply triv_mlbdual).symm

end DifferentialGeometry.MultilinearSection

section BundleEquiv

open DifferentialGeometry.MultilinearSection

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {n : WithTop ℕ∞} [ContMDiffVectorBundle n F E IB]
variable {r : ℕ}

local instance : NormedAddCommGroup
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) := inferInstance
local instance : NormedSpace 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) := inferInstance
local instance : NormedAddCommGroup
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := inferInstance
local instance : NormedSpace 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) := inferInstance

noncomputable def dualMultilinearFiberwiseEquiv (r : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) ≃ₗ[𝕜]
    Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x :=
  (dualBundleContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x).toLinearEquiv.trans
    ((ContinuousMultilinearMap.dualMultilinearEquivMultilinearOfDual 𝕜 F r).trans
      (continuousLinearEquivAt (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜)
        (E := Bundle.dual 𝕜 E) r x).symm.toLinearEquiv)

omit [ChartedSpace HB B] [ContMDiffVectorBundle n F E IB] in
theorem dualMultilinearFiberwiseEquiv_apply (k : ℕ) (x : B)
    (φ : Bundle.continuousMultilinearMap 𝕜 k F E x →L[𝕜] 𝕜)
    (α : Fin k → E x →L[𝕜] 𝕜) :
    dualMultilinearFiberwiseEquiv (F := F) (E := E) k x φ α =
      φ (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (E x) k α) := by
  change φ ((continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) k x).symm
    (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 F k
      (fun i => (trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x).continuousLinearMapAt
        𝕜 x (α i)))) = _
  congr 1
  apply ContinuousMultilinearMap.ext
  intro v
  change (∏ i, (trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x).continuousLinearMapAt
    𝕜 x (α i) ((trivializationAt F E x).continuousLinearMapAt 𝕜 x (v i))) = ∏ i, α i (v i)
  apply Finset.prod_congr rfl
  intro i _
  have h := dualBundle_triv_symmL_eq_comp (𝕜 := 𝕜) (F := F) (E := E) x x
    (mem_baseSet_trivializationAt F E x)
    ((trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x).continuousLinearMapAt 𝕜 x (α i)) (v i)
  have hcancel := (trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x).symmₗ_linearMapAt
    (R := 𝕜) (mem_baseSet_trivializationAt (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) (α i)
  exact h.symm.trans (congrArg (fun a : E x →L[𝕜] 𝕜 => a (v i)) hcancel)

omit [ChartedSpace HB B] [ContMDiffVectorBundle n F E IB] in
theorem dualMultilinearFiberwiseEquiv_symm_apply_tensorOfDualLinearForms (k : ℕ) (x : B)
    (T : Bundle.continuousMultilinearMap 𝕜 k (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x)
    (α : Fin k → E x →L[𝕜] 𝕜) :
    (dualMultilinearFiberwiseEquiv (F := F) (E := E) k x).symm T
        (ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (E x) k α) = T α := by
  rw [← dualMultilinearFiberwiseEquiv_apply,
    LinearEquiv.apply_symm_apply]

omit [ContMDiffVectorBundle n F E IB] in
theorem dualMultilinearFiberwiseEquiv_smooth (r : ℕ)
    [hE : ContMDiffVectorBundle n F E IB] :
    ContMDiff
      (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜))
      (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜))
      n
      (fun p : TotalSpace
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) =>
        (⟨p.1, dualMultilinearFiberwiseEquiv (𝕜 := 𝕜) (F := F) (E := E) r p.1 p.2⟩ :
          TotalSpace
            (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 r
              (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x))) := by
  let _ := hE
  let := dualBundleSmoothVectorBundle (𝕜 := 𝕜) (B := B) (F := F) (E := E) IB n r
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiff_proj
      (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)).contMDiffAt
  · have h_fiber : ContMDiffAt
        (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜))
        𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜) n
        (fun p => (trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜) p₀.proj p).2)
        p₀ :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine ((contMDiffAt_const
      (c := Bundle.continuousMultilinearMap.modelDualUnliftCLM 𝕜 F r)).clm_apply
        h_fiber).congr_of_eventuallyEq ?_
    filter_upwards [
      ((trivializationAt F E p₀.proj).open_baseSet.preimage
        (FiberBundle.continuous_proj _ _)).mem_nhds
        (mem_baseSet_trivializationAt F E p₀.proj)
    ] with p hp
    exact dualUnliftFiber_triv_eq p₀.proj p.proj hp p.snd

omit [ContMDiffVectorBundle n F E IB] in
theorem dualMultilinearFiberwiseEquiv_symm_smooth (r : ℕ)
    [hE : ContMDiffVectorBundle n F E IB] :
    ContMDiff
      (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜))
      (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜))
      n
      (fun q : TotalSpace
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r
            (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) =>
        (⟨q.1, (dualMultilinearFiberwiseEquiv (𝕜 := 𝕜) (F := F) (E := E) r q.1).symm q.2⟩ :
          TotalSpace
            (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
            (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜))) := by
  let _ := hE
  have : ContMDiffVectorBundle n (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) IB :=
    ContMDiffVectorBundle.continuousLinearMap
  have : ContMDiffVectorBundle n
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E)) IB :=
    SmoothVectorBundle.continuousMultilinearMap
      (𝕜 := 𝕜) (F := F →L[𝕜] 𝕜) (E := Bundle.dual 𝕜 E) (IB := IB) (s := r) n
  intro q₀
  refine contMDiffAt_totalSpace.mpr ⟨?_, ?_⟩
  · exact (contMDiff_proj
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
        (Bundle.dual 𝕜 E) x)).contMDiffAt
  · have h_fiber : ContMDiffAt
        (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜))
        𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜) n
        (fun q => (trivializationAt
          (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
          (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜)
            (Bundle.dual 𝕜 E) x) q₀.proj q).2) q₀ :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine ((contMDiffAt_const
      (c := Bundle.continuousMultilinearMap.modelDualLiftCLM 𝕜 F r)).clm_apply
        h_fiber).congr_of_eventuallyEq ?_
    filter_upwards [
      ((trivializationAt F E q₀.proj).open_baseSet.preimage
        (FiberBundle.continuous_proj _ _)).mem_nhds
        (mem_baseSet_trivializationAt F E q₀.proj)
    ] with q hq
    exact dualLiftFiber_triv_eq q₀.proj q.proj hq q.snd

end Bundle.continuousMultilinearMap

noncomputable def dualBundleMultilinearOfDualEquiv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB]
    {IB : ModelWithCorners 𝕜 EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    {n : WithTop ℕ∞} [ContMDiffVectorBundle n F E IB]
    (r : ℕ) :
    ContMDiffVectorBundleEquiv 𝕜 IB n
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜] 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜] 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F →L[𝕜] 𝕜) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 r (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 E) x) :=
  ContMDiffVectorBundleEquiv.ofFiberwiseLinearEquiv
    (fun x => Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv r x)
    (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv_smooth r)
    (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv_symm_smooth r)

end BundleEquiv

namespace DifferentialGeometry.MultilinearSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

noncomputable def fromDualBundleSection {r : ℕ}
    (ψ : DualBundleSection 𝕜 F IB E n r) :
    MultilinearSection 𝕜 (F →L[𝕜] 𝕜) IB (Bundle.dual 𝕜 E) n r :=
  ⟨fun x => Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv r x (ψ x),
   (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv_smooth r |>.comp
     ψ.contMDiff).congr fun _ => rfl⟩

noncomputable def toDualBundleSection {r : ℕ}
    (α : MultilinearSection 𝕜 (F →L[𝕜] 𝕜) IB (Bundle.dual 𝕜 E) n r) :
    DualBundleSection 𝕜 F IB E n r :=
  ⟨fun x => (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv r x).symm (α x),
   (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv_symm_smooth r |>.comp
     α.contMDiff).congr fun _ => rfl⟩

@[simp]
theorem toDualBundleSection_fromDualBundleSection {r : ℕ}
    (ψ : DualBundleSection 𝕜 F IB E n r) :
    toDualBundleSection n (fromDualBundleSection n ψ) = ψ := by
  apply ContMDiffSection.ext; intro x
  exact (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv r x).symm_apply_apply (ψ x)

@[simp]
theorem fromDualBundleSection_toDualBundleSection {r : ℕ}
    (α : MultilinearSection 𝕜 (F →L[𝕜] 𝕜) IB (Bundle.dual 𝕜 E) n r) :
    fromDualBundleSection n (toDualBundleSection n α) = α := by
  apply ContMDiffSection.ext; intro x
  exact (Bundle.continuousMultilinearMap.dualMultilinearFiberwiseEquiv r x).apply_symm_apply (α x)

theorem fromDualBundleSection_add {r : ℕ}
    (ψ₁ ψ₂ : DualBundleSection 𝕜 F IB E n r) (x : B) :
    (fromDualBundleSection n (ψ₁ + ψ₂)).1 x =
    (fromDualBundleSection n ψ₁).1 x + (fromDualBundleSection n ψ₂).1 x :=
  map_add _ (ψ₁ x) (ψ₂ x)

theorem fromDualBundleSection_smul {r : ℕ}
    (c : 𝕜) (ψ : DualBundleSection 𝕜 F IB E n r) (x : B) :
    (fromDualBundleSection n (c • ψ)).1 x =
    c • (fromDualBundleSection n ψ).1 x :=
  map_smul _ c (ψ x)

theorem toDualBundleSection_add {r : ℕ}
    (α β : MultilinearSection 𝕜 (F →L[𝕜] 𝕜) IB (Bundle.dual 𝕜 E) n r) (x : B) :
    (toDualBundleSection n (α + β)).1 x =
    (toDualBundleSection n α).1 x + (toDualBundleSection n β).1 x :=
  map_add _ (α x) (β x)

theorem toDualBundleSection_smulByFun {r : ℕ}
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (α : MultilinearSection 𝕜 (F →L[𝕜] 𝕜) IB (Bundle.dual 𝕜 E) n r) (x : B) :
    (toDualBundleSection n (MultilinearSection.smulByFun n φ hφ α)).1 x =
    φ x • (toDualBundleSection n α).1 x :=
  map_smul _ (φ x) (α x)

end DifferentialGeometry.MultilinearSection

end

section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

private theorem contMDiff_mkPiAlgebra_bundle (k : ℕ) (n : WithTop ℕ∞) :
    ContMDiff I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => 𝕜) 𝕜)) n
      (fun y => (⟨y, ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin k) 𝕜⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => 𝕜) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k 𝕜 (Bundle.Trivial M 𝕜)))) := by
  intro x
  have hT : ContMDiffAt I
      (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => 𝕜) 𝕜)) n
      (fun y => (⟨y, ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin k) 𝕜⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => 𝕜) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k 𝕜 (Bundle.Trivial M 𝕜)))) x := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have heq : (fun y => (trivializationAt
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => 𝕜) 𝕜)
        (Bundle.continuousMultilinearMap 𝕜 k 𝕜 (Bundle.Trivial M 𝕜)) x
          (⟨y, ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin k) 𝕜⟩ : TotalSpace
            (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => 𝕜) 𝕜)
            (Bundle.continuousMultilinearMap 𝕜 k 𝕜 (Bundle.Trivial M 𝕜)))).2) =
        (fun _ => ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin k) 𝕜) := by
      funext y
      apply ContinuousMultilinearMap.ext
      intro v
      change (ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin k) 𝕜)
        (fun i => (trivializationAt 𝕜 (Bundle.Trivial M 𝕜) x).symmL 𝕜 y (v i)) = _
      congr 1
      funext i
      rw [Bundle.Trivialization.symmL_apply _ (by simp)]
      simp
    rw [heq]
    exact contMDiffAt_const
  exact hT


theorem ContMDiffWithinAt.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {n : WithTop ℕ∞} {s : Set M} {x : M}
    (hα : ∀ i, ContMDiffWithinAt I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) n
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V))) s x) :
    ContMDiffWithinAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)) n
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) s x := by
  exact (contMDiff_mkPiAlgebra_bundle (I := I) k n).contMDiffAt.contMDiffWithinAt
    |>.multilinear_bundle_comp hα

theorem ContMDiffAt.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {n : WithTop ℕ∞} {x : M}
    (hα : ∀ i, ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) n
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V))) x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)) n
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) x := by
  exact (contMDiff_mkPiAlgebra_bundle (I := I) k n).contMDiffAt.multilinear_bundle_comp hα

theorem ContMDiffOn.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {n : WithTop ℕ∞} {s : Set M}
    (hα : ∀ i, ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) n
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V))) s) :
    ContMDiffOn I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)) n
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) s := by
  exact (contMDiff_mkPiAlgebra_bundle (I := I) k n).contMDiffOn.multilinear_bundle_comp hα

theorem ContMDiff.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {n : WithTop ℕ∞}
    (hα : ∀ i, ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) n
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V)))) :
    ContMDiff I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)) n
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) := by
  exact (contMDiff_mkPiAlgebra_bundle (I := I) k n).multilinear_bundle_comp hα

theorem MDifferentiableWithinAt.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {s : Set M} {x : M}
    (hα : ∀ i, MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V))) s x) :
    MDifferentiableWithinAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜))
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) s x := by
  have h := (contMDiff_mkPiAlgebra_bundle (I := I) (M := M) k 1).mdifferentiable one_ne_zero
  exact h.mdifferentiableAt.mdifferentiableWithinAt.multilinear_bundle_comp hα

theorem MDifferentiableAt.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {x : M}
    (hα : ∀ i, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V))) x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜))
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) x := by
  have h := (contMDiff_mkPiAlgebra_bundle (I := I) (M := M) k 1).mdifferentiable one_ne_zero
  exact h.mdifferentiableAt.multilinear_bundle_comp hα

theorem MDifferentiableOn.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜) {s : Set M}
    (hα : ∀ i, MDifferentiableOn I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V))) s) :
    MDifferentiableOn I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜))
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) s := by
  have h := (contMDiff_mkPiAlgebra_bundle (I := I) (M := M) k 1).mdifferentiable one_ne_zero
  exact h.mdifferentiableOn.multilinear_bundle_comp hα

theorem MDifferentiable.tensorOfDualLinearForms_bundle (k : ℕ)
    (α : Fin k → ∀ x, V x →L[𝕜] 𝕜)
    (hα : ∀ i, MDifferentiable I (I.prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (fun y => (⟨y, α i y⟩ : TotalSpace (F →L[𝕜] 𝕜) (Bundle.dual 𝕜 V)))) :
    MDifferentiable I (I.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜))
      (fun y => (⟨y, ContinuousMultilinearMap.tensorOfDualLinearForms 𝕜 (V y) k (fun i => α i y)⟩ :
        TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : Fin k => F) 𝕜)
          (Bundle.continuousMultilinearMap 𝕜 k F V))) := by
  exact ((contMDiff_mkPiAlgebra_bundle (I := I) k 1).mdifferentiable one_ne_zero).multilinear_bundle_comp hα

end
end
-- ====== end DifferentialGeometry/Tensor/Multilinear/Bundle/Dual.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/BundlePullbackSmooth.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {FV FW : Type*} [NormedAddCommGroup FV] [NormedSpace ℝ FV]
  [NormedAddCommGroup FW] [NormedSpace ℝ FW]
  {V W : B → Type*} [TopologicalSpace (TotalSpace FV V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle FV V] [VectorBundle ℝ FV V]
  [TopologicalSpace (TotalSpace FW W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle FW W] [VectorBundle ℝ FW W]
  {n : ℕ∞ω}

def pullbackFiberwiseContinuousLinearEquiv
    (g : ContMDiffRiemannianMetric I n FW W) (e : ∀ x, V x ≃L[ℝ] W x)
    (he : ContMDiff I (I.prod 𝓘(ℝ, FV →L[ℝ] FW)) n
      (fun x => (⟨x, (e x).toContinuousLinearMap⟩ :
        TotalSpace (FV →L[ℝ] FW) (fun x => V x →L[ℝ] W x)))) :
    ContMDiffRiemannianMetric I n FV V where
  inner := (g.toRiemannianMetric.pullback id e).inner
  symm := (g.toRiemannianMetric.pullback id e).symm
  pos := (g.toRiemannianMetric.pullback id e).pos
  isVonNBounded := (g.toRiemannianMetric.pullback id e).isVonNBounded
  contMDiff := by
    let : RiemannianBundle W := ⟨g.toRiemannianMetric⟩
    let : RiemannianBundle V := ⟨g.toRiemannianMetric.pullback id e⟩
    have h := g.contMDiff.clm_bundle_bilinearComp he he
    exact h.congr fun x => by
      apply TotalSpace.mk_inj.mpr
      ext v w
      rfl

@[simp]
theorem pullbackFiberwiseContinuousLinearEquiv_inner
    (g : ContMDiffRiemannianMetric I n FW W) (e : ∀ x, V x ≃L[ℝ] W x)
    (he : ContMDiff I (I.prod 𝓘(ℝ, FV →L[ℝ] FW)) n
      (fun x => (⟨x, (e x).toContinuousLinearMap⟩ :
        TotalSpace (FV →L[ℝ] FW) (fun x => V x →L[ℝ] W x))))
    (x : B) (v w : V x) :
    (g.pullbackFiberwiseContinuousLinearEquiv e he).inner x v w =
      g.inner x (e x v) (e x w) := rfl

@[simp]
theorem pullbackFiberwiseContinuousLinearEquiv_toRiemannianMetric
    (g : ContMDiffRiemannianMetric I n FW W) (e : ∀ x, V x ≃L[ℝ] W x)
    (he : ContMDiff I (I.prod 𝓘(ℝ, FV →L[ℝ] FW)) n
      (fun x => (⟨x, (e x).toContinuousLinearMap⟩ :
        TotalSpace (FV →L[ℝ] FW) (fun x => V x →L[ℝ] W x)))) :
    (g.pullbackFiberwiseContinuousLinearEquiv e he).toRiemannianMetric =
      g.toRiemannianMetric.pullback id e := by
  apply RiemannianMetric.ext
  intro x v w
  rfl

end Bundle.ContMDiffRiemannianMetric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/BundlePullbackSmooth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/BundleMultilinear.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Bundle

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

def multilinearRiemannianMetric : (k : ℕ) →
    RiemannianMetric (Bundle.continuousMultilinearMap ℝ k F V)
  | 0 => (RiemannianMetric.ofInnerProductSpace (fun _ : B => ℝ)).pullback id
      (fun x => Bundle.continuousMultilinearMap.curryFin0Equiv (F := F) (E := V) x)
  | k + 1 => by
    let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) :=
      ⟨multilinearRiemannianMetric k⟩
    let tensorNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousMultilinearMap ℝ k F V) x
    let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => (tensorNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ k F V) x
    exact (homRiemannianMetric V (Bundle.continuousMultilinearMap ℝ k F V)).pullback id
      (fun x => Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x)

@[simp]
theorem multilinearRiemannianMetric_inner_zero (x : B)
    (T S : Bundle.continuousMultilinearMap ℝ 0 F V x) :
    (multilinearRiemannianMetric (F := F) V 0).inner x T S = T Fin.elim0 * S Fin.elim0 := by
  change inner ℝ (Bundle.continuousMultilinearMap.curryFin0Equiv (F := F) (E := V) x T)
    (Bundle.continuousMultilinearMap.curryFin0Equiv (F := F) (E := V) x S) = _
  simp only [Bundle.continuousMultilinearMap.curryFin0Equiv_apply, Real.inner_apply]

theorem multilinearRiemannianMetric_inner_succ_eq_sum {ι : Type*} [Fintype ι]
    (k : ℕ) (x : B) (b : OrthonormalBasis ι ℝ (V x))
    (T S : Bundle.continuousMultilinearMap ℝ (k + 1) F V x) :
    (multilinearRiemannianMetric (F := F) V (k + 1)).inner x T S =
      ∑ i, (multilinearRiemannianMetric (F := F) V k).inner x
        (Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x T (b i))
        (Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x S (b i)) := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) :=
    ⟨multilinearRiemannianMetric V k⟩
  let tensorNorm : ∀ y, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V y) :=
    fun y => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := Bundle.continuousMultilinearMap ℝ k F V) y
  let _ : ∀ y, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V y) :=
    fun y => (tensorNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V y) :=
    fun y => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ k F V) y
  change (homRiemannianMetric V (Bundle.continuousMultilinearMap ℝ k F V)).inner x
    (Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x T)
    (Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x S) = _
  exact homRiemannianMetric_inner_eq_sum V (Bundle.continuousMultilinearMap ℝ k F V) x b _ _

theorem multilinearRiemannianMetric_inner_eq_sum {ι : Type*} [Fintype ι]
    (k : ℕ) (x : B) (b : OrthonormalBasis ι ℝ (V x))
    (T S : Bundle.continuousMultilinearMap ℝ k F V x) :
    (multilinearRiemannianMetric (F := F) V k).inner x T S =
      ∑ j : Fin k → ι, T (fun i => b (j i)) * S (fun i => b (j i)) := by
  classical
  induction k with
  | zero =>
    rw [multilinearRiemannianMetric_inner_zero]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    congr 2 <;> funext i <;> exact Fin.elim0 i
  | succ k ih =>
    rw [multilinearRiemannianMetric_inner_succ_eq_sum V k x b]
    simp_rw [ih, Bundle.continuousMultilinearMap.curryLeftEquiv_apply]
    rw [← Fintype.sum_prod_type (fun j : ι × (Fin k → ι) =>
      T (Fin.cons (b j.1) (fun i => b (j.2 i))) *
        S (Fin.cons (b j.1) (fun i => b (j.2 i))))]
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι))
    intro j
    simp only [Fin.consEquiv_apply]
    congr 2 <;> funext i <;> refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem multilinearRiemannianMetric_inner_tensorOfDualLinearForms (k : ℕ) (x : B)
    (α β : Fin k → V x →L[ℝ] ℝ) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (multilinearRiemannianMetric (F := F) V k).inner x
      (ContinuousMultilinearMap.tensorOfDualLinearForms ℝ (V x) k α)
      (ContinuousMultilinearMap.tensorOfDualLinearForms ℝ (V x) k β) =
      ∏ i, ContinuousLinearMap.hilbertSchmidtInner (α i) (β i) := by
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let b := stdOrthonormalBasis ℝ (V x)
  rw [multilinearRiemannianMetric_inner_eq_sum V k x b]
  simp only [ContinuousMultilinearMap.tensorOfDualLinearForms_apply,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum b, Real.inner_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]

theorem multilinearRiemannianMetric_inner_tensorOfInnerSL (k : ℕ) (x : B)
    (v : Fin k → V x) (T : Bundle.continuousMultilinearMap ℝ k F V x) :
    (multilinearRiemannianMetric (F := F) V k).inner x
      (ContinuousMultilinearMap.tensorOfDualLinearForms ℝ (V x) k
        (fun i => innerSL ℝ (v i))) T = T v := by
  classical
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let b := stdOrthonormalBasis ℝ (V x)
  rw [multilinearRiemannianMetric_inner_eq_sum V k x b]
  simp only [ContinuousMultilinearMap.tensorOfDualLinearForms_apply, innerSL_apply_apply]
  conv_rhs => rw [show v = fun i => ∑ j, inner ℝ (b j) (v i) • b j from
    funext fun i => (b.sum_repr' (v i)).symm]
  rw [T.map_sum]
  simp_rw [T.map_smul_univ, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact real_inner_comm _ _

end Bundle


namespace Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB]
  [IsContMDiffRiemannianBundle IB n F V]

local instance multilinearDualModelNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance multilinearDualModelNormedSpace (k : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance multilinearBilinearModelNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance multilinearBilinearModelNormedSpace (k : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem contMDiff_multilinearRiemannianMetric_inner (k : ℕ) :
    ContMDiff IB
      (IB.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ] ℝ)) n
      (fun x => (⟨x, (multilinearRiemannianMetric (F := F) V k).inner x⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ →L[ℝ] ℝ)
          (fun x => Bundle.continuousMultilinearMap ℝ k F V x →L[ℝ]
            Bundle.continuousMultilinearMap ℝ k F V x →L[ℝ] ℝ))) := by
  induction k with
  | zero =>
    let g : ContMDiffRiemannianMetric IB n ℝ (Bundle.Trivial B ℝ) := {
      RiemannianMetric.ofInnerProductSpace (Bundle.Trivial B ℝ) with
      contMDiff := by
        obtain ⟨h, hh, hi⟩ :=
          (inferInstance : IsContMDiffRiemannianBundle IB n ℝ (Bundle.Trivial B ℝ)).exists_contMDiff
        apply hh.congr
        intro x
        apply TotalSpace.mk_inj.mpr
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousLinearMap.ext
        intro w
        exact hi x v w }
    let q := g.pullbackFiberwiseContinuousLinearEquiv
      (fun x => Bundle.continuousMultilinearMap.curryFin0Equiv (F := F) (E := V) x)
      (ContMDiff.clm_bundle_of_map (ContMDiff.multilinear_bundle_curry_zero contMDiff_id))
    exact q.contMDiff
  | succ k ih =>
    let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) :=
      ⟨multilinearRiemannianMetric V k⟩
    let tensorNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousMultilinearMap ℝ k F V) x
    let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => (tensorNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V x) :=
      fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ k F V) x
    let _ : IsContMDiffRiemannianBundle IB n
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
        (Bundle.continuousMultilinearMap ℝ k F V) :=
      ⟨(multilinearRiemannianMetric V k).inner, ih, fun _ _ _ => rfl⟩
    let g := homContMDiffRiemannianMetric (IB := IB) (n := n) (FU := F)
      (FV := ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
      V (Bundle.continuousMultilinearMap ℝ k F V)
    let q := g.pullbackFiberwiseContinuousLinearEquiv
      (fun x => Bundle.continuousMultilinearMap.curryLeftEquiv (F := F) (E := V) k x)
      (ContMDiff.clm_bundle_of_map (ContMDiff.multilinear_bundle_curry_left contMDiff_id))
    have hq : q.toRiemannianMetric = multilinearRiemannianMetric V (k + 1) := by
      rw [ContMDiffRiemannianMetric.pullbackFiberwiseContinuousLinearEquiv_toRiemannianMetric,
        homContMDiffRiemannianMetric_toRiemannianMetric]
      rfl
    exact q.contMDiff.congr fun x =>
      congrArg (fun A => TotalSpace.mk x A) (congrArg (fun h => h.inner x) hq).symm

def multilinearContMDiffRiemannianMetric (k : ℕ) :
    ContMDiffRiemannianMetric IB n
      (ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
      (Bundle.continuousMultilinearMap ℝ k F V) where
  inner := (multilinearRiemannianMetric V k).inner
  symm := (multilinearRiemannianMetric V k).symm
  pos := (multilinearRiemannianMetric V k).pos
  isVonNBounded := (multilinearRiemannianMetric V k).isVonNBounded
  contMDiff := contMDiff_multilinearRiemannianMetric_inner V k

@[simp]
theorem multilinearContMDiffRiemannianMetric_toRiemannianMetric (k : ℕ) :
    (multilinearContMDiffRiemannianMetric (IB := IB) (n := n) (F := F) V k).toRiemannianMetric =
      multilinearRiemannianMetric V k := rfl

end Bundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/BundleMultilinear.lean ======
