-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Product/Fiber.lean, DifferentialGeometry/Tensor/Product/Pretrivialization.lean, DifferentialGeometry/Tensor/Product/Bundle.lean, DifferentialGeometry/Tensor/Product/Basis.lean, DifferentialGeometry/Tensor/Multilinear/Bundle/TensorProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.VectorBundle.Basic
import Submission.DG.Tensor.Product.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Tensor.Multilinear.Bundle.Section
import Submission.DG.Bundle.Section

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Product/Fiber.lean ======
section

open DifferentialGeometry.Tensor.Product

noncomputable section

open Bundle Set

open scoped TensorProduct Topology

section TensorProductFiber

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
variable (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
variable (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
variable (E₂ : B → Type*) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

namespace Bundle.TensorProduct

@[reducible] noncomputable def tensorFiberTopology (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
  TopologicalSpace.induced
    (TensorProduct.map
      ((trivializationAt F₁ E₁ x).continuousLinearEquivAt 𝕜 x
        (mem_baseSet_trivializationAt F₁ E₁ x)).toLinearMap
      ((trivializationAt F₂ E₂ x).continuousLinearEquivAt 𝕜 x
        (mem_baseSet_trivializationAt F₂ E₂ x)).toLinearMap)
    (instNormedAddCommGroupTensor 𝕜 F₁ F₂).toUniformSpace.toTopologicalSpace

private noncomputable def trivEquiv (x : B) :
    (E₁ x ⊗[𝕜] E₂ x) ≃ₗ[𝕜] (F₁ ⊗[𝕜] F₂) :=
  TensorProduct.congr
    ((trivializationAt F₁ E₁ x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F₁ E₁ x)).toLinearEquiv
    ((trivializationAt F₂ E₂ x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F₂ E₂ x)).toLinearEquiv

instance tensorFiberTopology_isTopologicalAddGroup (x : B) :
    @IsTopologicalAddGroup (E₁ x ⊗[𝕜] E₂ x) (tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x) _ := by
  change @IsTopologicalAddGroup _ (TopologicalSpace.induced _ _) _
  exact isTopologicalAddGroup_induced _

instance tensorFiberTopology_continuousSMul (x : B) :
    @ContinuousSMul 𝕜 (E₁ x ⊗[𝕜] E₂ x) _ _
      (tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x) := by
  change @ContinuousSMul 𝕜 _ _ _ (TopologicalSpace.induced _ _)
  exact continuousSMul_induced _

instance tensorFiberTopology_t2Space (x : B) :
    @T2Space (E₁ x ⊗[𝕜] E₂ x) (tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x) := by
  let : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) := tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
  exact T2Space.of_injective_continuous (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x).injective <| by
    change @Continuous _ _ (TopologicalSpace.induced _ _) _ _
    exact continuous_induced_dom

noncomputable def continuousLinearEquivAt (x : B) :
    letI := tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
    (E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (F₁ ⊗[𝕜] F₂) := by
  letI := tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
  exact ⟨trivEquiv 𝕜 F₁ F₂ E₁ E₂ x,
    continuous_induced_dom,
    LinearMap.continuous_of_finiteDimensional
      (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x).symm.toLinearMap⟩

variable {𝕜 E₁ E₂}

def toModel (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
    [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
    {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
    [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
    {x : B} (t : E₁ x ⊗[𝕜] E₂ x) : F₁ ⊗[𝕜] F₂ :=
  trivEquiv 𝕜 F₁ F₂ E₁ E₂ x t

def fromModel (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
    [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
    {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
    [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
    {x : B} (f : F₁ ⊗[𝕜] F₂) : E₁ x ⊗[𝕜] E₂ x :=
  (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x).symm f

variable (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
variable (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
variable {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
variable {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
@[simp]
theorem toModel_add {x : B} (t₁ t₂ : E₁ x ⊗[𝕜] E₂ x) :
    toModel F₁ F₂ (t₁ + t₂) = toModel F₁ F₂ t₁ + toModel F₁ F₂ t₂ :=
  map_add (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x) t₁ t₂

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
@[simp]
theorem toModel_smul {x : B} (c : 𝕜) (t : E₁ x ⊗[𝕜] E₂ x) :
    toModel F₁ F₂ (c • t) = c • toModel F₁ F₂ t :=
  map_smul (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x) c t

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
@[simp]
theorem toModel_zero {x : B} :
    toModel F₁ F₂ (0 : E₁ x ⊗[𝕜] E₂ x) = 0 :=
  map_zero (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
@[simp]
theorem fromModel_toModel {x : B} (t : E₁ x ⊗[𝕜] E₂ x) :
    fromModel F₁ F₂ (toModel F₁ F₂ t) = t :=
  (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x).symm_apply_apply t

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
@[simp]
theorem toModel_fromModel {x : B} (f : F₁ ⊗[𝕜] F₂) :
    toModel F₁ F₂ (fromModel F₁ F₂ (x := x) f : E₁ x ⊗[𝕜] E₂ x) = f :=
  (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x).apply_symm_apply f

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
theorem toModel_injective {x : B} :
    Function.Injective (fun t : E₁ x ⊗[𝕜] E₂ x => toModel F₁ F₂ t) :=
  (trivEquiv 𝕜 F₁ F₂ E₁ E₂ x).injective

end Bundle.TensorProduct

end TensorProductFiber

end
end
-- ====== end DifferentialGeometry/Tensor/Product/Fiber.lean ======

-- ====== begin DifferentialGeometry/Tensor/Product/Pretrivialization.lean ======
section


open scoped Topology
open scoped TensorProduct

noncomputable section


open Bundle Set Topology
open scoped Bundle TensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

variable {B : Type*}
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)]

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  (E₂ : B → Type*) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)]

variable {E₁ E₂}
variable [TopologicalSpace B] (e₁ e₁' : Trivialization F₁ (π F₁ E₁))
  (e₂ e₂' : Trivialization F₂ (π F₂ E₂))

namespace Pretrivialization

def tensorProductCoordChange [e₁.IsLinear 𝕜] [e₁'.IsLinear 𝕜] [e₂.IsLinear 𝕜] [e₂'.IsLinear 𝕜]
    (b : B) : (F₁ ⊗[𝕜] F₂) →L[𝕜] (F₁ ⊗[𝕜] F₂) :=
  TensorProduct.mapLFiniteDimensional (e₁.coordChangeL 𝕜 e₁' b) (e₂.coordChangeL 𝕜 e₂' b)

variable {e₁ e₁' e₂ e₂'}
variable [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
variable [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]

theorem continuousOn_tensorProductCoordChange
    [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    ContinuousOn (tensorProductCoordChange (𝕜 := 𝕜) e₁ e₁' e₂ e₂')
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
  classical
  have h₁ := continuousOn_coordChange 𝕜 e₁ e₁'
  have h₂ := continuousOn_coordChange 𝕜 e₂ e₂'
  let s : Set B := (e₁.baseSet ∩ e₂.baseSet) ∩ (e₁'.baseSet ∩ e₂'.baseSet)
  have hs1 : s ⊆ (e₁.baseSet ∩ e₁'.baseSet) := fun b hb => ⟨hb.1.1, hb.2.1⟩
  have hs2 : s ⊆ (e₂.baseSet ∩ e₂'.baseSet) := fun b hb => ⟨hb.1.2, hb.2.2⟩
  have h₁' : ContinuousOn (fun b => (e₁.coordChangeL 𝕜 e₁' b : F₁ →L[𝕜] F₁)) s :=
    h₁.mono hs1
  have h₂' : ContinuousOn (fun b => (e₂.coordChangeL 𝕜 e₂' b : F₂ →L[𝕜] F₂)) s :=
    h₂.mono hs2
  have huncurry : Continuous (fun p : (F₁ →L[𝕜] F₁) × (F₂ →L[𝕜] F₂) =>
                              TensorProduct.mapLBilinear p.1 p.2) :=
    (TensorProduct.mapLBilinear (𝕜 := 𝕜) (F₁ := F₁) (F₂ := F₂)
      (G₁ := F₁) (G₂ := F₂)).continuous₂
  have hprod : ContinuousOn (fun b =>
        ((e₁.coordChangeL 𝕜 e₁' b : F₁ →L[𝕜] F₁),
         (e₂.coordChangeL 𝕜 e₂' b : F₂ →L[𝕜] F₂))) s :=
    h₁'.prodMk h₂'
  refine (huncurry.comp_continuousOn hprod).congr ?_
  intro b hb
  simp only [Function.comp_apply]
  exact rfl

variable (𝕜 e₁ e₁' e₂ e₂')
variable [e₁.IsLinear 𝕜] [e₁'.IsLinear 𝕜] [e₂.IsLinear 𝕜] [e₂'.IsLinear 𝕜]

def tensorProduct :
    Pretrivialization (F₁ ⊗[𝕜] F₂) (π (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x)) where
  toFun p := ⟨p.1, TensorProduct.map
    (e₁.continuousLinearMapAt 𝕜 p.1).toLinearMap
    (e₂.continuousLinearMapAt 𝕜 p.1).toLinearMap p.2⟩
  invFun p := ⟨p.1, TensorProduct.map
    (e₁.symmL 𝕜 p.1).toLinearMap
    (e₂.symmL 𝕜 p.1).toLinearMap p.2⟩
  source := Bundle.TotalSpace.proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet)
  target := (e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ
  map_source' := fun ⟨_, _⟩ h ↦ ⟨h, Set.mem_univ _⟩
  map_target' := fun ⟨_, _⟩ h ↦ h.1
  left_inv' := fun ⟨x, v⟩ ⟨h₁, h₂⟩ ↦ by
      simp only [TotalSpace.mk_inj]
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have eq1 : (e₁.symmL 𝕜 x).toLinearMap.comp (e₁.continuousLinearMapAt 𝕜 x).toLinearMap =
         LinearMap.id := by
        ext w
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        apply Trivialization.symmL_continuousLinearMapAt e₁ h₁
      have eq2 : (e₂.symmL 𝕜 x).toLinearMap.comp (e₂.continuousLinearMapAt 𝕜 x).toLinearMap =
        LinearMap.id := by
        ext w
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        apply Trivialization.symmL_continuousLinearMapAt e₂ h₂
      rw [eq1, eq2, TensorProduct.map_id, LinearMap.id_apply]
  right_inv' := fun ⟨x, t⟩ ⟨⟨h₁, h₂⟩, _⟩ ↦ by
      simp only [Prod.mk.injEq, true_and]
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have eq1 : (e₁.continuousLinearMapAt 𝕜 x).toLinearMap.comp (e₁.symmL 𝕜 x).toLinearMap =
         LinearMap.id := by
        ext w
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        apply Trivialization.continuousLinearMapAt_symmL e₁ h₁
      have eq2 : (e₂.continuousLinearMapAt 𝕜 x).toLinearMap.comp (e₂.symmL 𝕜 x).toLinearMap =
         LinearMap.id := by
        ext w
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        apply Trivialization.continuousLinearMapAt_symmL e₂ h₂
      rw [eq1, eq2, TensorProduct.map_id, LinearMap.id_apply]
  open_target := (e₁.open_baseSet.inter e₂.open_baseSet).prod isOpen_univ
  baseSet := e₁.baseSet ∩ e₂.baseSet
  open_baseSet := e₁.open_baseSet.inter e₂.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

omit [FiniteDimensional 𝕜 F₂] in
theorem tensorProduct_apply (p : TotalSpace (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x)) :
    (tensorProduct 𝕜 e₁ e₂) p =
      ⟨p.1, TensorProduct.map
        (e₁.continuousLinearMapAt 𝕜 p.1).toLinearMap
        (e₂.continuousLinearMapAt 𝕜 p.1).toLinearMap p.2⟩ :=
  rfl

instance tensorProduct.isLinear :
    (Pretrivialization.tensorProduct 𝕜 e₁ e₂).IsLinear 𝕜 where
  linear x hx :=
  by
    classical
    refine
      { map_add := ?_
        map_smul := ?_ }
    · intro t t'
      simp [Pretrivialization.tensorProduct_apply]
    · intro c t
      simp [Pretrivialization.tensorProduct_apply]

omit [FiniteDimensional 𝕜 F₂] in
theorem tensorProduct_symm_apply (p : B × (F₁ ⊗[𝕜] F₂)) :
    (tensorProduct 𝕜 e₁ e₂).toPartialEquiv.symm p =
      ⟨p.1, TensorProduct.map
        (e₁.symmL 𝕜 p.1).toLinearMap
        (e₂.symmL 𝕜 p.1).toLinearMap p.2⟩ :=
  rfl

omit [FiniteDimensional 𝕜 F₂] in
theorem tensorProduct_symm_apply_of_mem {b : B} (hb : b ∈ e₁.baseSet ∩ e₂.baseSet) (t : F₁ ⊗[𝕜] F₂) :
    (tensorProduct 𝕜 e₁ e₂).symm b t =
      TensorProduct.map
        (e₁.symmL 𝕜 b).toLinearMap
        (e₂.symmL 𝕜 b).toLinearMap t := by
  rw [Pretrivialization.symm_apply]
  · rfl
  · exact hb

theorem tensorProductCoordChange_apply (b : B)
    (hb : b ∈ e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) (t : F₁ ⊗[𝕜] F₂) :
    tensorProductCoordChange (𝕜 := 𝕜) e₁ e₁' e₂ e₂' b t =
      (tensorProduct 𝕜 e₁' e₂' ⟨b, (tensorProduct 𝕜 e₁ e₂).symm b t⟩).2 := by
  simp only [tensorProductCoordChange, TensorProduct.mapLFiniteDimensional]
  simp only [LinearMap.coe_toContinuousLinearMap',
    tensorProduct_symm_apply_of_mem (𝕜 := 𝕜) (e₁ := e₁) (e₂ := e₂) hb.1,
    tensorProduct_apply]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  congr 1 ; ext v
  rename_i v x
  have hb1 : b ∈ e₁.baseSet ∩ e₁'.baseSet := ⟨hb.1.1, hb.2.1⟩
  have hb2 : b ∈ e₂.baseSet ∩ e₂'.baseSet := ⟨hb.1.2, hb.2.2⟩
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe, LinearMap.coe_comp, Trivialization.continuousLinearMapAt_apply,
    Function.comp_apply]
  rw [Trivialization.coordChangeL_apply (R := 𝕜) (e := e₁) (e' := e₁') (b := b) hb1 (y := v)]
  rw [Trivialization.coordChangeL_apply (R := 𝕜) (e := e₂) (e' := e₂') (b := b) hb2 (y := x)]
  simp only [TensorProduct.tmul, AddCon.coe_mk', Trivialization.linearMapAt]
  simp only [Pretrivialization.linearMapAt]
  have hb1' : b ∈ e₁'.toPretrivialization.baseSet := by
    change b ∈ e₁'.baseSet
    exact hb.2.1
  have hb2' : b ∈ e₂'.toPretrivialization.baseSet := by
    change b ∈ e₂'.baseSet
    exact hb.2.2
  simp only [hb1', ↓reduceDIte, LinearEquiv.coe_coe,
    Pretrivialization.linearEquivAt_apply, hb2']
  rw [Trivialization.symmL_apply _ hb.1.1,
    Trivialization.symmL_apply _ hb.1.2]
  rfl

end Pretrivialization

section

open Pretrivialization

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
variable {e₁ e₁' : Trivialization F₁ (π F₁ E₁)}
  {e₂ e₂' : Trivialization F₂ (π F₂ E₂)}
variable (n : WithTop ℕ∞)

theorem contMDiffOn_tensorProductCoordChange
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] :
    ContMDiffOn IB 𝓘(𝕜, (F₁ ⊗[𝕜] F₂) →L[𝕜] (F₁ ⊗[𝕜] F₂)) n
      (Pretrivialization.tensorProductCoordChange (𝕜 := 𝕜) e₁ e₁' e₂ e₂')
      (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet)) := by
  have h₁ : ContMDiffOn IB 𝓘(𝕜, F₁ →L[𝕜] F₁) n
      (fun b => (e₁.coordChangeL 𝕜 e₁' b : F₁ →L[𝕜] F₁))
      (e₁.baseSet ∩ e₁'.baseSet) := contMDiffOn_coordChangeL (IB := IB) e₁ e₁'
  have h₂ : ContMDiffOn IB 𝓘(𝕜, F₂ →L[𝕜] F₂) n
      (fun b => (e₂.coordChangeL 𝕜 e₂' b : F₂ →L[𝕜] F₂))
      (e₂.baseSet ∩ e₂'.baseSet) := contMDiffOn_coordChangeL (IB := IB) e₂ e₂'
  have h_comp₁ : ContMDiffOn IB 𝓘(𝕜, (F₂ →L[𝕜] F₂) →L[𝕜]
      ((F₁ ⊗[𝕜] F₂) →L[𝕜] (F₁ ⊗[𝕜] F₂))) n
      (fun b => TensorProduct.mapLBilinear (𝕜 := 𝕜)
        (e₁.coordChangeL 𝕜 e₁' b : F₁ →L[𝕜] F₁))
      (e₁.baseSet ∩ e₁'.baseSet) :=
    (TensorProduct.mapLBilinear (𝕜 := 𝕜) (F₁ := F₁) (G₁ := F₁)
      (F₂ := F₂) (G₂ := F₂)).contMDiff.comp_contMDiffOn h₁
  have hs1 : e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet) ⊆
      e₁.baseSet ∩ e₁'.baseSet := fun b hb => ⟨hb.1.1, hb.2.1⟩
  have hs2 : e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet) ⊆
      e₂.baseSet ∩ e₂'.baseSet := fun b hb => ⟨hb.1.2, hb.2.2⟩
  exact (h_comp₁.mono hs1).clm_apply (h₂.mono hs2)

end
end
end
-- ====== end DifferentialGeometry/Tensor/Product/Pretrivialization.lean ======

-- ====== begin DifferentialGeometry/Tensor/Product/Bundle.lean ======
section

open DifferentialGeometry.Tensor.Product

open scoped Topology
open scoped TensorProduct

noncomputable section

open Bundle Set Topology
open scoped Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

variable {B : Type*}
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)]

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  (E₂ : B → Type*) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)]

variable {E₁ E₂}
variable [TopologicalSpace B]

section
section TensorFiberTopology


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]

variable (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]

variable (E₂ : B → Type*) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

@[reducible] noncomputable def tensorFiberTopologicalSpace (x : B) :
    TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) := by
  classical
  letI : TopologicalSpace (F₁ ⊗[𝕜] F₂) := inferInstance
  let L₁ : E₁ x ≃L[𝕜] F₁ :=
    (trivializationAt F₁ E₁ x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F₁ E₁ x)
  let L₂ : E₂ x ≃L[𝕜] F₂ :=
    (trivializationAt F₂ E₂ x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F₂ E₂ x)
  exact TopologicalSpace.induced
    (fun t : E₁ x ⊗[𝕜] E₂ x =>
      TensorProduct.map L₁.toLinearMap L₂.toLinearMap t)
    inferInstance

@[reducible] noncomputable def tensorFiberTopologicalSpaceInst
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (B : Type*) [TopologicalSpace B]
    (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
    [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
    (E₂ : B → Type*) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
    [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
    (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
  tensorFiberTopologicalSpace (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂)
    (E₁ := E₁) (E₂ := E₂) x

omit [FiniteDimensional 𝕜 F₂] in
theorem tensorFiberTopologicalSpaceInst_eq
    (x : B) :
    tensorFiberTopologicalSpaceInst 𝕜 B F₁ F₂ E₁ E₂ x =
      tensorFiberTopologicalSpace (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂)
        (E₁ := E₁) (E₂ := E₂) x := rfl

end TensorFiberTopology
end

section

universe u𝕜 uB uF₁ uF₂ uE₁ uE₂
namespace Bundle.TensorProduct

open _root_.Bundle.Pretrivialization
open scoped Manifold

class TensorFiberTopologies
    (𝕜 : Type u𝕜) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (B : Type uB) [TopologicalSpace B]
    (F₁ : Type uF₁) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    (F₂ : Type uF₂) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (E₁ : B → Type uE₁) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
      [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
      [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
    (E₂ : B → Type uE₂) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
      [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
      [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂] :
    Type (max uB (max (uE₁+1) (uE₂+1))) where
  (fiberTop : ∀ x : B, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x))

attribute [reducible, instance] TensorFiberTopologies.fiberTop

variable [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
     [∀ (x : B), ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
variable [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]
    [VectorBundle 𝕜 F₂ E₂] [∀ (x : B), ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

noncomputable instance instNormedAddCommGroupTensor :
    NormedAddCommGroup (F₁ ⊗[𝕜] F₂) :=
by
  classical
  let e := clmEquiv (𝕜:=𝕜) (F₁:=F₁) (F₂:=F₂)
  refine NormedAddCommGroup.induced
    (𝓕 := (F₁ ⊗[𝕜] F₂) →+ (cDual 𝕜 F₁ →L[𝕜] F₂))
    (E := (F₁ ⊗[𝕜] F₂))
    (F := (cDual 𝕜 F₁ →L[𝕜] F₂))
    (f := e.toLinearMap.toAddMonoidHom)
    ?_
  exact e.injective

noncomputable instance instNormedSpaceModelTensor :
    NormedSpace 𝕜 (F₁ ⊗[𝕜] F₂) :=
by
  classical
  let e := clmEquiv (𝕜:=𝕜) (F₁:=F₁) (F₂:=F₂)
  refine NormedSpace.induced
    (F := (F₁ ⊗[𝕜] F₂) →ₗ[𝕜] (cDual 𝕜 F₁ →L[𝕜] F₂))
    (𝕜 := 𝕜)
    (E := (F₁ ⊗[𝕜] F₂))
    (G := (cDual 𝕜 F₁ →L[𝕜] F₂))
    e.toLinearMap

noncomputable instance tensorFiberTopologies
    (𝕜 : Type u𝕜) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (B : Type uB) [TopologicalSpace B]
    (F₁ : Type uF₁) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    (F₂ : Type uF₂) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (E₁ : B → Type uE₁) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
      [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
      [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
    (E₂ : B → Type uE₂) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
      [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
      [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂] :
    TensorFiberTopologies 𝕜 B F₁ F₂ E₁ E₂ :=
  ⟨fun x =>
    tensorFiberTopology (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x⟩

noncomputable def vectorPrebundle :
    @VectorPrebundle
      𝕜
      B
      (F₁ ⊗[𝕜] F₂)
      (fun x ↦ E₁ x ⊗[𝕜] E₂ x)
      _
      _
      _
      instNormedAddCommGroupTensor
      instNormedSpaceModelTensor
      _
      (fun x => tensorFiberTopology (𝕜:=𝕜) (F₁:=F₁) (F₂:=F₂) (E₁:=E₁) (E₂:=E₂) x)
      :=
  letI := tensorFiberTopology (𝕜:=𝕜) (F₁:=F₁) (F₂:=F₂) (E₁:=E₁) (E₂:=E₂)
  {
    pretrivializationAtlas :=
      {e | ∃ (e₁ : Trivialization F₁ (π F₁ E₁)) (e₂ : Trivialization F₂ (π F₂ E₂))
        (_ : MemTrivializationAtlas e₁) (_ : MemTrivializationAtlas e₂),
          e = Pretrivialization.tensorProduct (𝕜 := 𝕜) e₁ e₂}
    pretrivialization_linear' := by
      rintro _ ⟨e₁, e₂, he₁, he₂, rfl⟩
      apply Pretrivialization.tensorProduct.isLinear
    pretrivializationAt := fun x =>
      Pretrivialization.tensorProduct (𝕜 := 𝕜) (trivializationAt F₁ E₁ x) (trivializationAt F₂ E₂ x)
    mem_base_pretrivializationAt := fun x =>
      ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩
    pretrivialization_mem_atlas := fun x =>
      ⟨trivializationAt F₁ E₁ x, trivializationAt F₂ E₂ x, inferInstance, inferInstance, rfl⟩
    exists_coordChange := by
      rintro _ ⟨e₁, e₂, he₁, he₂, rfl⟩ _ ⟨e₁', e₂', he₁', he₂', rfl⟩
      refine ⟨Pretrivialization.tensorProductCoordChange (𝕜 := 𝕜) (e₁ := e₁) (e₁' := e₁')
                (e₂ := e₂) (e₂' := e₂'),
              ?_, Pretrivialization.tensorProductCoordChange_apply (𝕜 := 𝕜)
                (e₁ := e₁) (e₁' := e₁') (e₂ := e₂) (e₂' := e₂')⟩
      change ContinuousOn
        (Pretrivialization.tensorProductCoordChange (𝕜 := 𝕜) e₁ e₁' e₂ e₂')
        (e₁.baseSet ∩ e₂.baseSet ∩ (e₁'.baseSet ∩ e₂'.baseSet))
      exact Pretrivialization.continuousOn_tensorProductCoordChange (𝕜 := 𝕜)
    totalSpaceMk_isInducing := by
      intro b
      let : TopologicalSpace (E₁ b ⊗[𝕜] E₂ b) :=
         tensorFiberTopology (𝕜:=𝕜) (F₁:=F₁) (F₂:=F₂) (E₁:=E₁) (E₂:=E₂) b
      let L₁ : E₁ b ≃L[𝕜] F₁ :=
        (trivializationAt F₁ E₁ b).continuousLinearEquivAt 𝕜 b
          (mem_baseSet_trivializationAt _ _ _)
      let L₂ : E₂ b ≃L[𝕜] F₂ :=
        (trivializationAt F₂ E₂ b).continuousLinearEquivAt 𝕜 b
          (mem_baseSet_trivializationAt _ _ _)
      have hind : IsInducing (TensorProduct.map L₁.toLinearMap L₂.toLinearMap) := ⟨rfl⟩
      have : IsInducing fun x ↦ (b, TensorProduct.map L₁.toLinearMap L₂.toLinearMap x) :=
        isInducing_const_prod.mpr hind
      convert this using 1
      funext x
      simp only [Function.comp_apply, Pretrivialization.tensorProduct_apply,
                  Prod.mk.injEq, true_and]
      have hL1 :
          (↑(Trivialization.continuousLinearMapAt 𝕜 (trivializationAt F₁ E₁ b) b) :
              E₁ b →ₗ[𝕜] F₁) =
            (↑L₁.toLinearEquiv : E₁ b →ₗ[𝕜] F₁) := by
        ext w
        simpa [L₁] using
          congrArg (fun f => f w)
            (Trivialization.coe_continuousLinearEquivAt_eq (R := 𝕜)
              (trivializationAt F₁ E₁ b)
              (mem_baseSet_trivializationAt F₁ E₁ b)).symm
      have hL2 :
          (↑(Trivialization.continuousLinearMapAt 𝕜 (trivializationAt F₂ E₂ b) b) :
              E₂ b →ₗ[𝕜] F₂) =
            (↑L₂.toLinearEquiv : E₂ b →ₗ[𝕜] F₂) := by
        ext w
        simpa [L₂] using
          congrArg (fun f => f w)
            (Trivialization.coe_continuousLinearEquivAt_eq (R := 𝕜)
              (trivializationAt F₂ E₂ b)
              (mem_baseSet_trivializationAt F₂ E₂ b)).symm
      simp [hL1, hL2]
  }

noncomputable instance topologicalSpaceTotalSpace :
    TopologicalSpace
      (TotalSpace (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x)) := by
  classical
  letI (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
    Bundle.TensorProduct.tensorFiberTopology
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) x
  exact
    (Bundle.TensorProduct.vectorPrebundle
        (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)).totalSpaceTopology

@[reducible] noncomputable def tensorFiberTop :
    (b : B) → TopologicalSpace (E₁ b ⊗[𝕜] E₂ b) :=
  fun b =>
    Bundle.TensorProduct.tensorFiberTopology
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) b

@[reducible] noncomputable def tensorTotalSpaceTop :
    TopologicalSpace
      (TotalSpace (F₁ ⊗[𝕜] F₂) (fun x : B ↦ E₁ x ⊗[𝕜] E₂ x)) :=
  letI : (b : B) → TopologicalSpace (E₁ b ⊗[𝕜] E₂ b) :=
    tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
  (Bundle.TensorProduct.vectorPrebundle
    (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)).totalSpaceTopology
attribute [local instance] tensorTotalSpaceTop

noncomputable instance fiberBundle :
    @FiberBundle
      B
      (F₁ ⊗[𝕜] F₂)
      inferInstance
      inferInstance
      (fun x : B ↦ E₁ x ⊗[𝕜] E₂ x)
      (tensorTotalSpaceTop
        (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂))
      (tensorFiberTop
        (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)) := by
  classical
  letI : (b : B) → TopologicalSpace (E₁ b ⊗[𝕜] E₂ b) :=
    tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
  exact
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)).toFiberBundle
attribute [local instance] fiberBundle

noncomputable instance vectorBundle :
    letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop
        (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    VectorBundle 𝕜 (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x) := by
  classical
  let : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
    tensorFiberTop
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
  exact
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)).toVectorBundle

variable (e₁ : Trivialization F₁ (π F₁ E₁)) (e₂ : Trivialization F₂ (π F₂ E₂))
variable [he₁ : MemTrivializationAtlas e₁] [he₂ : MemTrivializationAtlas e₂]

noncomputable def _root_.Bundle.Trivialization.tensorProduct :
    letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    Trivialization (F₁ ⊗[𝕜] F₂) (π (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x)) := by
  classical
  letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
    tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
  exact
    VectorPrebundle.trivializationOfMemPretrivializationAtlas _
      ⟨e₁, e₂, he₁, he₂, rfl⟩

noncomputable instance memTrivializationAtlas :
    letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    MemTrivializationAtlas
      (e₁.tensorProduct (𝕜 := 𝕜) e₂ :
        Trivialization (F₁ ⊗[𝕜] F₂) (π (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x))) := by
  let : (b : B) → TopologicalSpace (E₁ b ⊗[𝕜] E₂ b) := fun b ↦ inferInstance
  exact ⟨_, ⟨e₁, e₂, he₁, he₂, rfl⟩, rfl⟩

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
@[simp]
theorem _root_.Trivialization.baseSet_tensorProduct :
    (e₁.tensorProduct (𝕜 := 𝕜) e₂).baseSet = e₁.baseSet ∩ e₂.baseSet :=
  rfl

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
theorem _root_.Trivialization.tensorProduct_apply
    (p : TotalSpace (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x)) :
    e₁.tensorProduct (𝕜 := 𝕜) e₂ p =
      ⟨p.1, TensorProduct.map
        (e₁.continuousLinearMapAt 𝕜 p.1).toLinearMap
        (e₂.continuousLinearMapAt 𝕜 p.1).toLinearMap p.2⟩ :=
  rfl

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
theorem tensorProduct_trivializationAt (x₀ : B) :
      letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    trivializationAt (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x) x₀ =
      (trivializationAt F₁ E₁ x₀).tensorProduct (𝕜 := 𝕜) (trivializationAt F₂ E₂ x₀) := rfl

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
@[simp, mfld_simps]
theorem tensorProduct_trivializationAt_source (x₀ : B) :
      letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    (trivializationAt (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x) x₀).source =
      π (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x) ⁻¹'
        ((trivializationAt F₁ E₁ x₀).baseSet ∩ (trivializationAt F₂ E₂ x₀).baseSet) :=
  rfl

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
@[simp, mfld_simps]
theorem tensorProduct_trivializationAt_target (x₀ : B) :
      letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    (trivializationAt (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x) x₀).target =
      ((trivializationAt F₁ E₁ x₀).baseSet ∩ (trivializationAt F₂ E₂ x₀).baseSet) ×ˢ Set.univ :=
  rfl

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
@[simp]
theorem tensorProduct_trivializationAt_baseSet (x₀ : B) :
    letI : (x : B) → TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      tensorFiberTop (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    (trivializationAt (F₁ ⊗[𝕜] F₂) (fun x ↦ E₁ x ⊗[𝕜] E₂ x) x₀).baseSet =
      ((trivializationAt F₁ E₁ x₀).baseSet ∩ (trivializationAt F₂ E₂ x₀).baseSet) :=
  rfl

end Bundle.TensorProduct

end


open scoped Manifold

section Smooth

open Pretrivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
variable (n : WithTop ℕ∞)
variable [∀ (x : B), ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
variable [∀ (x : B), ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
variable [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

instance Bundle.TensorProduct.vectorPrebundle.isContMDiff :
    letI (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      Bundle.TensorProduct.tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)).IsContMDiff IB n := by
  let (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
    Bundle.TensorProduct.tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
  exact {
    exists_contMDiffCoordChange := by
      rintro _ ⟨e₁, e₂, he₁, he₂, rfl⟩ _ ⟨e₁', e₂', he₁', he₂', rfl⟩
      have := he₁; have := he₂; have := he₁'; have := he₂'
      refine ⟨tensorProductCoordChange (𝕜 := 𝕜) e₁ e₁' e₂ e₂',
        contMDiffOn_tensorProductCoordChange IB n, ?_⟩
      rintro b hb v
      exact tensorProductCoordChange_apply (𝕜 := 𝕜) e₁ e₁' e₂ e₂' b hb v
  }

instance ContMDiffVectorBundle.tensorProduct :
    letI (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
      Bundle.TensorProduct.tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
    ContMDiffVectorBundle n (F₁ ⊗[𝕜] F₂) (fun x => E₁ x ⊗[𝕜] E₂ x) IB := by
  let (x : B) : TopologicalSpace (E₁ x ⊗[𝕜] E₂ x) :=
    Bundle.TensorProduct.tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂ x
  exact (Bundle.TensorProduct.vectorPrebundle
    (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂)
    (E₁ := E₁) (E₂ := E₂)).contMDiffVectorBundle IB

end Smooth
end
end
-- ====== end DifferentialGeometry/Tensor/Product/Bundle.lean ======

-- ====== begin DifferentialGeometry/Tensor/Product/Basis.lean ======
section


namespace DifferentialGeometry.Tensor.Product


noncomputable section

open scoped TensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]

noncomputable instance tensorProduct_finiteDimensional :
    FiniteDimensional 𝕜 (F₁ ⊗[𝕜] F₂) :=
  Module.Finite.tensorProduct 𝕜 F₁ F₂

noncomputable def tensorProductBasis {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) 𝕜 F₁) (b₂ : Module.Basis (Fin d₂) 𝕜 F₂) :
    Module.Basis (Fin d₁ × Fin d₂) 𝕜 (F₁ ⊗[𝕜] F₂) :=
  b₁.tensorProduct b₂

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
@[simp]
theorem tensorProduct_basis_apply {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) 𝕜 F₁) (b₂ : Module.Basis (Fin d₂) 𝕜 F₂)
    (i : Fin d₁) (j : Fin d₂) :
    tensorProductBasis b₁ b₂ (i, j) = b₁ i ⊗ₜ b₂ j :=
  Module.Basis.tensorProduct_apply b₁ b₂ i j

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
theorem tensorProduct_basis_apply_pair {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) 𝕜 F₁) (b₂ : Module.Basis (Fin d₂) 𝕜 F₂)
    (p : Fin d₁ × Fin d₂) :
    tensorProductBasis b₁ b₂ p = b₁ p.1 ⊗ₜ b₂ p.2 :=
  Module.Basis.tensorProduct_apply' b₁ b₂ p

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] in
theorem tensorProduct_basis_repr_tmul {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) 𝕜 F₁) (b₂ : Module.Basis (Fin d₂) 𝕜 F₂)
    (v : F₁) (w : F₂) (i : Fin d₁) (j : Fin d₂) :
    (tensorProductBasis b₁ b₂).repr (v ⊗ₜ w) (i, j) = b₁.repr v i * b₂.repr w j := by
  change (b₁.tensorProduct b₂).repr (v ⊗ₜ w) (i, j) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

section smooth


open _root_.Bundle Set

open scoped Manifold Topology Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable (E₁ : B → Type*) [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
variable (E₂ : B → Type*) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
variable [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
variable [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
variable (n : WithTop ℕ∞)
variable [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

omit [∀ x, ContinuousAdd (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, ContinuousAdd (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB] in
theorem contMDiff_tensorProductSection_iff_coord
    {d₁ d₂ : ℕ}
    (b₁ : Module.Basis (Fin d₁) 𝕜 F₁)
    (b₂ : Module.Basis (Fin d₂) 𝕜 F₂)
    (f : ∀ x : B, E₁ x ⊗[𝕜] E₂ x) :
    letI := _root_.Bundle.TensorProduct.tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂
    letI := _root_.Bundle.TensorProduct.fiberBundle
      (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    ContMDiff IB (IB.prod 𝓘(𝕜, F₁ ⊗[𝕜] F₂)) n
      (fun x => TotalSpace.mk' (F₁ ⊗[𝕜] F₂) x (f x)) ↔
    ∀ p : Fin d₁ × Fin d₂, ∀ x₀ : B,
      ContMDiffAt IB 𝓘(𝕜, 𝕜) n
        (fun x => (tensorProductBasis b₁ b₂).repr
          (trivializationAt (F₁ ⊗[𝕜] F₂)
            (fun x => E₁ x ⊗[𝕜] E₂ x) x₀ ⟨x, f x⟩).2 p) x₀ := by
  let := _root_.Bundle.TensorProduct.tensorFiberTopology 𝕜 F₁ F₂ E₁ E₂
  let := _root_.Bundle.TensorProduct.fiberBundle
    (𝕜 := 𝕜) (B := B) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
  let : ChartedSpace (ModelProd HB (F₁ ⊗[𝕜] F₂))
      (TotalSpace (F₁ ⊗[𝕜] F₂) (fun x => E₁ x ⊗[𝕜] E₂ x)) :=
    FiberBundle.chartedSpace
  set Bb := tensorProductBasis b₁ b₂
  constructor
  · intro hf p x₀
    have hsec := (contMDiffAt_section x₀).mp hf.contMDiffAt
    exact (LinearMap.toContinuousLinearMap (Bb.coord p)).contMDiffAt.comp x₀ hsec
  · intro hcoord x₀
    rw [contMDiffAt_section]
    let g := fun x => (trivializationAt (F₁ ⊗[𝕜] F₂)
        (fun x => E₁ x ⊗[𝕜] E₂ x) x₀ ⟨x, f x⟩).2
    change ContMDiffAt IB 𝓘(𝕜, F₁ ⊗[𝕜] F₂) n g x₀
    rw [show g = fun x => Bb.equivFun.symm (Bb.equivFun (g x)) from
        funext fun x => (Bb.equivFun.symm_apply_apply (g x)).symm]
    exact (Bb.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt).comp x₀
      (contMDiffAt_pi_space.mpr fun p => hcoord p x₀)

end smooth

end

end DifferentialGeometry.Tensor.Product
end
-- ====== end DifferentialGeometry/Tensor/Product/Basis.lean ======

-- ====== begin DifferentialGeometry/Tensor/Multilinear/Bundle/TensorProduct.lean ======
section

open DifferentialGeometry.Tensor.Multilinear

noncomputable section


open Bundle Set

open scoped Manifold Topology Bundle ContDiff BigOperators TensorProduct

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

noncomputable def productFun {s q : ℕ} {x : B}
    (α : Bundle.continuousMultilinearMap 𝕜 s F E x)
    (β : Bundle.continuousMultilinearMap 𝕜 q F E x) :
    Bundle.continuousMultilinearMap 𝕜 (s + q) F E x :=
  ofModel (F := F) (E := E)
    ((toModel (F := F) (E := E) α |>.smulRight
      (toModel (F := F) (E := E) β)).uncurrySum.domDomCongr finSumFinEquiv)

scoped infixl:70 " ⊗ₘ " => productFun

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem product_fun_apply {s q : ℕ} {x : B}
    (α : Bundle.continuousMultilinearMap 𝕜 s F E x)
    (β : Bundle.continuousMultilinearMap 𝕜 q F E x)
    (v : Fin (s + q) → E x) :
    productFun α β v = α (v ∘ Fin.castAdd q) * β (v ∘ Fin.natAdd s) := by
  have hx : x ∈ (trivializationAt F E x).baseSet := mem_baseSet_trivializationAt F E x
  change (continuousLinearEquivAt (F := F) (E := E) (s + q) x).symm
    ((toModel (F := F) (E := E) α |>.smulRight
      (toModel (F := F) (E := E) β)).uncurrySum.domDomCongr finSumFinEquiv) v = _
  have hsymm : ∀ (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin (s + q) => F) 𝕜)
      (w : Fin (s + q) → E x),
      (continuousLinearEquivAt (F := F) (E := E) (s + q) x).symm f w =
      f (fun i => (trivializationAt F E x).continuousLinearMapAt 𝕜 x (w i)) := by
    intro f w; rfl
  rw [hsymm]
  simp only [ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.uncurrySum_apply,
    ContinuousMultilinearMap.smulRight_apply]
  conv_lhs =>
    rw [show ∀ (c : 𝕜) (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
        (w : Fin q → F), (c • f) w = c * f w
      from fun c f w => by simp [smul_apply, smul_eq_mul]]
  simp_rw [show ∀ (n : ℕ) (T : Bundle.continuousMultilinearMap 𝕜 n F E x)
      (w : Fin n → F), toModel T w =
      T (fun i => (trivializationAt F E x).symmL 𝕜 x (w i)) from fun _ _ _ => rfl,
    Function.comp, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  congr 1
  · congr 1; funext i; simp only [Function.comp]
    exact (trivializationAt F E x).symmₗ_linearMapAt hx _
  · congr 1; funext i; simp only [Function.comp]
    exact (trivializationAt F E x).symmₗ_linearMapAt hx _

theorem triv_coord_product {s q d : ℕ}
    (b : Module.Basis (Fin d) 𝕜 F)
    (σ : Fin (s + q) → Fin d) (x₀ x : B)
    (α : Bundle.continuousMultilinearMap 𝕜 s F E x)
    (β : Bundle.continuousMultilinearMap 𝕜 q F E x) :
    (continuousMultilinearMapBasis b (s + q)).repr
      (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin (s + q) => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
        ⟨x, productFun α β⟩).2 σ =
    (continuousMultilinearMapBasis b s).repr
      (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x) x₀ ⟨x, α⟩).2
        (σ ∘ Fin.castAdd q) *
    (continuousMultilinearMapBasis b q).repr
      (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 q F E x) x₀ ⟨x, β⟩).2
        (σ ∘ Fin.natAdd s) := by
  simp_rw [continuousMultilinearMap_basis_repr]
  have htriv : ∀ (n : ℕ) (T : Bundle.continuousMultilinearMap 𝕜 n F E x)
      (w : Fin n → F),
      (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin n => F) 𝕜)
        (fun x => Bundle.continuousMultilinearMap 𝕜 n F E x) x₀ ⟨x, T⟩).2 w =
      T (fun i => (trivializationAt F E x₀).symmL 𝕜 x (w i)) := by
    intro n T w; rfl
  simp_rw [htriv, product_fun_apply]
  rfl

noncomputable def productBilinear (s q : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 s F E x →ₗ[𝕜]
    Bundle.continuousMultilinearMap 𝕜 q F E x →ₗ[𝕜]
    Bundle.continuousMultilinearMap 𝕜 (s + q) F E x :=
  LinearMap.mk₂ 𝕜 productFun
    (fun α₁ α₂ β => by
      apply toModel_injective (F := F) (E := E)
      simp only [productFun, toModel_add, toModel_ofModel]
      ext m
      simp only [ContinuousMultilinearMap.domDomCongr_apply,
                 ContinuousMultilinearMap.uncurrySum_apply,
                 ContinuousMultilinearMap.smulRight_apply,
                 add_apply,
                 smul_apply, smul_eq_mul]
      ring)
    (fun c α β => by
      apply toModel_injective (F := F) (E := E)
      simp only [productFun, toModel_smul, toModel_ofModel]
      ext m
      simp only [ContinuousMultilinearMap.domDomCongr_apply,
                 ContinuousMultilinearMap.uncurrySum_apply,
                 ContinuousMultilinearMap.smulRight_apply,
                 smul_apply, smul_eq_mul]
      ring)
    (fun α β₁ β₂ => by
      apply toModel_injective (F := F) (E := E)
      simp only [productFun, toModel_add, toModel_ofModel]
      ext m
      simp only [ContinuousMultilinearMap.domDomCongr_apply,
                 ContinuousMultilinearMap.uncurrySum_apply,
                 ContinuousMultilinearMap.smulRight_apply,
                 add_apply,
                 smul_apply, smul_eq_mul]
      ring)
    (fun c α β => by
      apply toModel_injective (F := F) (E := E)
      simp only [productFun, toModel_smul, toModel_ofModel]
      ext m
      simp only [ContinuousMultilinearMap.domDomCongr_apply,
                 ContinuousMultilinearMap.uncurrySum_apply,
                 ContinuousMultilinearMap.smulRight_apply,
                 smul_apply, smul_eq_mul]
      ring)

noncomputable def fromTensor (s q : ℕ) (x : B) :
    TensorProduct 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (Bundle.continuousMultilinearMap 𝕜 q F E x) →ₗ[𝕜]
    Bundle.continuousMultilinearMap 𝕜 (s + q) F E x :=
  TensorProduct.lift (productBilinear (F := F) (E := E) s q x)

noncomputable def modelProduct (s q : ℕ)
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (g : ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin (s + q) => F) 𝕜 :=
  (f.smulRight g).uncurrySum.domDomCongr finSumFinEquiv

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem modelProduct_apply (s q : ℕ)
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (g : ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
    (v : Fin (s + q) → F) :
    modelProduct s q f g v = f (v ∘ Fin.castAdd q) * g (v ∘ Fin.natAdd s) := by
  simp only [modelProduct, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.uncurrySum_apply,
    ContinuousMultilinearMap.smulRight_apply]
  congr 1

noncomputable def modelFromTensor (s q : ℕ) :
    TensorProduct 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜) →ₗ[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin (s + q) => F) 𝕜 :=
  TensorProduct.lift (LinearMap.mk₂ 𝕜 (modelProduct (𝕜 := 𝕜) (F := F) s q)
    (fun f₁ f₂ g => by ext v; simp [modelProduct_apply, add_mul])
    (fun c f g => by ext v; simp [modelProduct_apply]; ring)
    (fun f g₁ g₂ => by ext v; simp [modelProduct_apply, mul_add])
    (fun c f g => by ext v; simp [modelProduct_apply]; ring))

theorem modelFromTensor_basisElem {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F)
    (s q : ℕ) (σ : Fin (s + q) → Fin d) :
    modelFromTensor (𝕜 := 𝕜) (F := F) s q
      (continuousMultilinearMapBasisElem b s (σ ∘ Fin.castAdd q) ⊗ₜ[𝕜]
       continuousMultilinearMapBasisElem b q (σ ∘ Fin.natAdd s)) =
    continuousMultilinearMapBasisElem b (s + q) σ := by
  ext v
  simp only [modelFromTensor, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    modelProduct_apply]
  simp only [continuousMultilinearMapBasisElem,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one,
    LinearMap.coe_toContinuousLinearMap', Function.comp]
  rw [← Fin.prod_univ_add (fun i => (b.coord (σ i)) (v i))]

theorem modelFromTensor_surjective {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F)
    (s q : ℕ) :
    Function.Surjective (modelFromTensor (𝕜 := 𝕜) (F := F) s q) := by
  rw [← LinearMap.range_eq_top]
  rw [eq_top_iff]
  intro f _
  rw [← (continuousMultilinearMapBasis b (s + q)).sum_repr f]
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_mem
  rw [show (continuousMultilinearMapBasis b (s + q)) σ =
    continuousMultilinearMapBasisElem b (s + q) σ from
    congr_fun (Module.Basis.coe_mk
      (continuousMultilinearMap_basisElem_linearIndependent b (s + q)) _) σ]
  rw [← modelFromTensor_basisElem b s q σ]
  exact LinearMap.mem_range_self _ _

noncomputable def modelFromTensorEquiv {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F)
    (s q : ℕ) :
    TensorProduct 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜) ≃ₗ[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin (s + q) => F) 𝕜 := by
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional s
  haveI : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜) :=
    continuousMultilinearMap_finiteDimensional q
  haveI : FiniteDimensional 𝕜 (TensorProduct 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)) :=
    Module.Finite.tensorProduct 𝕜 _ _
  exact LinearEquiv.ofBijective (modelFromTensor s q)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_tensorProduct,
          finrank_continuousMultilinearMap s,
          finrank_continuousMultilinearMap q,
          finrank_continuousMultilinearMap (s + q), pow_add])).mpr
      (modelFromTensor_surjective b s q),
     modelFromTensor_surjective b s q⟩

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem product_fun_ofModel {s q : ℕ} {x : B}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (g : ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜) :
    productFun (ofModel (F := F) (E := E) (x := x) f)
                (ofModel (F := F) (E := E) (x := x) g) =
    ofModel (modelProduct s q f g) := by
  simp only [productFun, modelProduct, toModel_ofModel]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem fromTensor_map_ofModel {s q : ℕ} {x : B}
    (t : TensorProduct 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)) :
    fromTensor s q x (TensorProduct.map
      ((continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) s x).symm :
        ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 →ₗ[𝕜]
        Bundle.continuousMultilinearMap 𝕜 s F E x)
      ((continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) q x).symm :
        ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜 →ₗ[𝕜]
        Bundle.continuousMultilinearMap 𝕜 q F E x) t) =
    ofModel (F := F) (E := E) (x := x) (modelFromTensor s q t) := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, ofModel]
    exact congrArg₂ (· + ·) ih₁ ih₂
  | tmul f g =>
    simp only [TensorProduct.map_tmul, fromTensor, TensorProduct.lift.tmul,
      productBilinear, LinearMap.mk₂_apply, modelFromTensor]
    exact product_fun_ofModel f g

noncomputable def equiv (s q : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 (s + q) F E x ≃ₗ[𝕜]
    TensorProduct 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (Bundle.continuousMultilinearMap 𝕜 q F E x) := by
  haveI := instFiniteDimensional (𝕜 := 𝕜) (F := F) (E := E) s x
  haveI := instFiniteDimensional (𝕜 := 𝕜) (F := F) (E := E) q x
  haveI := instFiniteDimensional (𝕜 := 𝕜) (F := F) (E := E) (s + q) x
  haveI : Module.Free 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x) :=
    Module.Free.of_divisionRing 𝕜 _
  haveI : Module.Free 𝕜 (Bundle.continuousMultilinearMap 𝕜 q F E x) :=
    Module.Free.of_divisionRing 𝕜 _
  haveI : Module.Free 𝕜 (Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) :=
    Module.Free.of_divisionRing 𝕜 _
  haveI : FiniteDimensional 𝕜 (TensorProduct 𝕜
      (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (Bundle.continuousMultilinearMap 𝕜 q F E x)) :=
    Module.Finite.tensorProduct 𝕜 _ _
  exact LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_tensorProduct,
        finrank_eq (𝕜 := 𝕜) (F := F) (E := E) s x,
        finrank_eq (𝕜 := 𝕜) (F := F) (E := E) q x,
        finrank_eq (𝕜 := 𝕜) (F := F) (E := E) (s + q) x, pow_add])

end Bundle.continuousMultilinearMap

end

noncomputable section


open Bundle Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators TensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

local notation "MLF" s => ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

namespace Bundle.continuousMultilinearMap

theorem triv_fromTensor_eq_modelFromTensor (s q : ℕ) (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (t : Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
         Bundle.continuousMultilinearMap 𝕜 q F E x) :
    letI := Bundle.TensorProduct.tensorFiberTopology
      𝕜 (MLF s) (MLF q)
      (Bundle.continuousMultilinearMap 𝕜 s F E)
      (Bundle.continuousMultilinearMap 𝕜 q F E)
    letI := Bundle.TensorProduct.fiberBundle
      (𝕜 := 𝕜) (B := B) (F₁ := MLF s) (F₂ := MLF q)
      (E₁ := Bundle.continuousMultilinearMap 𝕜 s F E)
      (E₂ := Bundle.continuousMultilinearMap 𝕜 q F E)
    (trivializationAt (MLF (s + q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
      ⟨x, fromTensor s q x t⟩).2 =
    modelFromTensor (𝕜 := 𝕜) (F := F) s q
      ((trivializationAt ((MLF s) ⊗[𝕜] (MLF q))
        (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                   Bundle.continuousMultilinearMap 𝕜 q F E x) x₀
        ⟨x, t⟩).2) := by
  let := Bundle.TensorProduct.tensorFiberTopology
    𝕜 (MLF s) (MLF q)
    (Bundle.continuousMultilinearMap 𝕜 s F E)
    (Bundle.continuousMultilinearMap 𝕜 q F E)
  let := Bundle.TensorProduct.fiberBundle
    (𝕜 := 𝕜) (B := B) (F₁ := MLF s) (F₂ := MLF q)
    (E₁ := Bundle.continuousMultilinearMap 𝕜 s F E)
    (E₂ := Bundle.continuousMultilinearMap 𝕜 q F E)
  have hxs : x ∈ (trivializationAt (MLF s)
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x) x₀).baseSet := hx
  have hxq : x ∈ (trivializationAt (MLF q)
      (fun x => Bundle.continuousMultilinearMap 𝕜 q F E x) x₀).baseSet := hx
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ =>
    have hlin : ∀ (a b : Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
        Bundle.continuousMultilinearMap 𝕜 q F E x),
        (trivializationAt (MLF (s + q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
          ⟨x, fromTensor s q x (a + b)⟩).2 =
        (trivializationAt (MLF (s + q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
          ⟨x, fromTensor s q x a⟩).2 +
        (trivializationAt (MLF (s + q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
          ⟨x, fromTensor s q x b⟩).2 := by
      intro a b; ext w; simp [map_add]; rfl
    rw [hlin, ih₁, ih₂]
    simp only [Bundle.TensorProduct.tensorProduct_trivializationAt,
      Trivialization.tensorProduct_apply, map_add]
  | tmul α β =>
    ext w
    change (productFun α β) (fun i => (trivializationAt F E x₀).symmL 𝕜 x (w i)) = _
    rw [product_fun_apply]
    simp only [Bundle.TensorProduct.tensorProduct_trivializationAt,
      Trivialization.tensorProduct_apply, TensorProduct.map_tmul, modelFromTensor,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply, modelProduct_apply]
    have hs : ⇑((trivializationAt (MLF s)
        (Bundle.continuousMultilinearMap 𝕜 s F E) x₀).continuousLinearMapAt 𝕜 x) =
        fun y => (trivializationAt (MLF s)
          (Bundle.continuousMultilinearMap 𝕜 s F E) x₀ ⟨x, y⟩).2 := by
      change ⇑((trivializationAt (MLF s) _ x₀).linearMapAt 𝕜 x) = _
      exact (trivializationAt (MLF s) _ x₀).coe_linearMapAt_of_mem (R := 𝕜) hxs
    have hq' : ⇑((trivializationAt (MLF q)
        (Bundle.continuousMultilinearMap 𝕜 q F E) x₀).continuousLinearMapAt 𝕜 x) =
        fun y => (trivializationAt (MLF q)
          (Bundle.continuousMultilinearMap 𝕜 q F E) x₀ ⟨x, y⟩).2 := by
      change ⇑((trivializationAt (MLF q) _ x₀).linearMapAt 𝕜 x) = _
      exact (trivializationAt (MLF q) _ x₀).coe_linearMapAt_of_mem (R := 𝕜) hxq
    change _ = (⇑((trivializationAt (MLF s) (Bundle.continuousMultilinearMap 𝕜 s F E) x₀
        ).continuousLinearMapAt 𝕜 x) α) (w ∘ Fin.castAdd q) *
      (⇑((trivializationAt (MLF q) (Bundle.continuousMultilinearMap 𝕜 q F E) x₀
        ).continuousLinearMapAt 𝕜 x) β) (w ∘ Fin.natAdd s)
    rw [hs, hq']; rfl

theorem triv_toTensor_eq_modelFromTensorEquiv_symm {d : ℕ}
    (b : Module.Basis (Fin d) 𝕜 F) (s q : ℕ) (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (t : Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
         Bundle.continuousMultilinearMap 𝕜 q F E x) :
    letI := Bundle.TensorProduct.tensorFiberTopology
      𝕜 (MLF s) (MLF q)
      (Bundle.continuousMultilinearMap 𝕜 s F E)
      (Bundle.continuousMultilinearMap 𝕜 q F E)
    letI := Bundle.TensorProduct.fiberBundle
      (𝕜 := 𝕜) (B := B) (F₁ := MLF s) (F₂ := MLF q)
      (E₁ := Bundle.continuousMultilinearMap 𝕜 s F E)
      (E₂ := Bundle.continuousMultilinearMap 𝕜 q F E)
    (modelFromTensorEquiv (𝕜 := 𝕜) (F := F) b s q).symm
      ((trivializationAt (MLF (s + q))
        (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
        ⟨x, fromTensor s q x t⟩).2) =
    (trivializationAt ((MLF s) ⊗[𝕜] (MLF q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) x₀
      ⟨x, t⟩).2 := by
  let := Bundle.TensorProduct.tensorFiberTopology
    𝕜 (MLF s) (MLF q)
    (Bundle.continuousMultilinearMap 𝕜 s F E)
    (Bundle.continuousMultilinearMap 𝕜 q F E)
  let := Bundle.TensorProduct.fiberBundle
    (𝕜 := 𝕜) (B := B) (F₁ := MLF s) (F₂ := MLF q)
    (E₁ := Bundle.continuousMultilinearMap 𝕜 s F E)
    (E₂ := Bundle.continuousMultilinearMap 𝕜 q F E)
  rw [triv_fromTensor_eq_modelFromTensor s q x₀ x hx t]
  exact (modelFromTensorEquiv b s q).symm_apply_apply _

end Bundle.continuousMultilinearMap

namespace DifferentialGeometry.MultilinearSection

variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

section Product

variable {s q : ℕ}

noncomputable def product
    (α : MultilinearSection 𝕜 F IB E n s)
    (β : MultilinearSection 𝕜 F IB E n q) :
    MultilinearSection 𝕜 F IB E n (s + q) :=
  ⟨fun x => (α x).productFun (β x), by
    let d := Module.finrank 𝕜 F
    let b : Module.Basis (Fin d) 𝕜 F := Module.finBasis 𝕜 F
    rw [contMDiff_multilinearSection_iff_coord E n b]
    intro σ x₀
    have hα := ((contMDiff_multilinearSection_iff_coord E n b
      (fun x => (α x : Bundle.continuousMultilinearMap 𝕜 s F E x))).mp α.contMDiff)
    have hβ := ((contMDiff_multilinearSection_iff_coord E n b
      (fun x => (β x : Bundle.continuousMultilinearMap 𝕜 q F E x))).mp β.contMDiff)
    simp_rw [Bundle.continuousMultilinearMap.triv_coord_product b σ x₀ _ (α _) (β _)]
    exact (contMDiffAt_const (c := ContinuousLinearMap.mul 𝕜 𝕜).clm_apply
      (hα (σ ∘ Fin.castAdd q) x₀)).clm_apply (hβ (σ ∘ Fin.natAdd s) x₀)⟩

@[simp] theorem product_zero (α : MultilinearSection 𝕜 F IB E n s) :
    product (IB := IB) n α (0 : MultilinearSection 𝕜 F IB E n q)
      = (0 : MultilinearSection 𝕜 F IB E n (s + q)) := by
  refine DFunLike.ext _ _ fun x => ?_
  ext V
  change Bundle.continuousMultilinearMap.productFun (α x)
    ((0 : MultilinearSection 𝕜 F IB E n q) x) V = _
  simp [Bundle.continuousMultilinearMap.product_fun_apply, ContMDiffSection.coe_zero]

theorem product_add_left (α β : MultilinearSection 𝕜 F IB E n s)
    (γ : MultilinearSection 𝕜 F IB E n q) :
    product (IB := IB) n (α + β) γ
      = product (IB := IB) n α γ + product (IB := IB) n β γ := by
  refine DFunLike.ext _ _ fun x => ?_
  ext V
  change Bundle.continuousMultilinearMap.productFun ((α + β) x) (γ x) V
    = Bundle.continuousMultilinearMap.productFun (α x) (γ x) V
      + Bundle.continuousMultilinearMap.productFun (β x) (γ x) V
  have hab : (α + β) x = α x + β x := rfl
  rw [hab]
  simp [Bundle.continuousMultilinearMap.product_fun_apply,
    add_apply, add_mul]

end Product

section TensorProductInstances

variable {s q : ℕ}

local instance multilinearTensorFiberTopology {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜]
    {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] (s q : ℕ) :
    ∀ x : B, TopologicalSpace (Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                                Bundle.continuousMultilinearMap 𝕜 q F E x) :=
  Bundle.TensorProduct.tensorFiberTopology 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
    (Bundle.continuousMultilinearMap 𝕜 s F E)
    (Bundle.continuousMultilinearMap 𝕜 q F E)

local instance multilinearTensorFiberBundle {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜]
    {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] (s q : ℕ) :
    FiberBundle
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) :=
  Bundle.TensorProduct.fiberBundle (𝕜 := 𝕜)
    (F₁ := ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (F₂ := ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
    (E₁ := Bundle.continuousMultilinearMap 𝕜 s F E)
    (E₂ := Bundle.continuousMultilinearMap 𝕜 q F E)

local instance multilinearTensorVectorBundle {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜]
    {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] (s q : ℕ) :
    VectorBundle 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 ⊗[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) :=
  Bundle.TensorProduct.vectorBundle (𝕜 := 𝕜)
    (F₁ := ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (F₂ := ContinuousMultilinearMap 𝕜 (fun _ : Fin q => F) 𝕜)
    (E₁ := Bundle.continuousMultilinearMap 𝕜 s F E)
    (E₂ := Bundle.continuousMultilinearMap 𝕜 q F E)

section BundleEquiv

open Bundle.continuousMultilinearMap

noncomputable def multilinearTensorFiberwiseEquiv (s q : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 (s + q) F E x ≃ₗ[𝕜]
    TensorProduct 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (Bundle.continuousMultilinearMap 𝕜 q F E x) :=
  (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) (s + q) x).toLinearEquiv.trans
    ((modelFromTensorEquiv (Module.finBasis 𝕜 F) s q).symm.trans
      (TensorProduct.congr
        (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) s x).symm.toLinearEquiv
        (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) q x).symm.toLinearEquiv))

theorem multilinearTensorFiberwiseEquiv_symm_eq (s q : ℕ) (x : B)
    (t : TensorProduct 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (Bundle.continuousMultilinearMap 𝕜 q F E x)) :
    (multilinearTensorFiberwiseEquiv s q x).symm t = fromTensor s q x t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul a b =>
    simp only [multilinearTensorFiberwiseEquiv, LinearEquiv.trans_symm,
      LinearEquiv.symm_symm, LinearEquiv.trans_apply]
    simp only [fromTensor, TensorProduct.lift.tmul, productBilinear, LinearMap.mk₂_apply]
    rfl

noncomputable def modelFromTensorCLM (s q : ℕ) :
    ((MLF s) ⊗[𝕜] (MLF q)) →L[𝕜] (MLF (s + q)) :=
  haveI := continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F) s
  haveI := continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F) q
  haveI : FiniteDimensional 𝕜 ((MLF s) ⊗[𝕜] (MLF q)) :=
    Module.Finite.tensorProduct 𝕜 _ _
  (modelFromTensor (𝕜 := 𝕜) (F := F) s q).toContinuousLinearMap

noncomputable def modelToTensorCLM (s q : ℕ) :
    (MLF (s + q)) →L[𝕜] ((MLF s) ⊗[𝕜] (MLF q)) :=
  haveI := continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F) s
  haveI := continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F) q
  haveI : FiniteDimensional 𝕜 ((MLF s) ⊗[𝕜] (MLF q)) :=
    Module.Finite.tensorProduct 𝕜 _ _
  haveI := continuousMultilinearMap_finiteDimensional (𝕜 := 𝕜) (F := F) (s + q)
  LinearMap.toContinuousLinearMap
    (modelFromTensorEquiv (𝕜 := 𝕜) (F := F) (Module.finBasis 𝕜 F) s q).symm.toLinearMap

theorem trivializationAt_multilinearTensorFiberwiseEquiv_eq (s q : ℕ) (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (α : Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) :
    (trivializationAt ((MLF s) ⊗[𝕜] (MLF q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) x₀
      ⟨x, multilinearTensorFiberwiseEquiv s q x α⟩).2 =
    modelToTensorCLM s q
      ((trivializationAt (MLF (s + q))
        (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) x₀
        ⟨x, α⟩).2) := by
  set t := multilinearTensorFiberwiseEquiv s q x α
  have hα : α = fromTensor s q x t := by
    rw [← multilinearTensorFiberwiseEquiv_symm_eq]
    exact ((multilinearTensorFiberwiseEquiv s q x).symm_apply_apply α).symm
  rw [hα]
  exact (triv_toTensor_eq_modelFromTensorEquiv_symm (Module.finBasis 𝕜 F) s q x₀ x hx t).symm

omit [ContMDiffVectorBundle n F E IB] in
theorem multilinearTensorFiberwiseEquiv_smooth
    (_hE : ContMDiffVectorBundle n F E IB) :
    ContMDiff
      (IB.prod 𝓘(𝕜, MLF (s + q)))
      (IB.prod 𝓘(𝕜, (MLF s) ⊗[𝕜] (MLF q)))
      n
      (fun p : TotalSpace (MLF (s + q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) =>
        (⟨p.1, multilinearTensorFiberwiseEquiv s q p.1 p.2⟩ :
          TotalSpace ((MLF s) ⊗[𝕜] (MLF q))
            (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                       Bundle.continuousMultilinearMap 𝕜 q F E x))) := by
  let _ := _hE
  let := _hE
  have : ContMDiffVectorBundle n
      ((MLF s) ⊗[𝕜] (MLF q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) IB := inferInstance
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiff_proj
      (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x)).contMDiffAt
  · have h_fiber : ContMDiffAt
        (IB.prod 𝓘(𝕜, MLF (s + q)))
        𝓘(𝕜, MLF (s + q)) n
        (fun p => (trivializationAt (MLF (s + q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x) p₀.proj p).2)
        p₀ :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine ((contMDiffAt_const (c := modelToTensorCLM s q)).clm_apply
        h_fiber).congr_of_eventuallyEq ?_
    filter_upwards [
      ((trivializationAt F E p₀.proj).open_baseSet.preimage
        (FiberBundle.continuous_proj _ _)).mem_nhds
        (mem_baseSet_trivializationAt F E p₀.proj)
    ] with p hp
    exact trivializationAt_multilinearTensorFiberwiseEquiv_eq s q p₀.proj p.proj hp p.snd

omit [ContMDiffVectorBundle n F E IB] in
theorem multilinearTensorFiberwiseEquiv_symm_smooth
    (_hE : ContMDiffVectorBundle n F E IB) :
    ContMDiff
      (IB.prod 𝓘(𝕜, (MLF s) ⊗[𝕜] (MLF q)))
      (IB.prod 𝓘(𝕜, MLF (s + q)))
      n
      (fun p : TotalSpace ((MLF s) ⊗[𝕜] (MLF q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                     Bundle.continuousMultilinearMap 𝕜 q F E x) =>
        (⟨p.1, (multilinearTensorFiberwiseEquiv s q p.1).symm p.2⟩ :
          TotalSpace (MLF (s + q))
            (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x))) := by
  let _ := _hE
  let := _hE
  let : NormedAddCommGroup ((MLF s) ⊗[𝕜] (MLF q)) :=
    Bundle.TensorProduct.instNormedAddCommGroupTensor
  let : NormedSpace 𝕜 ((MLF s) ⊗[𝕜] (MLF q)) :=
    Bundle.TensorProduct.instNormedSpaceModelTensor
  have : ContMDiffVectorBundle n
      ((MLF s) ⊗[𝕜] (MLF q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) IB := inferInstance
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact (contMDiff_proj
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x)).contMDiffAt
  · have h_fiber : ContMDiffAt
        (IB.prod 𝓘(𝕜, (MLF s) ⊗[𝕜] (MLF q)))
        𝓘(𝕜, (MLF s) ⊗[𝕜] (MLF q)) n
        (fun p => (trivializationAt ((MLF s) ⊗[𝕜] (MLF q))
          (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                     Bundle.continuousMultilinearMap 𝕜 q F E x) p₀.proj p).2)
        p₀ :=
      (contMDiffAt_totalSpace.mp contMDiffAt_id).2
    refine ((contMDiffAt_const (c := modelFromTensorCLM s q)).clm_apply
        h_fiber).congr_of_eventuallyEq ?_
    filter_upwards [
      ((trivializationAt F E p₀.proj).open_baseSet.preimage
        (FiberBundle.continuous_proj _ _)).mem_nhds
        (mem_baseSet_trivializationAt F E p₀.proj)
    ] with p hp
    rw [multilinearTensorFiberwiseEquiv_symm_eq]
    exact triv_fromTensor_eq_modelFromTensor s q p₀.proj p.proj hp p.snd

noncomputable def multilinearBundleTensorProductEquiv :
    ContMDiffVectorBundleEquiv 𝕜 IB n
      (MLF (s + q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 (s + q) F E x)
      ((MLF s) ⊗[𝕜] (MLF q))
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) :=
  ContMDiffVectorBundleEquiv.ofFiberwiseLinearEquiv
    (fun x => multilinearTensorFiberwiseEquiv s q x)
    (multilinearTensorFiberwiseEquiv_smooth n inferInstance)
    (multilinearTensorFiberwiseEquiv_symm_smooth n inferInstance)

noncomputable def toTensorProduct
    (α : MultilinearSection 𝕜 F IB E n (s + q)) :
    ContMDiffSection IB ((MLF s) ⊗[𝕜] (MLF q)) n
      (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                 Bundle.continuousMultilinearMap 𝕜 q F E x) :=
  ⟨fun x => multilinearTensorFiberwiseEquiv s q x (α x),
   ((multilinearTensorFiberwiseEquiv_smooth n inferInstance).comp α.contMDiff).congr fun _ => rfl⟩

noncomputable def fromTensorProduct
    (γ : ContMDiffSection IB ((MLF s) ⊗[𝕜] (MLF q)) n
            (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                       Bundle.continuousMultilinearMap 𝕜 q F E x)) :
    MultilinearSection 𝕜 F IB E n (s + q) :=
  ⟨fun x => (multilinearTensorFiberwiseEquiv s q x).symm (γ x),
   ((multilinearTensorFiberwiseEquiv_symm_smooth n inferInstance).comp γ.contMDiff).congr fun _
     => rfl⟩

theorem fromTensorProduct_toTensorProduct
    (α : MultilinearSection 𝕜 F IB E n (s + q)) (x : B) :
    (fromTensorProduct n (toTensorProduct n α)).1 x = α x :=
  (multilinearTensorFiberwiseEquiv s q x).symm_apply_apply (α x)

theorem toTensorProduct_fromTensorProduct
    (γ : ContMDiffSection IB ((MLF s) ⊗[𝕜] (MLF q)) n
            (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                       Bundle.continuousMultilinearMap 𝕜 q F E x))
    (x : B) :
    (toTensorProduct n (fromTensorProduct n γ)).1 x = γ x :=
  (multilinearTensorFiberwiseEquiv s q x).apply_symm_apply (γ x)

theorem toTensorProduct_add
    (α β : MultilinearSection 𝕜 F IB E n (s + q)) (x : B) :
    (toTensorProduct n (α + β)).1 x =
    (toTensorProduct n α).1 x + (toTensorProduct n β).1 x :=
  map_add _ (α x) (β x)

theorem toTensorProduct_smulByFun
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (α : MultilinearSection 𝕜 F IB E n (s + q)) (x : B) :
    (toTensorProduct n (smulByFun n φ hφ α)).1 x =
    φ x • (toTensorProduct n α).1 x :=
  map_smul _ (φ x) (α x)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem fromTensorProduct_add
    (γ₁ γ₂ : ∀ x : B, Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                        Bundle.continuousMultilinearMap 𝕜 q F E x) (x : B) :
    fromTensor s q x (γ₁ x + γ₂ x) = fromTensor s q x (γ₁ x) + fromTensor s q x (γ₂ x) :=
  map_add _ _ _

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem fromTensorProduct_smul
    (c : 𝕜) (γ : ∀ x : B, Bundle.continuousMultilinearMap 𝕜 s F E x ⊗[𝕜]
                    Bundle.continuousMultilinearMap 𝕜 q F E x) (x : B) :
    fromTensor s q x (c • γ x) = c • fromTensor s q x (γ x) :=
  (fromTensor s q x).map_smul c (γ x)

end BundleEquiv

end TensorProductInstances

end DifferentialGeometry.MultilinearSection

end
end
-- ====== end DifferentialGeometry/Tensor/Multilinear/Bundle/TensorProduct.lean ======
