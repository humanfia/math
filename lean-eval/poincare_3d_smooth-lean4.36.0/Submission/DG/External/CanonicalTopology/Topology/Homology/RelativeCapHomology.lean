-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapProduct.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapHomology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Isomorphisms
import Submission.DG.External.CanonicalTopology.Topology.Homology.CapProduct
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.CapHomology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapProduct.lean ======
section


section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private local instance quotientIntegerModule (M : Type*) [AddCommGroup M]
    [Module ℤ M] (S : Submodule ℤ M) : Module ℤ (M ⧸ S) :=
  Submodule.Quotient.module S

private theorem integralRelativeCapProduct_ker (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) :
    LinearMap.ker ((integralRelativeChainSequence A).g.f (k + m)).hom ≤
      LinearMap.ker (((integralRelativeChainSequence A).g.f m).hom.comp
        (integralSingularCapProduct k m φ)) := by
  intro c hc
  change (integralRelativeChainSequence A).g.f (k + m) c = 0 at hc
  obtain ⟨b, rfl⟩ := (chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c).1 hc
  have h := LinearMap.congr_fun
    (integralSingularCapProduct_natural k m (singularSubspaceInclusion A) φ) b
  change (integralSingularChainMap (singularSubspaceInclusion A)).f m
    (integralSingularCapProduct k m
      (integralSingularCochainPullback k (singularSubspaceInclusion A) φ) b) =
        integralSingularCapProduct k m φ
          ((integralSingularChainMap (singularSubspaceInclusion A)).f (k + m) b) at h
  change (integralRelativeChainSequence A).g.f m
    (integralSingularCapProduct k m φ
      ((integralSingularChainMap (singularSubspaceInclusion A)).f (k + m) b)) = 0
  rw [← h]
  exact (chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion A)) m _).2 ⟨_, rfl⟩

private def integralRelativeCapProductLinear (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) :
    (integralRelativeChains A).X (k + m) →ₗ[ℤ] (integralRelativeChains A).X m :=
  (LinearMap.ker ((integralRelativeChainSequence A).g.f (k + m)).hom).liftQ
      (((integralRelativeChainSequence A).g.f m).hom.comp
        (integralSingularCapProduct k m φ)) (integralRelativeCapProduct_ker A k m φ) |>.comp
    ((((integralRelativeChainSequence A).g.f (k + m)).hom.quotKerEquivOfSurjective
      (chainCokernelπ_surjective _ (k + m))).symm.toLinearMap)

private theorem integralRelativeCapProductLinear_π (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) (c : (integralSingularChains X).X (k + m)) :
    integralRelativeCapProductLinear A k m φ ((integralRelativeChainSequence A).g.f (k + m) c) =
      (integralRelativeChainSequence A).g.f m (integralSingularCapProduct k m φ c) := by
  let π := ((integralRelativeChainSequence A).g.f (k + m)).hom
  let ψ := ((integralRelativeChainSequence A).g.f m).hom.comp
    (integralSingularCapProduct k m φ)
  exact congrArg (π.ker.liftQ ψ (integralRelativeCapProduct_ker A k m φ))
    (LinearMap.quotKerEquivOfSurjective_symm_apply π
      (chainCokernelπ_surjective _ (k + m)) c)

def integralRelativeCapProduct (A : Set X) (k m : ℕ) :
    integralSingularCochain k X →ₗ[ℤ]
      (integralRelativeChains A).X (k + m) →ₗ[ℤ] (integralRelativeChains A).X m :=
  AddMonoidHom.toIntLinearMap
    { toFun := integralRelativeCapProductLinear A k m
      map_zero' := by
        apply LinearMap.ext
        intro c
        obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
          (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
        change integralRelativeCapProductLinear A k m 0
          ((integralRelativeChainSequence A).g.f (k + m) b) = 0
        rw [integralRelativeCapProductLinear_π, map_zero, LinearMap.zero_apply]
        exact map_zero ((integralRelativeChainSequence A).g.f m).hom
      map_add' := fun φ ψ => by
        apply LinearMap.ext
        intro c
        obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
          (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
        change integralRelativeCapProductLinear A k m (φ + ψ)
          ((integralRelativeChainSequence A).g.f (k + m) b) =
            integralRelativeCapProductLinear A k m φ
              ((integralRelativeChainSequence A).g.f (k + m) b) +
            integralRelativeCapProductLinear A k m ψ
              ((integralRelativeChainSequence A).g.f (k + m) b)
        rw [integralRelativeCapProductLinear_π, integralRelativeCapProductLinear_π,
          integralRelativeCapProductLinear_π, map_add, LinearMap.add_apply]
        exact map_add ((integralRelativeChainSequence A).g.f m).hom _ _ }

theorem integralRelativeCapProduct_π (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) (c : (integralSingularChains X).X (k + m)) :
    integralRelativeCapProduct A k m φ ((integralRelativeChainSequence A).g.f (k + m) c) =
      (integralRelativeChainSequence A).g.f m (integralSingularCapProduct k m φ c) :=
  integralRelativeCapProductLinear_π A k m φ c

end DifferentialGeometry.Topology

end
end

section
noncomputable section

open CategoryTheory

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem integralRelativeChainMap_projection (n : ℕ) (f : ContinuousMap X Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (c : (integralSingularChains X).X n) :
    (integralRelativeChainMap f hf).f n ((integralRelativeChainSequence A).g.f n c) =
      (integralRelativeChainSequence B).g.f n ((integralSingularChainMap f).f n c) :=
  (congrArg (fun h : integralSingularChains X ⟶ integralRelativeChains B => h.f n c)
    (integralRelativeSequenceMap f hf).comm₂₃).symm

theorem integralRelativeCapProduct_natural (k m : ℕ) (f : ContinuousMap X Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (φ : integralSingularCochain k Y) :
    ((integralRelativeChainMap f hf).f m).hom.comp
        (integralRelativeCapProduct A k m (integralSingularCochainPullback k f φ)) =
      (integralRelativeCapProduct B k m φ).comp ((integralRelativeChainMap f hf).f (k + m)).hom := by
  apply LinearMap.ext
  intro c
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
  change (integralRelativeChainMap f hf).f m
    (integralRelativeCapProduct A k m (integralSingularCochainPullback k f φ)
      ((integralRelativeChainSequence A).g.f (k + m) b)) =
    integralRelativeCapProduct B k m φ ((integralRelativeChainMap f hf).f (k + m)
      ((integralRelativeChainSequence A).g.f (k + m) b))
  rw [integralRelativeCapProduct_π, integralRelativeChainMap_projection,
    integralRelativeChainMap_projection, integralRelativeCapProduct_π]
  exact congrArg ((integralRelativeChainSequence B).g.f m)
    (LinearMap.congr_fun (integralSingularCapProduct_natural k m f φ) b)

private theorem integralRelativeProjection_d (A : Set X) (i j : ℕ)
    (c : (integralSingularChains X).X i) :
    (integralRelativeChains A).d i j ((integralRelativeChainSequence A).g.f i c) =
      (integralRelativeChainSequence A).g.f j ((integralSingularChains X).d i j c) :=
  congrArg (fun h : (integralSingularChains X).X i ⟶ (integralRelativeChains A).X j => h c)
    ((integralRelativeChainSequence A).g.comm i j)

private theorem integralRelativeProjection_XIsoOfEq (A : Set X) {i j : ℕ} (h : i = j)
    (c : (integralSingularChains X).X i) :
    ((integralRelativeChains A).XIsoOfEq h).hom ((integralRelativeChainSequence A).g.f i c) =
      (integralRelativeChainSequence A).g.f j (((integralSingularChains X).XIsoOfEq h).hom c) :=
  congrArg (fun g : (integralSingularChains X).X i ⟶ (integralRelativeChains A).X j => g c)
    (HomologicalComplex.XIsoOfEq_hom_naturality (integralRelativeChainSequence A).g h)

theorem integralRelativeCapProduct_boundary (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) (c : (integralRelativeChains A).X (k + m + 1)) :
    integralRelativeCapProduct A k m φ ((integralRelativeChains A).d (k + m + 1) (k + m) c) =
      integralRelativeCapProduct A (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
        (((integralRelativeChains A).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c) +
      (-1 : ℤ) ^ k • (integralRelativeChains A).d (m + 1) m
        (integralRelativeCapProduct A k (m + 1) φ c) := by
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m + 1) c
  change integralRelativeCapProduct A k m φ ((integralRelativeChains A).d (k + m + 1) (k + m)
      ((integralRelativeChainSequence A).g.f (k + m + 1) b)) = _
  erw [integralRelativeProjection_d, integralRelativeCapProduct_π,
    integralRelativeProjection_XIsoOfEq, integralRelativeCapProduct_π,
    integralRelativeCapProduct_π, integralRelativeProjection_d]
  have h := LinearMap.congr_fun (integralSingularCapProduct_boundary k m φ) b
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (integralSingularChains X).X m) b)
    ((-1 : ℤ) ^ k) (((integralSingularChains X).d (m + 1) m).hom.comp
      (integralSingularCapProduct k (m + 1) φ))
  have hpoint := h.trans (congrArg (fun z =>
    integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom b) + z) heval)
  let π : (integralSingularChains X).X m →ₗ[ℤ] (integralRelativeChains A).X m :=
    ((integralRelativeChainSequence A).g.f m).hom
  have hp := congrArg π hpoint
  rw [map_add, map_zsmul] at hp
  exact hp

end DifferentialGeometry.Topology

end
end

section
noncomputable section

open CategoryTheory

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralRelativeCapProduct_augmentation (A : Set X) (m : ℕ) :
    integralRelativeCapProduct A 0 m
        ((ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
          integralSingularAugmentation) =
      (((integralRelativeChains A).XIsoOfEq (Nat.zero_add m)).hom.hom) := by
  apply LinearMap.ext
  intro c
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (0 + m) c
  change integralRelativeCapProduct A 0 m _
    ((integralRelativeChainSequence A).g.f (0 + m) b) =
      ((integralRelativeChains A).XIsoOfEq (Nat.zero_add m)).hom
        ((integralRelativeChainSequence A).g.f (0 + m) b)
  rw [integralRelativeCapProduct_π, integralRelativeProjection_XIsoOfEq]
  exact congrArg ((integralRelativeChainSequence A).g.f m)
    (LinearMap.congr_fun (integralSingularCapProduct_augmentation m) b)

theorem integralRelativeCapProduct_boundary_eq_zero (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) (hφ : integralSingularCoboundary X k (k + 1) φ = 0)
    (c : (integralRelativeChains A).X (k + m + 1))
    (hc : (integralRelativeChains A).d (k + m + 1) (k + m) c = 0) :
    (integralRelativeChains A).d (m + 1) m
      (integralRelativeCapProduct A k (m + 1) φ c) = 0 := by
  have h := integralRelativeCapProduct_boundary A k m φ c
  rw [hc, hφ, map_zero, map_zero, LinearMap.zero_apply, zero_add] at h
  rcases Nat.even_or_odd k with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using h.symm
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_eq_zero] using h.symm

end DifferentialGeometry.Topology

end
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapProduct.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapHomology.lean ======
section


noncomputable section

open CategoryTheory

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private local instance capIntegerComm (M : Type*) [AddCommGroup M] [h : Module ℤ M] :
    @SMulCommClass ℤ ℤ M h.toSMul h.toSMul :=
  @smulCommClass_self ℤ M inferInstance h.toMulAction

private local instance capIntegerLinearModule (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N] :
    Module ℤ (M →ₗ[ℤ] N) := LinearMap.module

private local instance integralRelativeCycle_module (A : Set X) (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralRelativeChains A).sc n).g.hom) :=
  (LinearMap.ker ((integralRelativeChains A).sc n).g.hom).module

private local instance capCocycle_module (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralSingularCochains X).sc n).g.hom) :=
  (LinearMap.ker ((integralSingularCochains X).sc n).g.hom).module

private theorem cap_cocycle_closed (k : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains X).sc k).g.hom) :
    integralSingularCoboundary X k (k + 1) φ.val = 0 := by
  have h := φ.property
  change integralSingularCoboundary X k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem relative_cap_cycle (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains X).sc k).g.hom)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    integralRelativeCapProduct A k m φ.val c.val ∈
      LinearMap.ker ((integralRelativeChains A).sc m).g.hom := by
  change (integralRelativeChains A).d m ((ComplexShape.down ℕ).next m)
    (integralRelativeCapProduct A k m φ.val c.val) = 0
  cases m with
  | zero =>
    rw [ChainComplex.next_nat_zero, (integralRelativeChains A).shape 0 0 (by simp)]
    rfl
  | succ m =>
    rw [ChainComplex.next_nat_succ]
    apply integralRelativeCapProduct_boundary_eq_zero A k m φ.val (cap_cocycle_closed k φ)
    have hc := c.property
    change (integralRelativeChains A).d (k + m + 1)
      ((ComplexShape.down ℕ).next (k + m + 1)) c.val = 0 at hc
    rwa [ChainComplex.next_nat_succ] at hc

def integralRelativeCapCycleMap (A : Set X) (k m : ℕ) :
    LinearMap.ker ((integralSingularCochains X).sc k).g.hom →ₗ[ℤ]
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom →ₗ[ℤ]
        LinearMap.ker ((integralRelativeChains A).sc m).g.hom := by
  let badd : ((integralSingularCochains X).sc k).X₂ →+
      (((integralRelativeChains A).sc (k + m)).X₂ →ₗ[ℤ]
        ((integralRelativeChains A).sc m).X₂) :=
    { toFun := fun φ => integralRelativeCapProduct A k m φ
      map_zero' := (integralRelativeCapProduct A k m).toAddMonoidHom.map_zero
      map_add' := (integralRelativeCapProduct A k m).toAddMonoidHom.map_add }
  let β : ((integralSingularCochains X).sc k).X₂ →ₗ[ℤ]
      ((integralRelativeChains A).sc (k + m)).X₂ →ₗ[ℤ]
        ((integralRelativeChains A).sc m).X₂ :=
    { toFun := badd
      map_add' := badd.map_add
      map_smul' := fun z φ => by
        simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul badd ℤ ℤ z φ }
  exact (β.compl₁₂
    (LinearMap.ker ((integralSingularCochains X).sc k).g.hom).subtype
    (LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom).subtype).codRestrict₂
      (LinearMap.ker ((integralRelativeChains A).sc m).g.hom).subtype
      Subtype.val_injective (fun φ c => ⟨⟨_, relative_cap_cycle A k m φ c⟩, rfl⟩)

theorem integralRelativeCapCycleMap_apply (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains X).sc k).g.hom)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    (integralRelativeCapCycleMap A k m φ c).val = integralRelativeCapProduct A k m φ.val c.val := by
  unfold integralRelativeCapCycleMap
  exact LinearMap.codRestrict₂_apply (R := ℤ) _
    (LinearMap.ker ((integralRelativeChains A).sc m).g.hom).subtype _ _ φ c

private def relativeCapCycleClasses (A : Set X) (k m : ℕ) :
    LinearMap.ker ((integralSingularCochains X).sc k).g.hom →ₗ[ℤ]
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom →ₗ[ℤ]
        integralRelativeHomology m A :=
  (integralRelativeCapCycleMap A k m).compr₂ₛₗ (moduleHomologyClass ((integralRelativeChains A).sc m))

private theorem chain_homology_class_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (c : LinearMap.ker (K.sc n).g.hom) :
    moduleHomologyClass (K.sc n) c = 0 ↔ ∃ b : K.X (n + 1), K.d (n + 1) n b = c.val := by
  have h := moduleHomologyClass_eq_zero_iff (K.sc n) c
  change (_ ↔ ∃ b : K.X ((ComplexShape.down ℕ).prev n),
    K.d ((ComplexShape.down ℕ).prev n) n b = c.val) at h
  exact h.trans (congrArg (fun i => ∃ b : K.X i, K.d i n b = c.val)
    (ChainComplex.prev ℕ n)).to_iff

private theorem relative_cap_boundary_is_boundary (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) (hφ : integralSingularCoboundary X k (k + 1) φ = 0)
    (c : (integralRelativeChains A).X (k + m + 1)) :
    ∃ b : (integralRelativeChains A).X (m + 1),
      (integralRelativeChains A).d (m + 1) m b =
        integralRelativeCapProduct A k m φ
          ((integralRelativeChains A).d (k + m + 1) (k + m) c) := by
  refine ⟨(-1 : ℤ) ^ k • integralRelativeCapProduct A k (m + 1) φ c, ?_⟩
  rw [map_zsmul, integralRelativeCapProduct_boundary, hφ, map_zero,
    LinearMap.zero_apply, zero_add]

private theorem relative_cap_coboundary_is_boundary (A : Set X) (k m : ℕ)
    (φ : integralSingularCochain k X) (c : (integralRelativeChains A).X (k + m + 1))
    (hc : (integralRelativeChains A).d (k + m + 1) (k + m) c = 0) :
    ∃ b : (integralRelativeChains A).X (m + 1),
      (integralRelativeChains A).d (m + 1) m b =
        integralRelativeCapProduct A (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
          (((integralRelativeChains A).XIsoOfEq
            (show k + m + 1 = (k + 1) + m by omega)).hom c) := by
  have h := integralRelativeCapProduct_boundary A k m φ c
  rw [hc, map_zero] at h
  refine ⟨-((-1 : ℤ) ^ k • integralRelativeCapProduct A k (m + 1) φ c), ?_⟩
  rw [map_neg, map_zsmul]
  exact (eq_neg_iff_add_eq_zero.mpr h.symm).symm

private theorem relativeCapCycleClasses_boundary_right (A : Set X) (k m : ℕ)
    (b : ((integralRelativeChains A).sc (k + m)).X₁) :
    (relativeCapCycleClasses A k m).flip
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b) = 0 := by
  apply LinearMap.ext
  intro φ
  change moduleHomologyClass ((integralRelativeChains A).sc m)
    (integralRelativeCapCycleMap A k m φ (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b)) = 0
  apply (chain_homology_class_eq_zero_iff (integralRelativeChains A) m _).2
  rw [integralRelativeCapCycleMap_apply]
  let b' := ((integralRelativeChains A).xPrevIso
    (i := k + m + 1) (j := k + m) rfl).hom b
  have hb : (integralRelativeChains A).d (k + m + 1) (k + m) b' =
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b).val := by
    change _ = (integralRelativeChains A).dTo (k + m) b
    rw [(integralRelativeChains A).dTo_eq (i := k + m + 1) rfl]
    rfl
  obtain ⟨a, ha⟩ := relative_cap_boundary_is_boundary A k m φ.val
    (cap_cocycle_closed k φ) b'
  exact ⟨a, ha.trans (congrArg (integralRelativeCapProduct A k m φ.val) hb)⟩

private theorem relativeCapCycleClasses_boundary_left (A : Set X) (k m : ℕ)
    (ψ : ((integralSingularCochains X).sc k).X₁) :
    relativeCapCycleClasses A k m
      (((integralSingularCochains X).sc k).moduleCatToCycles ψ) = 0 := by
  cases k with
  | zero =>
    have hzero : ((integralSingularCochains X).sc 0).moduleCatToCycles ψ = 0 := by
      apply Subtype.ext
      change (integralSingularCochains X).dTo 0 ψ = 0
      rw [(integralSingularCochains X).dTo_eq_zero (by
        rw [CochainComplex.prev_nat_zero]
        simp)]
      rfl
    rw [hzero, map_zero]
  | succ k =>
    apply LinearMap.ext
    intro c
    change moduleHomologyClass ((integralRelativeChains A).sc m)
      (integralRelativeCapCycleMap A (k + 1) m
        (((integralSingularCochains X).sc (k + 1)).moduleCatToCycles ψ) c) = 0
    apply (chain_homology_class_eq_zero_iff (integralRelativeChains A) m _).2
    rw [integralRelativeCapCycleMap_apply]
    let ψ' := ((integralSingularCochains X).xPrevIso (i := k) (j := k + 1) rfl).hom ψ
    have hψ : integralSingularCoboundary X k (k + 1) ψ' =
        (((integralSingularCochains X).sc (k + 1)).moduleCatToCycles ψ).val := by
      change (integralSingularCochains X).d k (k + 1) ψ' =
        (integralSingularCochains X).dTo (k + 1) ψ
      rw [(integralSingularCochains X).dTo_eq (i := k) rfl]
      rfl
    let h : k + m + 1 = (k + 1) + m := by omega
    let ι := (integralRelativeChains A).XIsoOfEq h
    let c' := ι.inv c.val
    have hn : (ComplexShape.down ℕ).next ((k + 1) + m) = k + m := by
      rw [← h, ChainComplex.next_nat_succ]
    have hc := c.property
    change (integralRelativeChains A).d ((k + 1) + m)
      ((ComplexShape.down ℕ).next ((k + 1) + m)) c.val = 0 at hc
    rw [hn] at hc
    have hc' : (integralRelativeChains A).d (k + m + 1) (k + m) c' = 0 := by
      have heq := congrArg (fun f : (integralRelativeChains A).X ((k + 1) + m) ⟶
        (integralRelativeChains A).X (k + m) => f c.val)
        ((integralRelativeChains A).XIsoOfEq_inv_comp_d h (k + m))
      exact heq.trans hc
    have hback : ι.hom c' = c.val := by
      change (ι.inv ≫ ι.hom) c.val = c.val
      rw [Iso.inv_hom_id]
      rfl
    obtain ⟨b, hb⟩ := relative_cap_coboundary_is_boundary A k m ψ' c' hc'
    refine ⟨b, hb.trans ?_⟩
    change integralRelativeCapProduct A (k + 1) m
      (integralSingularCoboundary X k (k + 1) ψ') (ι.hom c') = _
    rw [hback, hψ]

private local instance relativeCapQuotientModule (M : Type*) [AddCommGroup M]
    [Module ℤ M] (S : Submodule ℤ M) : Module ℤ (M ⧸ S) :=
  Submodule.Quotient.module S

private def relativeCapQuotientPairing (A : Set X) (k m : ℕ) :
    (LinearMap.ker ((integralSingularCochains X).sc k).g.hom ⧸
      LinearMap.range ((integralSingularCochains X).sc k).moduleCatToCycles) →ₗ[ℤ]
        (LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom ⧸
          LinearMap.range ((integralRelativeChains A).sc (k + m)).moduleCatToCycles) →ₗ[ℤ]
            integralRelativeHomology m A := by
  let S := (integralSingularCochains X).sc k
  let T := (integralRelativeChains A).sc (k + m)
  let β := relativeCapCycleClasses A k m
  have hS : LinearMap.range S.moduleCatToCycles ≤ β.ker := by
    rintro φ ⟨ψ, rfl⟩
    exact relativeCapCycleClasses_boundary_left A k m ψ
  have hT : LinearMap.range T.moduleCatToCycles ≤ β.flip.ker := by
    rintro c ⟨b, rfl⟩
    exact relativeCapCycleClasses_boundary_right A k m b
  exact β.liftQ₂ (LinearMap.range S.moduleCatToCycles)
    (LinearMap.range T.moduleCatToCycles) hS hT

def integralRelativeCohomologyCapProduct (A : Set X) (k m : ℕ) :
    integralSingularCohomology k X →ₗ[ℤ]
      integralRelativeHomology (k + m) A →ₗ[ℤ] integralRelativeHomology m A :=
  ((relativeCapQuotientPairing A k m).compl₂
    ((integralRelativeChains A).sc (k + m)).moduleCatHomologyIso.hom.hom).comp
      ((integralSingularCochains X).sc k).moduleCatHomologyIso.hom.hom

theorem integralRelativeCohomologyCapProduct_class (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains X).sc k).g.hom)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    integralRelativeCohomologyCapProduct A k m
        (moduleHomologyClass ((integralSingularCochains X).sc k) φ)
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c) =
      moduleHomologyClass ((integralRelativeChains A).sc m) (integralRelativeCapCycleMap A k m φ c) :=
  congrArg₂ (fun a b => relativeCapQuotientPairing A k m a b)
    (moduleHomologyClass_quotient ((integralSingularCochains X).sc k) φ)
    (moduleHomologyClass_quotient ((integralRelativeChains A).sc (k + m)) c)

variable {Y : Type u} [TopologicalSpace Y]

theorem integralRelativeCohomologyCapProduct_natural (k m : ℕ)
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (φ : integralSingularCohomology k Y) (c : integralRelativeHomology (k + m) A) :
    integralRelativeHomologyMap m f hf
        (integralRelativeCohomologyCapProduct A k m (integralSingularCohomologyMap k f φ) c) =
      integralRelativeCohomologyCapProduct B k m φ
        (integralRelativeHomologyMap (k + m) f hf c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains Y).sc k) φ
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m)) c
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.up ℕ) k).map
    (integralSingularCochainMap f)
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ)
    (k + m)).map (integralRelativeChainMap f hf)
  let R := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map
    (integralRelativeChainMap f hf)
  have hφ : integralSingularCohomologyMap k f
      (moduleHomologyClass ((integralSingularCochains Y).sc k) φ) =
      moduleHomologyClass ((integralSingularCochains X).sc k) (moduleCycleMap P φ) :=
    moduleHomologyClass_map P φ
  have hc : integralRelativeHomologyMap (k + m) f hf
      (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c) =
      moduleHomologyClass ((integralRelativeChains B).sc (k + m)) (moduleCycleMap Q c) :=
    moduleHomologyClass_map Q c
  rw [hφ, hc]
  erw [integralRelativeCohomologyCapProduct_class, integralRelativeCohomologyCapProduct_class]
  have hout := moduleHomologyClass_map R (integralRelativeCapCycleMap A k m (moduleCycleMap P φ) c)
  change integralRelativeHomologyMap m f hf _ = _ at hout
  erw [hout]
  congr 1
  apply Subtype.ext
  change (integralRelativeChainMap f hf).f m (integralRelativeCapCycleMap A k m (moduleCycleMap P φ) c).val = _
  rw [integralRelativeCapCycleMap_apply, integralRelativeCapCycleMap_apply]
  change (integralRelativeChainMap f hf).f m
    (integralRelativeCapProduct A k m (integralSingularCochainPullback k f φ.val) c.val) =
      integralRelativeCapProduct B k m φ.val ((integralRelativeChainMap f hf).f (k + m) c.val)
  exact congrArg (fun L : (integralRelativeChains A).X (k + m) →ₗ[ℤ]
    (integralRelativeChains B).X m => L c.val) (integralRelativeCapProduct_natural k m f hf φ.val)

private theorem relativeHomologyClass_transport (A : Set X) {i j : ℕ} (h : i = j)
    (c : LinearMap.ker ((integralRelativeChains A).sc i).g.hom) :
    (eqToHom (congrArg (fun n => integralRelativeHomology n A) h))
        (moduleHomologyClass ((integralRelativeChains A).sc i) c) =
      moduleHomologyClass ((integralRelativeChains A).sc j)
        ⟨((integralRelativeChains A).XIsoOfEq h).hom c.val, by subst j; exact c.property⟩ := by
  subst j
  rfl

theorem integralRelativeCohomologyCapProduct_unit (A : Set X) (m : ℕ)
    (c : integralRelativeHomology (0 + m) A) :
    integralRelativeCohomologyCapProduct A 0 m (integralSingularCohomologyUnit X) c =
      (eqToHom (congrArg (fun n => integralRelativeHomology n A) (Nat.zero_add m))) c := by
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (0 + m)) c
  unfold integralSingularCohomologyUnit
  rw [integralRelativeCohomologyCapProduct_class, relativeHomologyClass_transport A (Nat.zero_add m)]
  congr 1
  apply Subtype.ext
  rw [integralRelativeCapCycleMap_apply]
  change integralRelativeCapProduct A 0 m
    ((ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
      integralSingularAugmentation) c.val = _
  rw [integralRelativeCapProduct_augmentation]

theorem integralRelativeCohomologyCapProduct_absoluteToRelative (A : Set X) (k m : ℕ)
    (φ : integralSingularCohomology k X) (c : integralSingularHomology (k + m) X) :
    integralRelativeCohomologyCapProduct A k m φ (integralAbsoluteToRelative (k + m) A c) =
      integralAbsoluteToRelative m A (integralSingularCohomologyCapProduct k m φ c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc k) φ
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc (k + m)) c
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ)
    (k + m)).map (integralRelativeChainSequence A).g
  let R := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map
    (integralRelativeChainSequence A).g
  have hc : integralAbsoluteToRelative (k + m) A
      (moduleHomologyClass ((integralSingularChains X).sc (k + m)) c) =
      moduleHomologyClass ((integralRelativeChains A).sc (k + m)) (moduleCycleMap Q c) :=
    moduleHomologyClass_map Q c
  rw [hc]
  erw [integralRelativeCohomologyCapProduct_class, integralSingularCohomologyCapProduct_class]
  have hout := moduleHomologyClass_map R
    (integralSingularCapCycleMap k m φ.val (cap_cocycle_closed k φ) c)
  change integralAbsoluteToRelative m A _ = _ at hout
  erw [hout]
  congr 1
  apply Subtype.ext
  erw [integralRelativeCapCycleMap_apply]
  change integralRelativeCapProduct A k m φ.val ((integralRelativeChainSequence A).g.f (k + m) c.val) =
    (integralRelativeChainSequence A).g.f m _
  exact integralRelativeCapProduct_π A k m φ.val c.val

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapHomology.lean ======
