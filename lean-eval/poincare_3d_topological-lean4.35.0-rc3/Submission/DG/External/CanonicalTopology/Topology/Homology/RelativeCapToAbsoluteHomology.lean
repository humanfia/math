-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapToAbsolute.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapToAbsoluteHomology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeCochains
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeCapHomology
import Mathlib.LinearAlgebra.Quotient.Bilinear

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapToAbsolute.lean ======
section


noncomputable section

open CategoryTheory

universe u

section

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private local instance quotientIntegerModule (M : Type*) [AddCommGroup M]
    [Module ℤ M] (S : Submodule ℤ M) : Module ℤ (M ⧸ S) :=
  Submodule.Quotient.module S

private theorem relative_cochain_pullback_zero (A : Set X) (k : ℕ)
    (φ : (integralRelativeCochains A).X k) :
    integralSingularCochainPullback k (singularSubspaceInclusion A)
      ((integralRelativeCochainInclusion A).f k φ) = 0 := by
  exact congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains A => f.f k φ)
    (integralRelativeCochainInclusion_comp A)

private theorem relative_cochain_cap_ker (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) :
    LinearMap.ker ((integralRelativeChainSequence A).g.f (k + m)).hom ≤
      LinearMap.ker (integralSingularCapProduct k m
        ((integralRelativeCochainInclusion A).f k φ)) := by
  intro c hc
  change (integralRelativeChainSequence A).g.f (k + m) c = 0 at hc
  obtain ⟨b, rfl⟩ := (chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c).1 hc
  have h := LinearMap.congr_fun
    (integralSingularCapProduct_natural k m (singularSubspaceInclusion A)
      ((integralRelativeCochainInclusion A).f k φ)) b
  change (integralSingularChainMap (singularSubspaceInclusion A)).f m
    (integralSingularCapProduct k m
      (integralSingularCochainPullback k (singularSubspaceInclusion A)
        ((integralRelativeCochainInclusion A).f k φ)) b) = _ at h
  rw [relative_cochain_pullback_zero, map_zero, LinearMap.zero_apply, map_zero] at h
  exact h.symm

private def relativeCochainCapLinear (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) :
    (integralRelativeChains A).X (k + m) →ₗ[ℤ] (integralSingularChains X).X m :=
  (LinearMap.ker ((integralRelativeChainSequence A).g.f (k + m)).hom).liftQ
      (integralSingularCapProduct k m ((integralRelativeCochainInclusion A).f k φ))
      (relative_cochain_cap_ker A k m φ) |>.comp
    ((((integralRelativeChainSequence A).g.f (k + m)).hom.quotKerEquivOfSurjective
      (chainCokernelπ_surjective _ (k + m))).symm.toLinearMap)

private theorem relativeCochainCapLinear_π (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) (c : (integralSingularChains X).X (k + m)) :
    relativeCochainCapLinear A k m φ ((integralRelativeChainSequence A).g.f (k + m) c) =
      integralSingularCapProduct k m ((integralRelativeCochainInclusion A).f k φ) c := by
  let π := ((integralRelativeChainSequence A).g.f (k + m)).hom
  let ψ := integralSingularCapProduct k m ((integralRelativeCochainInclusion A).f k φ)
  exact congrArg (π.ker.liftQ ψ (relative_cochain_cap_ker A k m φ))
    (LinearMap.quotKerEquivOfSurjective_symm_apply π
      (chainCokernelπ_surjective _ (k + m)) c)

end DifferentialGeometry.Topology

end

section

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralRelativeCapProductToAbsolute (A : Set X) (k m : ℕ) :
    (integralRelativeCochains A).X k →ₗ[ℤ]
      (integralRelativeChains A).X (k + m) →ₗ[ℤ] (integralSingularChains X).X m := by
  let L : (integralRelativeCochains A).X k →+
      ((integralRelativeChains A).X (k + m) →ₗ[ℤ] (integralSingularChains X).X m) :=
    { toFun := relativeCochainCapLinear A k m
      map_zero' := by
        apply LinearMap.ext
        intro c
        obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
          (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
        change relativeCochainCapLinear A k m 0
          ((integralRelativeChainSequence A).g.f (k + m) b) = 0
        erw [relativeCochainCapLinear_π, map_zero, map_zero, LinearMap.zero_apply]
      map_add' := fun φ ψ => by
        apply LinearMap.ext
        intro c
        obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
          (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
        change relativeCochainCapLinear A k m (φ + ψ)
          ((integralRelativeChainSequence A).g.f (k + m) b) =
            relativeCochainCapLinear A k m φ
              ((integralRelativeChainSequence A).g.f (k + m) b) +
            relativeCochainCapLinear A k m ψ
              ((integralRelativeChainSequence A).g.f (k + m) b)
        erw [relativeCochainCapLinear_π, relativeCochainCapLinear_π,
          relativeCochainCapLinear_π, map_add, map_add, LinearMap.add_apply] }
  refine { toFun := L, map_add' := L.map_add, map_smul' := ?_ }
  intro n φ
  exact (congrArg L (int_smul_eq_zsmul
    (inferInstance : Module ℤ ((integralRelativeCochains A).X k)) n φ)).trans
      (map_zsmul L n φ)

theorem integralRelativeCapProductToAbsolute_π (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) (c : (integralSingularChains X).X (k + m)) :
    integralRelativeCapProductToAbsolute A k m φ ((integralRelativeChainSequence A).g.f (k + m) c) =
      integralSingularCapProduct k m ((integralRelativeCochainInclusion A).f k φ) c :=
  relativeCochainCapLinear_π A k m φ c

theorem integralRelativeCapProductToAbsolute_project (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) (c : (integralRelativeChains A).X (k + m)) :
    (integralRelativeChainSequence A).g.f m (integralRelativeCapProductToAbsolute A k m φ c) =
      integralRelativeCapProduct A k m ((integralRelativeCochainInclusion A).f k φ) c := by
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
  change (integralRelativeChainSequence A).g.f m (integralRelativeCapProductToAbsolute A k m φ
    ((integralRelativeChainSequence A).g.f (k + m) b)) = _
  erw [integralRelativeCapProductToAbsolute_π, integralRelativeCapProduct_π]

theorem integralRelativeCapProductToAbsolute_natural (k m : ℕ) (f : ContinuousMap X Y)
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (φ : (integralRelativeCochains B).X k) :
    ((integralSingularChainMap f).f m).hom.comp
        (integralRelativeCapProductToAbsolute A k m ((integralRelativeCochainMap f hf).f k φ)) =
      (integralRelativeCapProductToAbsolute B k m φ).comp
        ((integralRelativeChainMap f hf).f (k + m)).hom := by
  apply LinearMap.ext
  intro c
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m) c
  have hπ : (integralRelativeChainMap f hf).f (k + m)
      ((integralRelativeChainSequence A).g.f (k + m) b) =
        (integralRelativeChainSequence B).g.f (k + m) ((integralSingularChainMap f).f (k + m) b) :=
    (congrArg (fun h : integralSingularChains X ⟶ integralRelativeChains B => h.f (k + m) b)
      (integralRelativeSequenceMap f hf).comm₂₃).symm
  have hφ : (integralRelativeCochainInclusion A).f k ((integralRelativeCochainMap f hf).f k φ) =
      integralSingularCochainPullback k f ((integralRelativeCochainInclusion B).f k φ) :=
    congrArg (fun h : integralRelativeCochains B ⟶ integralSingularCochains X => h.f k φ)
      (integralRelativeCochainMap_inclusion f hf)
  change (integralSingularChainMap f).f m (integralRelativeCapProductToAbsolute A k m _
    ((integralRelativeChainSequence A).g.f (k + m) b)) =
      integralRelativeCapProductToAbsolute B k m φ ((integralRelativeChainMap f hf).f (k + m)
        ((integralRelativeChainSequence A).g.f (k + m) b))
  rw [integralRelativeCapProductToAbsolute_π, hπ, integralRelativeCapProductToAbsolute_π, hφ]
  exact LinearMap.congr_fun (integralSingularCapProduct_natural k m f
    ((integralRelativeCochainInclusion B).f k φ)) b

end DifferentialGeometry.Topology

end

section

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralRelativeCapProductToAbsolute_boundary (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) (c : (integralRelativeChains A).X (k + m + 1)) :
    integralRelativeCapProductToAbsolute A k m φ ((integralRelativeChains A).d (k + m + 1) (k + m) c) =
      integralRelativeCapProductToAbsolute A (k + 1) m ((integralRelativeCochains A).d k (k + 1) φ)
        (((integralRelativeChains A).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c) +
      (-1 : ℤ) ^ k • (integralSingularChains X).d (m + 1) m
        (integralRelativeCapProductToAbsolute A k (m + 1) φ c) := by
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (k + m + 1) c
  have hd : (integralRelativeChains A).d (k + m + 1) (k + m)
      ((integralRelativeChainSequence A).g.f (k + m + 1) b) =
        (integralRelativeChainSequence A).g.f (k + m)
          ((integralSingularChains X).d (k + m + 1) (k + m) b) :=
    congrArg (fun h : (integralSingularChains X).X (k + m + 1) ⟶
      (integralRelativeChains A).X (k + m) => h b)
      ((integralRelativeChainSequence A).g.comm (k + m + 1) (k + m))
  have hcast : ((integralRelativeChains A).XIsoOfEq
      (show k + m + 1 = (k + 1) + m by omega)).hom
        ((integralRelativeChainSequence A).g.f (k + m + 1) b) =
      (integralRelativeChainSequence A).g.f ((k + 1) + m)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom b) :=
    congrArg (fun h : (integralSingularChains X).X (k + m + 1) ⟶
      (integralRelativeChains A).X ((k + 1) + m) => h b)
      (HomologicalComplex.XIsoOfEq_hom_naturality (integralRelativeChainSequence A).g
        (show k + m + 1 = (k + 1) + m by omega))
  have hφ : (integralRelativeCochainInclusion A).f (k + 1)
      ((integralRelativeCochains A).d k (k + 1) φ) =
        integralSingularCoboundary X k (k + 1) ((integralRelativeCochainInclusion A).f k φ) :=
    (congrArg (fun h : (integralRelativeCochains A).X k ⟶
      (integralSingularCochains X).X (k + 1) => h φ)
      ((integralRelativeCochainInclusion A).comm k (k + 1))).symm
  change integralRelativeCapProductToAbsolute A k m φ ((integralRelativeChains A).d (k + m + 1) (k + m)
    ((integralRelativeChainSequence A).g.f (k + m + 1) b)) = _
  erw [hd, integralRelativeCapProductToAbsolute_π, hcast,
    integralRelativeCapProductToAbsolute_π, integralRelativeCapProductToAbsolute_π, hφ]
  let ψ : integralSingularCochain k X := (integralRelativeCochainInclusion A).f k φ
  have h := LinearMap.congr_fun (integralSingularCapProduct_boundary k m ψ) b
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (integralSingularChains X).X m) b)
    ((-1 : ℤ) ^ k) (((integralSingularChains X).d (m + 1) m).hom.comp
      (integralSingularCapProduct k (m + 1) ψ))
  exact h.trans (congrArg (fun z =>
    integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) ψ)
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom b) + z) heval)

theorem integralRelativeCapProductToAbsolute_boundary_eq_zero (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k)
    (hφ : (integralRelativeCochains A).d k (k + 1) φ = 0)
    (c : (integralRelativeChains A).X (k + m + 1))
    (hc : (integralRelativeChains A).d (k + m + 1) (k + m) c = 0) :
    (integralSingularChains X).d (m + 1) m (integralRelativeCapProductToAbsolute A k (m + 1) φ c) = 0 := by
  have h := integralRelativeCapProductToAbsolute_boundary A k m φ c
  rw [hc, hφ, map_zero, map_zero, LinearMap.zero_apply, zero_add] at h
  rcases Nat.even_or_odd k with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using h.symm
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_eq_zero] using h.symm

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapToAbsolute.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapToAbsoluteHomology.lean ======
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

private local instance capCocycle_module (A : Set X) (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralRelativeCochains A).sc n).g.hom) :=
  (LinearMap.ker ((integralRelativeCochains A).sc n).g.hom).module

private local instance capCycle_module (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralSingularChains X).sc n).g.hom) :=
  (LinearMap.ker ((integralSingularChains X).sc n).g.hom).module

private theorem cap_cocycle_closed (A : Set X) (k : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom) :
    (integralRelativeCochains A).d k (k + 1) φ.val = 0 := by
  have h := φ.property
  change (integralRelativeCochains A).d k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
  rwa [CochainComplex.next] at h

private theorem relative_cap_cycle (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    integralRelativeCapProductToAbsolute A k m φ.val c.val ∈
      LinearMap.ker ((integralSingularChains X).sc m).g.hom := by
  change (integralSingularChains X).d m ((ComplexShape.down ℕ).next m)
    (integralRelativeCapProductToAbsolute A k m φ.val c.val) = 0
  cases m with
  | zero =>
    rw [ChainComplex.next_nat_zero, (integralSingularChains X).shape 0 0 (by simp)]
    rfl
  | succ m =>
    rw [ChainComplex.next_nat_succ]
    apply integralRelativeCapProductToAbsolute_boundary_eq_zero A k m φ.val (cap_cocycle_closed A k φ)
    have hc := c.property
    change (integralRelativeChains A).d (k + m + 1)
      ((ComplexShape.down ℕ).next (k + m + 1)) c.val = 0 at hc
    rwa [ChainComplex.next_nat_succ] at hc

def integralRelativeCapToAbsoluteCycleMap (A : Set X) (k m : ℕ) :
    LinearMap.ker ((integralRelativeCochains A).sc k).g.hom →ₗ[ℤ]
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom →ₗ[ℤ]
        LinearMap.ker ((integralSingularChains X).sc m).g.hom := by
  let badd : ((integralRelativeCochains A).sc k).X₂ →+
      (((integralRelativeChains A).sc (k + m)).X₂ →ₗ[ℤ]
        ((integralSingularChains X).sc m).X₂) :=
    { toFun := fun φ => integralRelativeCapProductToAbsolute A k m φ
      map_zero' := (integralRelativeCapProductToAbsolute A k m).toAddMonoidHom.map_zero
      map_add' := (integralRelativeCapProductToAbsolute A k m).toAddMonoidHom.map_add }
  let β : ((integralRelativeCochains A).sc k).X₂ →ₗ[ℤ]
      ((integralRelativeChains A).sc (k + m)).X₂ →ₗ[ℤ]
        ((integralSingularChains X).sc m).X₂ :=
    { toFun := badd
      map_add' := badd.map_add
      map_smul' := fun z φ => by
        simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul badd ℤ ℤ z φ }
  exact (β.compl₁₂
    (LinearMap.ker ((integralRelativeCochains A).sc k).g.hom).subtype
    (LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom).subtype).codRestrict₂
      (LinearMap.ker ((integralSingularChains X).sc m).g.hom).subtype
      Subtype.val_injective (fun φ c => ⟨⟨_, relative_cap_cycle A k m φ c⟩, rfl⟩)

theorem integralRelativeCapToAbsoluteCycleMap_apply (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    (integralRelativeCapToAbsoluteCycleMap A k m φ c).val = integralRelativeCapProductToAbsolute A k m φ.val c.val := by
  unfold integralRelativeCapToAbsoluteCycleMap
  exact LinearMap.codRestrict₂_apply (R := ℤ) _
    (LinearMap.ker ((integralSingularChains X).sc m).g.hom).subtype _ _ φ c

private def relativeCapCycleClasses (A : Set X) (k m : ℕ) :
    LinearMap.ker ((integralRelativeCochains A).sc k).g.hom →ₗ[ℤ]
      LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom →ₗ[ℤ]
        integralSingularHomology m X :=
  (integralRelativeCapToAbsoluteCycleMap A k m).compr₂ₛₗ (moduleHomologyClass ((integralSingularChains X).sc m))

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
    (φ : (integralRelativeCochains A).X k) (hφ : (integralRelativeCochains A).d k (k + 1) φ = 0)
    (c : (integralRelativeChains A).X (k + m + 1)) :
    ∃ b : (integralSingularChains X).X (m + 1),
      (integralSingularChains X).d (m + 1) m b =
        integralRelativeCapProductToAbsolute A k m φ
          ((integralRelativeChains A).d (k + m + 1) (k + m) c) := by
  refine ⟨(-1 : ℤ) ^ k • integralRelativeCapProductToAbsolute A k (m + 1) φ c, ?_⟩
  rw [map_zsmul, integralRelativeCapProductToAbsolute_boundary, hφ, map_zero,
    LinearMap.zero_apply, zero_add]

private theorem relative_cap_coboundary_is_boundary (A : Set X) (k m : ℕ)
    (φ : (integralRelativeCochains A).X k) (c : (integralRelativeChains A).X (k + m + 1))
    (hc : (integralRelativeChains A).d (k + m + 1) (k + m) c = 0) :
    ∃ b : (integralSingularChains X).X (m + 1),
      (integralSingularChains X).d (m + 1) m b =
        integralRelativeCapProductToAbsolute A (k + 1) m ((integralRelativeCochains A).d k (k + 1) φ)
          (((integralRelativeChains A).XIsoOfEq
            (show k + m + 1 = (k + 1) + m by omega)).hom c) := by
  have h := integralRelativeCapProductToAbsolute_boundary A k m φ c
  rw [hc, map_zero] at h
  refine ⟨-((-1 : ℤ) ^ k • integralRelativeCapProductToAbsolute A k (m + 1) φ c), ?_⟩
  rw [map_neg, map_zsmul]
  exact (eq_neg_iff_add_eq_zero.mpr h.symm).symm

private theorem relativeCapCycleClasses_boundary_right (A : Set X) (k m : ℕ)
    (b : ((integralRelativeChains A).sc (k + m)).X₁) :
    (relativeCapCycleClasses A k m).flip
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b) = 0 := by
  apply LinearMap.ext
  intro φ
  change moduleHomologyClass ((integralSingularChains X).sc m)
    (integralRelativeCapToAbsoluteCycleMap A k m φ (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b)) = 0
  apply (chain_homology_class_eq_zero_iff (integralSingularChains X) m _).2
  rw [integralRelativeCapToAbsoluteCycleMap_apply]
  let b' := ((integralRelativeChains A).xPrevIso
    (i := k + m + 1) (j := k + m) rfl).hom b
  have hb : (integralRelativeChains A).d (k + m + 1) (k + m) b' =
      (((integralRelativeChains A).sc (k + m)).moduleCatToCycles b).val := by
    change _ = (integralRelativeChains A).dTo (k + m) b
    rw [(integralRelativeChains A).dTo_eq (i := k + m + 1) rfl]
    rfl
  obtain ⟨a, ha⟩ := relative_cap_boundary_is_boundary A k m φ.val
    (cap_cocycle_closed A k φ) b'
  exact ⟨a, ha.trans (congrArg (integralRelativeCapProductToAbsolute A k m φ.val) hb)⟩

private theorem relativeCapCycleClasses_boundary_left (A : Set X) (k m : ℕ)
    (ψ : ((integralRelativeCochains A).sc k).X₁) :
    relativeCapCycleClasses A k m
      (((integralRelativeCochains A).sc k).moduleCatToCycles ψ) = 0 := by
  cases k with
  | zero =>
    have hzero : ((integralRelativeCochains A).sc 0).moduleCatToCycles ψ = 0 := by
      apply Subtype.ext
      change (integralRelativeCochains A).dTo 0 ψ = 0
      rw [(integralRelativeCochains A).dTo_eq_zero (by
        rw [CochainComplex.prev_nat_zero]
        simp)]
      rfl
    rw [hzero, map_zero]
  | succ k =>
    apply LinearMap.ext
    intro c
    change moduleHomologyClass ((integralSingularChains X).sc m)
      (integralRelativeCapToAbsoluteCycleMap A (k + 1) m
        (((integralRelativeCochains A).sc (k + 1)).moduleCatToCycles ψ) c) = 0
    apply (chain_homology_class_eq_zero_iff (integralSingularChains X) m _).2
    rw [integralRelativeCapToAbsoluteCycleMap_apply]
    let ψ' := ((integralRelativeCochains A).xPrevIso (i := k) (j := k + 1) rfl).hom ψ
    have hψ : (integralRelativeCochains A).d k (k + 1) ψ' =
        (((integralRelativeCochains A).sc (k + 1)).moduleCatToCycles ψ).val := by
      change (integralRelativeCochains A).d k (k + 1) ψ' =
        (integralRelativeCochains A).dTo (k + 1) ψ
      rw [(integralRelativeCochains A).dTo_eq (i := k) rfl]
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
    change integralRelativeCapProductToAbsolute A (k + 1) m
      ((integralRelativeCochains A).d k (k + 1) ψ') (ι.hom c') = _
    rw [hback, hψ]

private local instance relativeCapQuotientModule (M : Type*) [AddCommGroup M]
    [Module ℤ M] (S : Submodule ℤ M) : Module ℤ (M ⧸ S) :=
  Submodule.Quotient.module S

private def relativeCapQuotientPairing (A : Set X) (k m : ℕ) :
    (LinearMap.ker ((integralRelativeCochains A).sc k).g.hom ⧸
      LinearMap.range ((integralRelativeCochains A).sc k).moduleCatToCycles) →ₗ[ℤ]
        (LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom ⧸
          LinearMap.range ((integralRelativeChains A).sc (k + m)).moduleCatToCycles) →ₗ[ℤ]
            integralSingularHomology m X := by
  let S := (integralRelativeCochains A).sc k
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

def integralRelativeCohomologyCapToAbsolute (A : Set X) (k m : ℕ) :
    integralRelativeCohomology k A →ₗ[ℤ]
      integralRelativeHomology (k + m) A →ₗ[ℤ] integralSingularHomology m X :=
  ((relativeCapQuotientPairing A k m).compl₂
    ((integralRelativeChains A).sc (k + m)).moduleCatHomologyIso.hom.hom).comp
      ((integralRelativeCochains A).sc k).moduleCatHomologyIso.hom.hom

theorem integralRelativeCohomologyCapToAbsolute_class (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (c : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom) :
    integralRelativeCohomologyCapToAbsolute A k m
        (moduleHomologyClass ((integralRelativeCochains A).sc k) φ)
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c) =
      moduleHomologyClass ((integralSingularChains X).sc m) (integralRelativeCapToAbsoluteCycleMap A k m φ c) :=
  congrArg₂ (fun a b => relativeCapQuotientPairing A k m a b)
    (moduleHomologyClass_quotient ((integralRelativeCochains A).sc k) φ)
    (moduleHomologyClass_quotient ((integralRelativeChains A).sc (k + m)) c)

variable {Y : Type u} [TopologicalSpace Y]

theorem integralRelativeCohomologyCapToAbsolute_natural (k m : ℕ)
    (f : ContinuousMap X Y) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (φ : integralRelativeCohomology k B) (c : integralRelativeHomology (k + m) A) :
    integralSingularHomologyMap m f
        (integralRelativeCohomologyCapToAbsolute A k m (integralRelativeCohomologyMap k f hf φ) c) =
      integralRelativeCohomologyCapToAbsolute B k m φ
        (integralRelativeHomologyMap (k + m) f hf c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains B).sc k) φ
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m)) c
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.up ℕ) k).map
    (integralRelativeCochainMap f hf)
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ)
    (k + m)).map (integralRelativeChainMap f hf)
  let R := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map
    (integralSingularChainMap f)
  have hφ : integralRelativeCohomologyMap k f hf
      (moduleHomologyClass ((integralRelativeCochains B).sc k) φ) =
      moduleHomologyClass ((integralRelativeCochains A).sc k) (moduleCycleMap P φ) :=
    moduleHomologyClass_map P φ
  have hc : integralRelativeHomologyMap (k + m) f hf
      (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) c) =
      moduleHomologyClass ((integralRelativeChains B).sc (k + m)) (moduleCycleMap Q c) :=
    moduleHomologyClass_map Q c
  rw [hφ, hc]
  erw [integralRelativeCohomologyCapToAbsolute_class, integralRelativeCohomologyCapToAbsolute_class]
  have hout := moduleHomologyClass_map R (integralRelativeCapToAbsoluteCycleMap A k m (moduleCycleMap P φ) c)
  change integralSingularHomologyMap m f _ = _ at hout
  erw [hout]
  congr 1
  apply Subtype.ext
  change (integralSingularChainMap f).f m (integralRelativeCapToAbsoluteCycleMap A k m (moduleCycleMap P φ) c).val = _
  rw [integralRelativeCapToAbsoluteCycleMap_apply, integralRelativeCapToAbsoluteCycleMap_apply]
  change (integralSingularChainMap f).f m
    (integralRelativeCapProductToAbsolute A k m ((integralRelativeCochainMap f hf).f k φ.val) c.val) =
      integralRelativeCapProductToAbsolute B k m φ.val ((integralRelativeChainMap f hf).f (k + m) c.val)
  exact congrArg (fun L : (integralRelativeChains A).X (k + m) →ₗ[ℤ]
    (integralSingularChains Y).X m => L c.val) (integralRelativeCapProductToAbsolute_natural k m f hf φ.val)

theorem integralRelativeCohomologyCapToAbsolute_bijective_map
    (k m : ℕ) (f : ContinuousMap X Y) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B)
    (habs : Function.Bijective (integralSingularHomologyMap m f))
    (hcoh : Function.Bijective (integralRelativeCohomologyMap k f hf))
    (c : integralRelativeHomology (k + m) A)
    (hc : Function.Bijective (fun α : integralRelativeCohomology k A =>
      integralRelativeCohomologyCapToAbsolute A k m α c)) :
    Function.Bijective (fun β : integralRelativeCohomology k B =>
      integralRelativeCohomologyCapToAbsolute B k m β
        (integralRelativeHomologyMap (k + m) f hf c)) := by
  have heq : (fun β : integralRelativeCohomology k B =>
      integralRelativeCohomologyCapToAbsolute B k m β
        (integralRelativeHomologyMap (k + m) f hf c)) =
      (integralSingularHomologyMap m f) ∘
        (fun α : integralRelativeCohomology k A =>
          integralRelativeCohomologyCapToAbsolute A k m α c) ∘
            (integralRelativeCohomologyMap k f hf) := by
    funext β
    exact (integralRelativeCohomologyCapToAbsolute_natural k m f hf β c).symm
  rw [heq]
  exact habs.comp (hc.comp hcoh)


private local instance absoluteCocycle_module (n : ℕ) :
    Module ℤ (LinearMap.ker ((integralSingularCochains X).sc n).g.hom) :=
  (LinearMap.ker ((integralSingularCochains X).sc n).g.hom).module

theorem integralRelativeCohomologyCapToAbsolute_project (A : Set X) (k m : ℕ)
    (φ : integralRelativeCohomology k A) (c : integralRelativeHomology (k + m) A) :
    integralAbsoluteToRelative m A (integralRelativeCohomologyCapToAbsolute A k m φ c) =
      integralRelativeCohomologyCapProduct A k m (integralRelativeToAbsoluteCohomology k A φ) c := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains A).sc k) φ
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (k + m)) c
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.up ℕ) k).map
    (integralRelativeCochainInclusion A)
  let R := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) m).map
    (integralRelativeChainSequence A).g
  have hφ : integralRelativeToAbsoluteCohomology k A
      (moduleHomologyClass ((integralRelativeCochains A).sc k) φ) =
      moduleHomologyClass ((integralSingularCochains X).sc k) (moduleCycleMap P φ) :=
    moduleHomologyClass_map P φ
  rw [hφ]
  erw [integralRelativeCohomologyCapToAbsolute_class, integralRelativeCohomologyCapProduct_class]
  have hout := moduleHomologyClass_map R (integralRelativeCapToAbsoluteCycleMap A k m φ c)
  change integralAbsoluteToRelative m A _ = _ at hout
  erw [hout]
  congr 1
  apply Subtype.ext
  change (integralRelativeChainSequence A).g.f m (integralRelativeCapToAbsoluteCycleMap A k m φ c).val = _
  rw [integralRelativeCapToAbsoluteCycleMap_apply, integralRelativeCapCycleMap_apply]
  exact integralRelativeCapProductToAbsolute_project A k m φ.val c.val

theorem integralRelativeCohomologyCapToAbsolute_absoluteToRelative (A : Set X) (k m : ℕ)
    (φ : integralRelativeCohomology k A) (c : integralSingularHomology (k + m) X) :
    integralRelativeCohomologyCapToAbsolute A k m φ (integralAbsoluteToRelative (k + m) A c) =
      integralSingularCohomologyCapProduct k m (integralRelativeToAbsoluteCohomology k A φ) c := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains A).sc k) φ
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc (k + m)) c
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.up ℕ) k).map
    (integralRelativeCochainInclusion A)
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ)
    (k + m)).map (integralRelativeChainSequence A).g
  have hφ : integralRelativeToAbsoluteCohomology k A
      (moduleHomologyClass ((integralRelativeCochains A).sc k) φ) =
      moduleHomologyClass ((integralSingularCochains X).sc k) (moduleCycleMap P φ) :=
    moduleHomologyClass_map P φ
  have hc : integralAbsoluteToRelative (k + m) A
      (moduleHomologyClass ((integralSingularChains X).sc (k + m)) c) =
      moduleHomologyClass ((integralRelativeChains A).sc (k + m)) (moduleCycleMap Q c) :=
    moduleHomologyClass_map Q c
  rw [hφ, hc]
  erw [integralRelativeCohomologyCapToAbsolute_class, integralSingularCohomologyCapProduct_class]
  congr 1
  apply Subtype.ext
  erw [integralRelativeCapToAbsoluteCycleMap_apply]
  exact integralRelativeCapProductToAbsolute_π A k m φ.val c.val

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]
variable {Y : Type u} [TopologicalSpace Y]

theorem integralRelativeCohomologyCapToAbsolute_bijective_map_iff
    (k m : ℕ) (f : ContinuousMap X Y) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B)
    (habs : Function.Bijective (integralSingularHomologyMap m f))
    (hcoh : Function.Bijective (integralRelativeCohomologyMap k f hf))
    (c : integralRelativeHomology (k + m) A) :
    Function.Bijective (fun β : integralRelativeCohomology k B =>
      integralRelativeCohomologyCapToAbsolute B k m β
        (integralRelativeHomologyMap (k + m) f hf c)) ↔
      Function.Bijective (fun α : integralRelativeCohomology k A =>
        integralRelativeCohomologyCapToAbsolute A k m α c) := by
  have heq : (fun β : integralRelativeCohomology k B =>
      integralRelativeCohomologyCapToAbsolute B k m β
        (integralRelativeHomologyMap (k + m) f hf c)) =
      ((integralSingularHomologyMap m f) ∘
        (fun α : integralRelativeCohomology k A =>
          integralRelativeCohomologyCapToAbsolute A k m α c)) ∘
            (integralRelativeCohomologyMap k f hf) := by
    funext β
    exact (integralRelativeCohomologyCapToAbsolute_natural k m f hf β c).symm
  rw [heq]
  exact (Function.Bijective.of_comp_iff _ hcoh).trans
    (Function.Bijective.of_comp_iff' habs _)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeCapToAbsoluteHomology.lean ======
