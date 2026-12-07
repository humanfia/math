-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/MayerVietorisExactness.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/SupportPairRepresentatives.lean, DifferentialGeometry/Topology/Homology/ModuleHomologyDegree.lean, DifferentialGeometry/Topology/Homology/SmallRelativeRepresentatives.lean, DifferentialGeometry/Topology/Homology/RelativeCochainMayerVietorisRepresentatives.lean, DifferentialGeometry/Topology/Homology/RelativeCapMayerVietoris.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapMayerVietoris.lean, DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapGluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.MayerVietorisCap
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.MayerVietoris
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsoluteHomology
import Submission.DG.External.CanonicalTopology.Topology.Homology.OpenExcision
import Submission.DG.Topology.Homology.TwoSetCoverSubdivision
import Submission.DG.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.CapNaturality
import Mathlib.Algebra.FiveLemma
import Submission.DG.Topology.Homology.CompactlySupportedCohomology.Homeomorph
import Submission.DG.Topology.Homology.CompactHomologyFamilyNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/MayerVietorisExactness.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
noncomputable section
universe u
namespace DifferentialGeometry.Homology

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  (X : TopCat.{u}) (s t : Set X)

private theorem mv_twoSetFamily_open (hs : IsOpen s) (ht : IsOpen t) :
    ∀ b, IsOpen (twoSetFamily X s t b) := by
  intro b
  cases b
  · exact ht
  · exact hs

private theorem mv_twoSetFamily_cover (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    ∀ x : X, ∃ b, x ∈ twoSetFamily X s t b := by
  intro x
  rcases hcover x with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

private theorem homology_map_comp_apply
    {K L M : ChainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L) (g : L ⟶ M)
    (n : ℕ) (a : K.homology n) :
    HomologicalComplex.homologyMap g n (HomologicalComplex.homologyMap f n a) =
      HomologicalComplex.homologyMap (f ≫ g) n a :=
  congrArg (fun h : K.homology n ⟶ M.homology n => h a)
    (HomologicalComplex.homologyMap_comp f g n).symm

private def homologyBiprodEquiv
    (K L : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    (K ⊞ L).homology n ≃ (K.homology n × L.homology n) where
  toFun v := (HomologicalComplex.homologyMap (biprod.fst : K ⊞ L ⟶ K) n v,
    HomologicalComplex.homologyMap (biprod.snd : K ⊞ L ⟶ L) n v)
  invFun p := HomologicalComplex.homologyMap (biprod.inl : K ⟶ K ⊞ L) n p.1 +
    HomologicalComplex.homologyMap (biprod.inr : L ⟶ K ⊞ L) n p.2
  left_inv v := by
    have h := congrArg (fun f : K ⊞ L ⟶ K ⊞ L => HomologicalComplex.homologyMap f n)
      (biprod.total (X := K) (Y := L))
    rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h
    exact congrArg (fun f : (K ⊞ L).homology n ⟶ (K ⊞ L).homology n => f v) h
  right_inv p := by
    apply Prod.ext
    · dsimp
      rw [map_add, homology_map_comp_apply, homology_map_comp_apply,
        biprod.inl_fst, biprod.inr_fst, HomologicalComplex.homologyMap_id,
        HomologicalComplex.homologyMap_zero]
      exact add_zero _
    · dsimp
      rw [map_add, homology_map_comp_apply, homology_map_comp_apply,
        biprod.inl_snd, biprod.inr_snd, HomologicalComplex.homologyMap_id,
        HomologicalComplex.homologyMap_zero]
      exact zero_add _

def singularMayerVietorisDifferenceMap (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of (s ∩ t : Set X))).chainComplex R).homology n →ₗ[k]
      (((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).homology n ×
        ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R).homology n) :=
  (HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map
    (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R) n).hom.prod
    (-(HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map
      (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R) n).hom)

def singularMayerVietorisSumMap (n : ℕ) :
    (((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).homology n ×
      ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R).homology n) →ₗ[k]
      ((TopCat.toSSet.obj X).chainComplex R).homology n :=
  (HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))) R) n).hom.coprod
    (HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(t, X)))) R) n).hom

private theorem homologyBiprodEquiv_difference (n : ℕ)
    (z : ((subspaceSmallShortComplex X s t R).X₁.homology n)) :
    homologyBiprodEquiv _ _ n
        (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).f n z) =
      singularMayerVietorisDifferenceMap R X s t n z := by
  apply Prod.ext
  · dsimp only [homologyBiprodEquiv, Equiv.coe_fn_mk]
    rw [homology_map_comp_apply]
    dsimp only [subspaceSmallShortComplex, DifferentialGeometry.ShortComplex.pushoutShortComplex]
    rw [biprod.lift_fst]
    rfl
  · dsimp only [homologyBiprodEquiv, Equiv.coe_fn_mk]
    rw [homology_map_comp_apply]
    dsimp only [subspaceSmallShortComplex, DifferentialGeometry.ShortComplex.pushoutShortComplex]
    rw [biprod.lift_snd, HomologicalComplex.homologyMap_neg]
    rfl

private theorem small_homology_sum (n : ℕ)
    (p : (((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).homology n ×
      ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R).homology n)) :
    HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) n
      (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g n
        ((homologyBiprodEquiv _ _ n).symm p)) =
      singularMayerVietorisSumMap R X s t n p := by
  dsimp only [homologyBiprodEquiv, Equiv.symm, Equiv.coe_fn_mk,
    subspaceSmallShortComplex, DifferentialGeometry.ShortComplex.pushoutShortComplex]
  rw [map_add, homology_map_comp_apply, homology_map_comp_apply,
    biprod.inl_desc, biprod.inr_desc, map_add, homology_map_comp_apply,
    homology_map_comp_apply]
  have hf : SSet.chainComplexMap (firstSubspaceToSmall X s t) R ≫
      smallChainMap X (twoSetFamily X s t) R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))) R := by
    change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ = _
    rw [← Functor.map_comp, firstSubspaceToSmall_ι]
  have hg : SSet.chainComplexMap (secondSubspaceToSmall X s t) R ≫
      smallChainMap X (twoSetFamily X s t) R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(t, X)))) R := by
    change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ = _
    rw [← Functor.map_comp, secondSubspaceToSmall_ι]
  rw [hf, hg]
  rfl

theorem singularMayerVietoris_exact_sum
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    Function.Exact (singularMayerVietorisDifferenceMap R X s t n)
      (singularMayerVietorisSumMap R X s t n) := by
  let e := homologyBiprodEquiv ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R)
    ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R) n
  let i := smallChainHomologyIso X (twoSetFamily X s t) R
    (mv_twoSetFamily_open X s t hs ht) (mv_twoSetFamily_cover X s t hcover) n
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((subspaceSmallShortExact X s t R).homology_exact₂ n)
  intro p
  constructor
  · intro hp
    have hg : HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g n
        (e.symm p) = 0 := by
      apply i.toLinearEquiv.injective
      change HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) n
        (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g n
          (e.symm p)) = i.hom 0
      rw [map_zero, small_homology_sum]
      exact hp
    obtain ⟨z, hz⟩ := (hexact _).mp hg
    refine ⟨z, (homologyBiprodEquiv_difference R X s t n z).symm.trans ?_⟩
    exact (congrArg e hz).trans (e.apply_symm_apply p)
  · rintro ⟨z, rfl⟩
    rw [← small_homology_sum]
    rw [← homologyBiprodEquiv_difference]
    change i.hom (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g n
      (e.symm (e (HomologicalComplex.homologyMap
        (subspaceSmallShortComplex X s t R).f n z)))) = 0
    rw [e.symm_apply_apply, hexact.apply_apply_eq_zero, map_zero]

theorem singularMayerVietoris_exact_connecting
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    Function.Exact (singularMayerVietorisSumMap R X s t (n + 1))
      (singularMayerVietorisConnectingMap R X s t hs ht hcover n) := by
  let e := homologyBiprodEquiv ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R)
    ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R) (n + 1)
  let i := smallChainHomologyIso X (twoSetFamily X s t) R
    (mv_twoSetFamily_open X s t hs ht) (mv_twoSetFamily_cover X s t hcover) (n + 1)
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((subspaceSmallShortExact X s t R).homology_exact₃ (n + 1) n (by simp))
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (hexact (i.inv x)).mp hx
    refine ⟨e w, ?_⟩
    rw [← small_homology_sum]
    change i.hom (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g
      (n + 1) (e.symm (e w))) = x
    rw [e.symm_apply_apply, hw]
    exact i.toLinearEquiv.apply_symm_apply x
  · rintro ⟨p, rfl⟩
    rw [← small_homology_sum]
    have h := congrArg (fun f => f
      (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g (n + 1)
        (e.symm p)))
      (small_inclusion_singularMayerVietorisConnectingMap R X s t hs ht hcover n)
    exact h.trans (hexact.apply_apply_eq_zero (e.symm p))

theorem singularMayerVietoris_exact_difference
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    Function.Exact (singularMayerVietorisConnectingMap R X s t hs ht hcover n)
      (singularMayerVietorisDifferenceMap R X s t n) := by
  let e := homologyBiprodEquiv ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R)
    ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R) n
  let i := smallChainHomologyIso X (twoSetFamily X s t) R
    (mv_twoSetFamily_open X s t hs ht) (mv_twoSetFamily_cover X s t hcover) (n + 1)
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((subspaceSmallShortExact X s t R).homology_exact₁ (n + 1) n (by simp))
  intro z
  constructor
  · intro hz
    have hf : HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).f n z = 0 := by
      apply e.injective
      rw [homologyBiprodEquiv_difference]
      exact hz.trans (by simp only [e, homologyBiprodEquiv, Equiv.coe_fn_mk, map_zero]; rfl)
    obtain ⟨c, hc⟩ := (hexact z).mp hf
    refine ⟨i.hom c, ?_⟩
    have h := congrArg (fun f => f c)
      (small_inclusion_singularMayerVietorisConnectingMap R X s t hs ht hcover n)
    exact h.trans hc
  · rintro ⟨x, rfl⟩
    rw [← homologyBiprodEquiv_difference]
    change e (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).f n
      ((subspaceSmallShortExact X s t R).δ (n + 1) n (by simp) (i.inv x))) = 0
    rw [hexact.apply_apply_eq_zero]
    simp [e, homologyBiprodEquiv]

theorem singularMayerVietorisSumMap_zero_surjective
    (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    Function.Surjective (singularMayerVietorisSumMap R X s t 0) := by
  let e := homologyBiprodEquiv ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R)
    ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R) 0
  have := (subspaceSmallShortExact X s t R).epi_g
  have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    (subspaceSmallShortComplex X s t R).g 0 (by simp)
  have hsurj := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g 0)).mp
      inferInstance
  have := isIso_smallChainMap_f_zero X (twoSetFamily X s t) R
    (mv_twoSetFamily_cover X s t hcover)
  have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    (smallChainMap X (twoSetFamily X s t) R) 0 (by simp)
  have hsmall := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) 0)).mp
      inferInstance
  intro x
  obtain ⟨c, hc⟩ := hsmall x
  obtain ⟨w, hw⟩ := hsurj c
  refine ⟨e w, ?_⟩
  rw [← small_homology_sum]
  change HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) 0
    (HomologicalComplex.homologyMap (subspaceSmallShortComplex X s t R).g 0
      (e.symm (e w))) = x
  rw [e.symm_apply_apply, hw, hc]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/MayerVietorisExactness.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/SupportPairRepresentatives.lean ======
section


noncomputable section

open Set TopologicalSpace

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem integralCompactlySupportedCohomologyOn_union_exists_representative
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (α : integralCompactlySupportedCohomology n ↥(U ∪ V)) :
    ∃ (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
      (β : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ),
      integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
        (union_subset_union hA hB) β = α := by
  obtain ⟨K, hK, γ, hγ⟩ := integralCompactlySupportedCohomologyOn_exists_representative
    n (U ∪ V) (hU.union hV) α
  obtain ⟨A, B, hAc, hBc, hAU, hBV, hAB⟩ := K.isCompact.binary_compact_cover hU hV hK
  let KA : Compacts X := ⟨A, hAc⟩
  let KB : Compacts X := ⟨B, hBc⟩
  have hKAB : K ≤ KA ⊔ KB := by
    change (K : Set X) ⊆ A ∪ B
    rw [hAB]
  let β := integralRelativeCohomologyMap n (ContinuousMap.id X)
    (show MapsTo (ContinuousMap.id X) ((KA ⊔ KB : Compacts X) : Set X)ᶜ (K : Set X)ᶜ from
      compl_subset_compl.mpr hKAB) γ
  refine ⟨KA, KB, hAU, hBV, β, ?_⟩
  exact (integralRelativeToCompactlySupportedCohomologyOn_mono n (U ∪ V) K (KA ⊔ KB)
    hKAB hK (union_subset_union hAU hBV) γ).trans hγ

theorem integralCompactlySupportedCohomologyOn_union_hom_ext
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    {P : Type*} [AddCommMonoid P] [Module ℤ P]
    {f g : integralCompactlySupportedCohomology n ↥(U ∪ V) →ₗ[ℤ] P}
    (h : ∀ (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
      (β : integralRelativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ),
      f (integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
        (union_subset_union hA hB) β) =
      g (integralRelativeToCompactlySupportedCohomologyOn n (U ∪ V) (A ⊔ B)
        (union_subset_union hA hB) β)) : f = g := by
  ext α
  obtain ⟨A, B, hA, hB, β, rfl⟩ :=
    integralCompactlySupportedCohomologyOn_union_exists_representative n U V hU hV α
  exact h A B hA hB β

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/SupportPairRepresentatives.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ModuleHomologyDegree.lean ======
section


noncomputable section

open CategoryTheory

universe u v w

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R] {ι : Type w} {shape : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{v} R) shape}

theorem exists_moduleCycle_map_of_eq (φ : K ⟶ L) {n t : ι} (h : n = t)
    (z : LinearMap.ker (K.sc n).g.hom) :
    ∃ z' : LinearMap.ker (L.sc t).g.hom,
      z'.val = (L.XIsoOfEq h).hom (φ.f n z.val) ∧
      moduleHomologyClass (L.sc t) z' =
        eqToHom (congrArg (fun i => L.homology i) h)
          (HomologicalComplex.homologyMap φ n (moduleHomologyClass (K.sc n) z)) := by
  subst t
  refine ⟨moduleCycleMap ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) z, ?_, ?_⟩
  · rfl
  · exact (moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) z).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ModuleHomologyDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SmallRelativeRepresentatives.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u v w

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w}

theorem exists_small_relative_homology_representative (n : ℕ) (A : Set X)
    (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcoverU : ∀ x, ∃ i, x ∈ U i)
    (a : integralRelativeHomology n A) :
    ∃ (c : (integralSingularChains X).X n)
      (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom),
      c ∈ integralSingularSmallChains n U ∧
      (integralSingularChains X).d n ((ComplexShape.down ℕ).next n) c ∈
        integralSingularChainsIn ((ComplexShape.down ℕ).next n) A ∧
      (integralRelativeChainSequence A).g.f n c = z.val ∧
      moduleHomologyClass ((integralRelativeChains A).sc n) z = a := by
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc n) a
  obtain ⟨c, hc⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) n z.val
  let π : integralSingularChains X ⟶ integralRelativeChains A :=
    (integralRelativeChainSequence A).g
  have hcarrier (m : ℕ) (b : (integralSingularChains X).X m) :
      π.f m b = 0 ↔ b ∈ integralSingularChainsIn m A := by
    rw [integralSingularChainsIn_eq_range]
    exact chainCokernelπ_eq_zero_iff _ m b
  have hdc : (integralSingularChains X).d n ((ComplexShape.down ℕ).next n) c ∈
      integralSingularChainsIn ((ComplexShape.down ℕ).next n) A := by
    apply (hcarrier _ _).mp
    have h := congrArg (fun f : (integralSingularChains X).X n ⟶
      (integralRelativeChains A).X ((ComplexShape.down ℕ).next n) => f c)
      (π.comm n ((ComplexShape.down ℕ).next n))
    change (integralRelativeChains A).d n ((ComplexShape.down ℕ).next n)
      (π.f n c) = π.f _ ((integralSingularChains X).d n _ c) at h
    rw [← h]
    change ((integralRelativeChains A).sc n).g
      ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n c) = 0
    rw [hc]
    exact z.property
  cases n with
  | zero =>
    exact ⟨c, z, integralSingularSmallChains_zero_all U hU hcoverU c, hdc, hc, hz⟩
  | succ n =>
    have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
      (ComplexShape.down ℕ).next_eq' rfl
    rw [hnext] at hdc
    obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small (n + 1) U hU hcoverU c
    let s := integralSingularSubdivisionIterate (n + 1) k c
    have hds : (integralSingularChains X).d (n + 1) n s ∈ integralSingularChainsIn n A := by
      rw [integralSingularSubdivisionIterate_boundary]
      exact integralSingularSubdivisionIterate_mem n k A hdc
    have hws : ((integralRelativeChains A).sc (n + 1)).g (π.f (n + 1) s) = 0 := by
      change (integralRelativeChains A).d (n + 1) ((ComplexShape.down ℕ).next (n + 1))
        (π.f (n + 1) s) = 0
      rw [hnext]
      have h := congrArg (fun f : (integralSingularChains X).X (n + 1) ⟶
        (integralRelativeChains A).X n => f s) (π.comm (n + 1) n)
      exact h.trans ((hcarrier n _).mpr hds)
    let w : LinearMap.ker ((integralRelativeChains A).sc (n + 1)).g.hom :=
      ⟨π.f (n + 1) s, hws⟩
    refine ⟨s, w, hk k le_rfl, ?_, rfl, ?_⟩
    · rw [hnext]
      exact hds
    · have hclass : moduleHomologyClass ((integralRelativeChains A).sc (n + 1)) z =
          moduleHomologyClass ((integralRelativeChains A).sc (n + 1)) w := by
        have hboundary : (integralRelativeChains A).d (n + 2) (n + 1)
            (π.f (n + 2) (integralSingularSubdivisionIterateHomotopy (n + 1) k c)) =
              π.f (n + 1) c - π.f (n + 1) s := by
          have h := congrArg (fun f : (integralSingularChains X).X (n + 2) ⟶
            (integralRelativeChains A).X (n + 1) =>
            f (integralSingularSubdivisionIterateHomotopy (n + 1) k c))
            (π.comm (n + 2) (n + 1))
          change (integralRelativeChains A).d (n + 2) (n + 1)
            (π.f (n + 2) (integralSingularSubdivisionIterateHomotopy (n + 1) k c)) =
              π.f (n + 1) ((integralSingularChains X).d (n + 2) (n + 1)
                (integralSingularSubdivisionIterateHomotopy (n + 1) k c)) at h
          rw [h, integralSingularSubdivisionIterateHomotopy_boundary, map_sub, map_sub]
          have hH : π.f (n + 1)
              (integralSingularSubdivisionIterateHomotopy n k
                ((integralSingularChains X).d (n + 1) n c)) = 0 :=
            (hcarrier _ _).mpr (integralSingularSubdivisionIterateHomotopy_mem n k A hdc)
          rw [hH, sub_zero]
        apply (moduleHomologyClass_eq_iff _ z w).mpr
        change ∃ b : (integralRelativeChains A).X ((ComplexShape.down ℕ).prev (n + 1)),
          (integralRelativeChains A).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b =
            z.val - w.val
        rw [ChainComplex.prev]
        refine ⟨π.f (n + 2) (integralSingularSubdivisionIterateHomotopy (n + 1) k c), ?_⟩
        exact hboundary.trans (congrArg₂ (fun b d : (integralRelativeChains A).X (n + 1) => b - d)
          hc (rfl : π.f (n + 1) s = w.val))
      exact hclass.symm.trans hz

theorem exists_small_relative_homology_representative_two_covers (n : ℕ) (A : Set X)
    (U : ι → Set X) (V : κ → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcoverU : ∀ x, ∃ i, x ∈ U i)
    (hV : ∀ i, IsOpen (V i)) (hcoverV : ∀ x, ∃ i, x ∈ V i)
    (a : integralRelativeHomology n A) :
    ∃ (c : (integralSingularChains X).X n)
      (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom),
      c ∈ integralSingularSmallChains n U ∧
      c ∈ integralSingularSmallChains n V ∧
      (integralSingularChains X).d n ((ComplexShape.down ℕ).next n) c ∈
        integralSingularChainsIn ((ComplexShape.down ℕ).next n) A ∧
      (integralRelativeChainSequence A).g.f n c = z.val ∧
      moduleHomologyClass ((integralRelativeChains A).sc n) z = a := by
  let W : ι × κ → Set X := fun i => U i.1 ∩ V i.2
  have hW : ∀ i, IsOpen (W i) := fun i => (hU i.1).inter (hV i.2)
  have hcoverW : ∀ x, ∃ i, x ∈ W i := by
    intro x
    obtain ⟨i, hi⟩ := hcoverU x
    obtain ⟨j, hj⟩ := hcoverV x
    exact ⟨(i, j), hi, hj⟩
  obtain ⟨c, z, hc, hdc, hπ, hz⟩ :=
    exists_small_relative_homology_representative n A W hW hcoverW a
  exact ⟨c, z, integralSingularSmallChains_refinement n W U
    (fun i => ⟨i.1, inter_subset_left⟩) hc,
    integralSingularSmallChains_refinement n W V (fun i => ⟨i.2, inter_subset_right⟩) hc,
    hdc, hπ, hz⟩

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u v w

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {J : Type v} {ι : J → Type w}

theorem exists_small_relative_homology_representative_finite_covers [Finite J]
    (n : ℕ) (A : Set X) (U : (j : J) → ι j → Set X)
    (hU : ∀ j i, IsOpen (U j i)) (hcoverU : ∀ j x, ∃ i, x ∈ U j i)
    (a : integralRelativeHomology n A) :
    ∃ (c : (integralSingularChains X).X n)
      (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom),
      (∀ j, c ∈ integralSingularSmallChains n (U j)) ∧
      (integralSingularChains X).d n ((ComplexShape.down ℕ).next n) c ∈
        integralSingularChainsIn ((ComplexShape.down ℕ).next n) A ∧
      (integralRelativeChainSequence A).g.f n c = z.val ∧
      moduleHomologyClass ((integralRelativeChains A).sc n) z = a := by
  classical
  let V : ((j : J) → ι j) → Set X := fun i => ⋂ j, U j (i j)
  have hV : ∀ i, IsOpen (V i) := fun i => isOpen_iInter_of_finite (fun j => hU j (i j))
  have hcoverV : ∀ x, ∃ i, x ∈ V i := by
    intro x
    choose i hi using fun j => hcoverU j x
    exact ⟨i, mem_iInter.mpr hi⟩
  obtain ⟨c, z, hc, hdc, hπ, hz⟩ :=
    exists_small_relative_homology_representative n A V hV hcoverV a
  exact ⟨c, z, fun j => integralSingularSmallChains_refinement n V (U j)
    (fun i => ⟨i j, iInter_subset (fun j => U j (i j)) j⟩) hc, hdc, hπ, hz⟩

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem exists_relative_subspace_cycle_of_small
    (n : ℕ) (W A : Set X)
    (c : (integralSingularChains X).X n)
    (hsmall : c ∈ integralSingularSmallChains n (twoSetCover W A))
    (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom)
    (hc : (integralRelativeChainSequence A).g.f n c = z.val) :
    ∃ a : (integralSingularChains W).X n,
      ∃ w : LinearMap.ker ((integralRelativeChains (subspaceIntersection A W)).sc n).g.hom,
        (integralRelativeChainSequence (subspaceIntersection A W)).g.f n a = w.val ∧
        (integralRelativeChainMap (singularSubspaceInclusion W)
          (show MapsTo (singularSubspaceInclusion W) (subspaceIntersection A W) A from
            fun _ hx => hx)).f n w.val = z.val ∧
        c - (integralSingularChainMap (singularSubspaceInclusion W)).f n a ∈
          integralSingularChainsIn n A := by
  obtain ⟨a, b, hab⟩ := integralSingularTwoSetSmallChains_decompose n W A ⟨c, hsmall⟩
  change (integralSingularChainMap (singularSubspaceInclusion W)).f n a +
    (integralSingularChainMap (singularSubspaceInclusion A)).f n b = c at hab
  have hrem : c - (integralSingularChainMap (singularSubspaceInclusion W)).f n a ∈
      integralSingularChainsIn n A := by
    have he : c - (integralSingularChainMap (singularSubspaceInclusion W)).f n a =
        (integralSingularChainMap (singularSubspaceInclusion A)).f n b := by
      rw [← hab]
      abel
    rw [he, integralSingularChainsIn_eq_range]
    exact ⟨b, rfl⟩
  let πA : integralSingularChains X ⟶ integralRelativeChains A := (integralRelativeChainSequence A).g
  let πW : integralSingularChains W ⟶ integralRelativeChains (subspaceIntersection A W) := (integralRelativeChainSequence (subspaceIntersection A W)).g
  change πA.f n c = z.val at hc
  let f := integralRelativeChainMap (singularSubspaceInclusion W)
    (show MapsTo (singularSubspaceInclusion W) (subspaceIntersection A W) A from
      fun _ hx => hx)
  have hrem0 : πA.f n (c - (integralSingularChainMap (singularSubspaceInclusion W)).f n a) = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ n _).2
    exact (integralSingularChainsIn_eq_range n A).le hrem
  have ha : πA.f n ((integralSingularChainMap (singularSubspaceInclusion W)).f n a) = z.val := by
    rw [map_sub] at hrem0
    exact (sub_eq_zero.mp hrem0).symm.trans hc
  have hf : f.f n (πW.f n a) = z.val := by
    have h := congrArg (fun g : integralSingularChains W ⟶ integralRelativeChains A => g.f n a)
      (integralRelativeChainMap_π (singularSubspaceInclusion W)
        (show MapsTo (singularSubspaceInclusion W) (subspaceIntersection A W) A from
          fun _ hx => hx))
    exact h.trans ha
  let j := (ComplexShape.down ℕ).next n
  have hdz : πA.f j ((integralSingularChains X).d n j c) = 0 := by
    have h := congrArg (fun g : (integralSingularChains X).X n ⟶
      (integralRelativeChains A).X j => g c) (πA.comm n j)
    change (integralRelativeChains A).d n j (πA.f n c) =
      πA.f j ((integralSingularChains X).d n j c) at h
    rw [hc] at h
    exact h.symm.trans z.property
  have hdcA : (integralSingularChains X).d n j c ∈ integralSingularChainsIn j A := by
    rw [integralSingularChainsIn_eq_range]
    exact (chainCokernelπ_eq_zero_iff _ j _).1 hdz
  have hda : (integralSingularChains W).d n j a ∈
      integralSingularChainsIn j (subspaceIntersection A W) := by
    rw [integralSingularChainsIn_subspace_iff]
    have h := congrArg (fun g : (integralSingularChains W).X n ⟶
      (integralSingularChains X).X j => g a)
      ((integralSingularChainMap (singularSubspaceInclusion W)).comm n j)
    change (integralSingularChains X).d n j
      ((integralSingularChainMap (singularSubspaceInclusion W)).f n a) =
      (integralSingularChainMap (singularSubspaceInclusion W)).f j
        ((integralSingularChains W).d n j a) at h
    rw [← h]
    have hremD := integralSingularSmallChains_d n j (fun _ : Unit => A)
      (show c - (integralSingularChainMap (singularSubspaceInclusion W)).f n a ∈
        integralSingularSmallChains n (fun _ : Unit => A) from by
          simpa only [integralSingularSmallChains, iSup_const] using hrem)
    simp only [integralSingularSmallChains, iSup_const] at hremD
    rw [map_sub] at hremD
    have hs := (integralSingularChainsIn j A).sub_mem hdcA hremD
    have he : (integralSingularChains X).d n j c -
        ((integralSingularChains X).d n j c -
          (integralSingularChains X).d n j
            ((integralSingularChainMap (singularSubspaceInclusion W)).f n a)) =
        (integralSingularChains X).d n j
          ((integralSingularChainMap (singularSubspaceInclusion W)).f n a) := by abel
    exact he ▸ hs
  have hw : πW.f n a ∈ LinearMap.ker ((integralRelativeChains (subspaceIntersection A W)).sc n).g.hom := by
    change (integralRelativeChains (subspaceIntersection A W)).d n j (πW.f n a) = 0
    have h := congrArg (fun g : (integralSingularChains W).X n ⟶
      (integralRelativeChains (subspaceIntersection A W)).X j => g a) (πW.comm n j)
    change (integralRelativeChains (subspaceIntersection A W)).d n j (πW.f n a) =
      πW.f j ((integralSingularChains W).d n j a) at h
    refine h.trans ?_
    apply (chainCokernelπ_eq_zero_iff _ j _).2
    exact (integralSingularChainsIn_eq_range j (subspaceIntersection A W)).le hda
  exact ⟨a, ⟨πW.f n a, hw⟩, rfl, hf, hrem⟩

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallRelativeRepresentatives.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/RelativeCochainMayerVietorisRepresentatives.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem integralTwoSetRelativeCochainDifference_fst (n : ℕ) (A B : Set X)
    (ω : (integralTwoSetRelativeCochains A B).X n) :
    (biprod.fst : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
      integralRelativeCochains A).f n ((integralTwoSetRelativeCochainDifference A B).f n ω) =
      (pullback.fst (integralRelativeCochainInclusion A)
        (integralRelativeCochainInclusion B)).f n ω := by
  exact congrArg (fun f : (integralTwoSetRelativeCochains A B).X n ⟶
    (integralRelativeCochains A).X n => f ω)
    (HomologicalComplex.biprod_lift_fst_f _ _ n)

private theorem integralRelativeCochainInterSum_apply (n : ℕ) (A B : Set X)
    (b : (integralRelativeCochains A ⊞ integralRelativeCochains B).X n) :
    (integralRelativeCochainInterSum A B).f n b =
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ A from Set.inter_subset_left)).f n
        ((biprod.fst : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
          integralRelativeCochains A).f n b) +
      (integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ B from Set.inter_subset_right)).f n
        ((biprod.snd : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
          integralRelativeCochains B).f n b) := by
  have h := congrArg (fun f : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
    integralRelativeCochains (A ∩ B) => f.f n b)
    (biprod.desc_eq
      (f := integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ A from Set.inter_subset_left))
      (g := integralRelativeCochainMap (ContinuousMap.id X)
        (show A ∩ B ⊆ B from Set.inter_subset_right)))
  exact h

private theorem integralTwoSetRelativeCochainDifference_fst_of_eq_coboundary (n : ℕ) (A B : Set X)
    (ω : (integralTwoSetRelativeCochains A B).X (n + 1))
    (b : (integralRelativeCochains A ⊞ integralRelativeCochains B).X n)
    (h : (integralTwoSetRelativeCochainDifference A B).f (n + 1) ω =
      (integralRelativeCochains A ⊞ integralRelativeCochains B).d n (n + 1) b) :
    (pullback.fst (integralRelativeCochainInclusion A)
      (integralRelativeCochainInclusion B)).f (n + 1) ω =
      (integralRelativeCochains A).d n (n + 1)
        ((biprod.fst : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
          integralRelativeCochains A).f n b) := by
  let p : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶
    integralRelativeCochains A := biprod.fst
  have hp := congrArg (p.f (n + 1)) h
  rw [integralTwoSetRelativeCochainDifference_fst] at hp
  exact hp.trans (congrArg (fun f : (integralRelativeCochains A ⊞
    integralRelativeCochains B).X n ⟶ (integralRelativeCochains A).X (n + 1) => f b)
    (p.comm n (n + 1))).symm

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem relative_cochain_pullback_zero (n : ℕ) (A : Set X)
    (p : (integralRelativeCochains A).X n) :
    integralSingularCochainPullback n (singularSubspaceInclusion A)
      ((integralRelativeCochainInclusion A).f n p) = 0 :=
  congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains A => f.f n p)
    (integralRelativeCochainInclusion_comp A)

private theorem twoSet_cochain_ambient_eq (n : ℕ) (A B : Set X)
    (p : (integralTwoSetRelativeCochains A B).X n) :
    (integralRelativeCochainInclusion A).f n
      ((pullback.fst (integralRelativeCochainInclusion A)
        (integralRelativeCochainInclusion B)).f n p) =
    (integralRelativeCochainInclusion B).f n
      ((pullback.snd (integralRelativeCochainInclusion A)
        (integralRelativeCochainInclusion B)).f n p) :=
  congrArg (fun f : integralTwoSetRelativeCochains A B ⟶ integralSingularCochains X => f.f n p)
    (pullback.condition (f := integralRelativeCochainInclusion A)
      (g := integralRelativeCochainInclusion B))

private theorem twoSet_cochain_comparison_ambient (n : ℕ) (A B : Set X)
    (p : (integralRelativeCochains (A ∪ B)).X n) :
    (integralRelativeCochainInclusion A).f n
      ((pullback.fst (integralRelativeCochainInclusion A)
        (integralRelativeCochainInclusion B)).f n
        ((integralRelativeCochainUnionComparison A B).f n p)) =
      (integralRelativeCochainInclusion (A ∪ B)).f n p := by
  have h : integralRelativeCochainUnionComparison A B ≫
      pullback.fst (integralRelativeCochainInclusion A)
        (integralRelativeCochainInclusion B) ≫ integralRelativeCochainInclusion A =
      integralRelativeCochainInclusion (A ∪ B) := by
    unfold integralRelativeCochainUnionComparison
    erw [pullback.lift_fst_assoc, integralRelativeCochainMap_inclusion,
      integralSingularCochainMap_id, Category.comp_id]
  exact congrArg (fun f : integralRelativeCochains (A ∪ B) ⟶
    integralSingularCochains X => f.f n p) h

private theorem relative_cochain_inter_map_ambient (n : ℕ) (A C : Set X) (hCA : C ⊆ A)
    (p : (integralRelativeCochains A).X n) :
    (integralRelativeCochainInclusion C).f n
      ((integralRelativeCochainMap (ContinuousMap.id X) hCA).f n p) =
      (integralRelativeCochainInclusion A).f n p := by
  have h := integralRelativeCochainMap_inclusion (ContinuousMap.id X) hCA
  rw [integralSingularCochainMap_id, Category.comp_id] at h
  exact congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains X => f.f n p) h

private theorem cochain_differential_apply {K L : CochainComplex (ModuleCat.{u} ℤ) ℕ}
    (f : K ⟶ L) (n : ℕ) (p : K.X n) :
    L.d n (n + 1) (f.f n p) = f.f (n + 1) (K.d n (n + 1) p) :=
  congrArg (fun g : K.X n ⟶ L.X (n + 1) => g p) (f.comm n (n + 1))

private theorem exists_relative_cochain_decomposition_of_correction (n : ℕ) (A B : Set X)
    (φ : (integralRelativeCochains (A ∩ B)).X n)
    (b : (integralRelativeCochains A ⊞ integralRelativeCochains B).X n)
    (ω : (integralTwoSetRelativeCochains A B).X (n + 1))
    (β : (integralRelativeCochains (A ∪ B)).X (n + 1))
    (η : (integralTwoSetRelativeCochains A B).X n)
    (hb : (integralRelativeCochainInterSum A B).f n b = φ)
    (hω : (integralTwoSetRelativeCochainDifference A B).f (n + 1) ω =
      (integralRelativeCochains A ⊞ integralRelativeCochains B).d n (n + 1) b)
    (hη : (integralTwoSetRelativeCochains A B).d n (n + 1) η =
      (integralRelativeCochainUnionComparison A B).f (n + 1) β - ω) :
    ∃ p q : integralSingularCochain n X,
      integralSingularCochainPullback n (singularSubspaceInclusion A) p = 0 ∧
      integralSingularCochainPullback n (singularSubspaceInclusion B) q = 0 ∧
      p + q = (integralRelativeCochainInclusion (A ∩ B)).f n φ ∧
      (integralSingularCochains X).d n (n + 1) p =
        (integralRelativeCochainInclusion (A ∪ B)).f (n + 1) β := by
  let pA : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶ integralRelativeCochains A :=
    biprod.fst
  let pB : integralRelativeCochains A ⊞ integralRelativeCochains B ⟶ integralRelativeCochains B :=
    biprod.snd
  let fA : integralTwoSetRelativeCochains A B ⟶ integralRelativeCochains A :=
    pullback.fst (integralRelativeCochainInclusion A) (integralRelativeCochainInclusion B)
  let fB : integralTwoSetRelativeCochains A B ⟶ integralRelativeCochains B :=
    pullback.snd (integralRelativeCochainInclusion A) (integralRelativeCochainInclusion B)
  let ιA := integralRelativeCochainInclusion A
  let ιB := integralRelativeCochainInclusion B
  let p := ιA.f n (pA.f n b + fA.f n η)
  let q := ιB.f n (pB.f n b - fB.f n η)
  refine ⟨p, q, relative_cochain_pullback_zero n A _, relative_cochain_pullback_zero n B _, ?_, ?_⟩
  · have hc : ιA.f n (fA.f n η) = ιB.f n (fB.f n η) :=
      twoSet_cochain_ambient_eq n A B η
    have hs := congrArg ((integralRelativeCochainInclusion (A ∩ B)).f n) hb
    rw [integralRelativeCochainInterSum_apply, map_add,
      relative_cochain_inter_map_ambient, relative_cochain_inter_map_ambient] at hs
    dsimp only [p, q]
    rw [map_add, map_sub, hc]
    calc
      _ = ιA.f n (pA.f n b) + ιB.f n (pB.f n b) := by abel
      _ = _ := hs
  · have hc := cochain_differential_apply ιA n (pA.f n b + fA.f n η)
    have hp : fA.f (n + 1) ω =
        (integralRelativeCochains A).d n (n + 1) (pA.f n b) :=
      integralTwoSetRelativeCochainDifference_fst_of_eq_coboundary n A B ω b hω
    have he := cochain_differential_apply fA n η
    rw [hη, map_sub] at he
    have he' : ιA.f (n + 1)
        (fA.f (n + 1) ((integralRelativeCochainUnionComparison A B).f (n + 1) β)) =
        (integralRelativeCochainInclusion (A ∪ B)).f (n + 1) β :=
      twoSet_cochain_comparison_ambient (n + 1) A B β
    change (integralSingularCochains X).d n (n + 1)
      (ιA.f n (pA.f n b + fA.f n η)) = _
    rw [hc, map_add, ← hp, he]
    rw [map_add, map_sub, he']
    abel

end DifferentialGeometry.Topology

end
noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem integralRelativeMayerVietorisConnecting_comparison_class
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((integralRelativeCochains (A ∩ B)).sc n).g.hom)
    (b : (integralRelativeCochains A ⊞ integralRelativeCochains B).X n)
    (hb : (integralRelativeCochainInterSum A B).f n b = φ.val)
    (ω : LinearMap.ker ((integralTwoSetRelativeCochains A B).sc (n + 1)).g.hom)
    (hω : (integralTwoSetRelativeCochainDifference A B).f (n + 1) ω.val =
      (integralRelativeCochains A ⊞ integralRelativeCochains B).d n (n + 1) b) :
    (HomologicalComplex.homologyMap (integralRelativeCochainUnionComparison A B)
        (n + 1)).hom
      (integralRelativeMayerVietorisConnecting n A B hA hB
        (moduleHomologyClass ((integralRelativeCochains (A ∩ B)).sc n) φ)) =
      moduleHomologyClass ((integralTwoSetRelativeCochains A B).sc (n + 1)) ω := by
  have hc := LinearMap.congr_fun
    (integralRelativeMayerVietorisConnecting_comparison n A B hA hB)
    (moduleHomologyClass ((integralRelativeCochains (A ∩ B)).sc n) φ)
  exact hc.trans (moduleHomologyClass_connecting
    (integralTwoSetRelativeCochainSequence_shortExact A B) n (n + 1) (by simp) φ b hb ω hω)

private theorem exists_relative_connecting_correction
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((integralRelativeCochains (A ∩ B)).sc n).g.hom)
    (b : (integralRelativeCochains A ⊞ integralRelativeCochains B).X n)
    (hb : (integralRelativeCochainInterSum A B).f n b = φ.val)
    (ω : LinearMap.ker ((integralTwoSetRelativeCochains A B).sc (n + 1)).g.hom)
    (hω : (integralTwoSetRelativeCochainDifference A B).f (n + 1) ω.val =
      (integralRelativeCochains A ⊞ integralRelativeCochains B).d n (n + 1) b) :
    ∃ β : LinearMap.ker ((integralRelativeCochains (A ∪ B)).sc (n + 1)).g.hom,
      ∃ η : (integralTwoSetRelativeCochains A B).X n,
        integralRelativeMayerVietorisConnecting n A B hA hB
          (moduleHomologyClass ((integralRelativeCochains (A ∩ B)).sc n) φ) =
            moduleHomologyClass ((integralRelativeCochains (A ∪ B)).sc (n + 1)) β ∧
        (integralTwoSetRelativeCochains A B).d n (n + 1) η =
          (integralRelativeCochainUnionComparison A B).f (n + 1) β.val -
            (show (integralTwoSetRelativeCochains A B).X (n + 1) from ω.val) := by
  obtain ⟨β, hβ⟩ := moduleHomologyClass_surjective
    ((integralRelativeCochains (A ∪ B)).sc (n + 1))
    (integralRelativeMayerVietorisConnecting n A B hA hB
      (moduleHomologyClass ((integralRelativeCochains (A ∩ B)).sc n) φ))
  have hc := integralRelativeMayerVietorisConnecting_comparison_class n A B hA hB φ b hb ω hω
  rw [← hβ] at hc
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
    (ComplexShape.up ℕ) (n + 1)).map (integralRelativeCochainUnionComparison A B)
  change (ShortComplex.homologyMap P).hom _ = _ at hc
  rw [moduleHomologyClass_map, moduleHomologyClass_eq_iff] at hc
  obtain ⟨η, hη⟩ := hc
  refine ⟨β, ((integralTwoSetRelativeCochains A B).xPrevIso
    (i := n) (j := n + 1) rfl).hom η, hβ.symm, ?_⟩
  change (integralTwoSetRelativeCochains A B).dTo (n + 1) η = _ at hη
  rw [(integralTwoSetRelativeCochains A B).dTo_eq (i := n) rfl] at hη
  exact hη

end DifferentialGeometry.Topology

end
noncomputable section

open CategoryTheory CategoryTheory.Limits Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem exists_integralRelativeMayerVietorisConnecting_cochain_representative
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((integralRelativeCochains (A ∩ B)).sc n).g.hom) :
    ∃ β : LinearMap.ker ((integralRelativeCochains (A ∪ B)).sc (n + 1)).g.hom,
      ∃ p q : integralSingularCochain n X,
        integralRelativeMayerVietorisConnecting n A B hA hB
          (moduleHomologyClass ((integralRelativeCochains (A ∩ B)).sc n) φ) =
            moduleHomologyClass ((integralRelativeCochains (A ∪ B)).sc (n + 1)) β ∧
        integralSingularCochainPullback n (singularSubspaceInclusion A) p = 0 ∧
        integralSingularCochainPullback n (singularSubspaceInclusion B) q = 0 ∧
        p + q = (integralRelativeCochainInclusion (A ∩ B)).f n φ.val ∧
        (integralSingularCochains X).d n (n + 1) p =
          (integralRelativeCochainInclusion (A ∪ B)).f (n + 1) β.val := by
  obtain ⟨b, ω, hb, hω⟩ := exists_moduleCycle_connecting_lifts
    (integralTwoSetRelativeCochainSequence_shortExact A B) n (n + 1) (by simp) φ
  obtain ⟨β, η, hβ, hη⟩ := exists_relative_connecting_correction
    n A B hA hB φ b hb ω hω
  obtain ⟨p, q, hp, hq, hpq, hdp⟩ := exists_relative_cochain_decomposition_of_correction
    n A B φ.val b ω.val β.val η hb hω hη
  exact ⟨β, p, q, hβ, hp, hq, hpq, hdp⟩

private theorem relative_class_cast
    (n : ℕ) (A B : Set X) (h : A = B)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc n).g.hom) :
    (eqToHom (congrArg (integralRelativeCohomology n) h)).hom
      (moduleHomologyClass ((integralRelativeCochains A).sc n) φ) =
      moduleHomologyClass ((integralRelativeCochains B).sc n)
        (moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
          (ComplexShape.up ℕ) n).map (eqToHom (congrArg integralRelativeCochains h))) φ) := by
  subst B
  rfl

private theorem relative_inclusion_cast
    (n : ℕ) (A B : Set X) (h : A = B) (φ : (integralRelativeCochains A).X n) :
    (integralRelativeCochainInclusion B).f n
        ((eqToHom (congrArg integralRelativeCochains h)).f n φ) =
      (integralRelativeCochainInclusion A).f n φ := by
  subst B
  rfl

theorem exists_integralCohomologyWithSupportMayerVietorisConnecting_cochain_representative
    (n : ℕ) (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
    (φ : LinearMap.ker ((integralRelativeCochains (K ∪ L)ᶜ).sc n).g.hom) :
    ∃ β : LinearMap.ker ((integralRelativeCochains (K ∩ L)ᶜ).sc (n + 1)).g.hom,
      ∃ p q : integralSingularCochain n X,
        integralCohomologyWithSupportMayerVietorisConnecting n K L hK hL
          (moduleHomologyClass ((integralRelativeCochains (K ∪ L)ᶜ).sc n) φ) =
            moduleHomologyClass ((integralRelativeCochains (K ∩ L)ᶜ).sc (n + 1)) β ∧
        integralSingularCochainPullback n (singularSubspaceInclusion Kᶜ) p = 0 ∧
        integralSingularCochainPullback n (singularSubspaceInclusion Lᶜ) q = 0 ∧
        p + q = (integralRelativeCochainInclusion (K ∪ L)ᶜ).f n φ.val ∧
        (integralSingularCochains X).d n (n + 1) p =
          (integralRelativeCochainInclusion (K ∩ L)ᶜ).f (n + 1) β.val := by
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
    (ComplexShape.up ℕ) n).map
    (eqToHom (congrArg integralRelativeCochains (compl_union K L)))
  let φ' := moduleCycleMap P φ
  obtain ⟨β, p, q, hβ, hp, hq, hpq, hdp⟩ :=
    exists_integralRelativeMayerVietorisConnecting_cochain_representative
      n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl φ'
  let Q := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
    (ComplexShape.up ℕ) (n + 1)).map
    (eqToHom (congrArg integralRelativeCochains (compl_inter K L).symm))
  let β' := moduleCycleMap Q β
  refine ⟨β', p, q, ?_, hp, hq, ?_, ?_⟩
  · change (eqToHom (congrArg (integralRelativeCohomology (n + 1))
      (compl_inter K L).symm)).hom
      (integralRelativeMayerVietorisConnecting n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl
        ((eqToHom (congrArg (integralRelativeCohomology n) (compl_union K L))).hom
          (moduleHomologyClass ((integralRelativeCochains (K ∪ L)ᶜ).sc n) φ))) = _
    erw [relative_class_cast n (K ∪ L)ᶜ (Kᶜ ∩ Lᶜ) (compl_union K L) φ]
    change (eqToHom (congrArg (integralRelativeCohomology (n + 1))
      (compl_inter K L).symm)).hom
      (integralRelativeMayerVietorisConnecting n Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl
        (moduleHomologyClass ((integralRelativeCochains (Kᶜ ∩ Lᶜ)).sc n) φ')) = _
    rw [hβ]
    exact relative_class_cast (n + 1) (Kᶜ ∪ Lᶜ) (K ∩ L)ᶜ (compl_inter K L).symm β
  · exact hpq.trans (relative_inclusion_cast n (K ∪ L)ᶜ (Kᶜ ∩ Lᶜ)
      (compl_union K L) φ.val)
  · exact hdp.trans (relative_inclusion_cast (n + 1) (Kᶜ ∪ Lᶜ) (K ∩ L)ᶜ
      (compl_inter K L).symm β.val).symm

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/RelativeCochainMayerVietorisRepresentatives.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/RelativeCapMayerVietoris.lean ======
section


noncomputable section

open CategoryTheory

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem exists_integralRelativeCycle_projection_of_eq {n t : ℕ} (h : n = t)
    (A B : Set X) (hAB : A ⊆ B) (c : (integralSingularChains X).X n)
    (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom)
    (hz : (integralRelativeChainSequence A).g.f n c = z.val) :
    ∃ zB : LinearMap.ker ((integralRelativeChains B).sc t).g.hom,
      zB.val = (integralRelativeChainSequence B).g.f t
        (((integralSingularChains X).XIsoOfEq h).hom c) ∧
      moduleHomologyClass ((integralRelativeChains B).sc t) zB =
        eqToHom (congrArg (fun i => integralRelativeHomology i B) h)
          (integralRelativeHomologyMap n (ContinuousMap.id X) hAB
            (moduleHomologyClass ((integralRelativeChains A).sc n) z)) := by
  obtain ⟨zB, hval, hclass⟩ := exists_moduleCycle_map_of_eq
    (integralRelativeChainMap (ContinuousMap.id X) hAB) h z
  refine ⟨zB, ?_, hclass⟩
  rw [hval, ← hz]
  have hπ := integralRelativeChainMap_π (ContinuousMap.id X) hAB
  rw [integralSingularChainMap_id, Category.id_comp] at hπ
  have hπc := congrArg (fun f => f.f n c) hπ
  have hcast := congrArg (fun f => f c)
    (HomologicalComplex.XIsoOfEq_hom_naturality (integralRelativeChainSequence B).g h)
  change (integralRelativeChainMap (ContinuousMap.id X) hAB).f n
    ((integralRelativeChainSequence A).g.f n c) =
      (integralRelativeChainSequence B).g.f n c at hπc
  rw [hπc]
  exact hcast

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem moduleHomologyClass_eq_of_openExcision
    (n : ℕ) (A W : Set X) (hA : IsOpen A) (hW : IsOpen W) (hcover : A ∪ W = univ)
    (w : LinearMap.ker ((integralRelativeChains (subspaceIntersection A W)).sc n).g.hom)
    (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom)
    (hw : (integralRelativeChainMap (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W)).f n w.val = z.val)
    (ω : integralRelativeHomology n (subspaceIntersection A W))
    (hω : integralRelativeHomologyMap n (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W) ω =
        moduleHomologyClass ((integralRelativeChains A).sc n) z) :
    moduleHomologyClass ((integralRelativeChains (subspaceIntersection A W)).sc n) w = ω := by
  have hmap : integralRelativeHomologyMap n (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W)
      (moduleHomologyClass ((integralRelativeChains (subspaceIntersection A W)).sc n) w) =
        moduleHomologyClass ((integralRelativeChains A).sc n) z := by
    let f := integralRelativeChainMap (singularSubspaceInclusion W) (subspaceIntersection_mapsTo A W)
    let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
      (ComplexShape.down ℕ) n).map f
    change ShortComplex.homologyMap φ
      (moduleHomologyClass ((integralRelativeChains (subspaceIntersection A W)).sc n) w) = _
    rw [moduleHomologyClass_map]
    congr 1
    exact Subtype.ext hw
  apply (ModuleCat.mono_iff_injective
    (integralRelativeOpenExcisionIso n A W hA hW hcover).hom).mp inferInstance
  exact hmap.trans hω.symm

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem integralRelativeCohomologyCapToAbsolute_class_of_representative
    (A : Set X) (k m : ℕ)
    (φ : LinearMap.ker ((integralRelativeCochains A).sc k).g.hom)
    (c : (integralSingularChains X).X (k + m))
    (z : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom)
    (hz : (integralRelativeChainSequence A).g.f (k + m) c = z.val)
    (r : LinearMap.ker ((integralSingularChains X).sc m).g.hom)
    (hr : r.val = integralSingularCapProduct k m
      ((integralRelativeCochainInclusion A).f k φ.val) c) :
    integralRelativeCohomologyCapToAbsolute A k m
        (moduleHomologyClass ((integralRelativeCochains A).sc k) φ)
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) z) =
      moduleHomologyClass ((integralSingularChains X).sc m) r := by
  rw [integralRelativeCohomologyCapToAbsolute_class]
  congr 1
  apply Subtype.ext
  rw [integralRelativeCapToAbsoluteCycleMap_apply]
  exact (congrArg (integralRelativeCapProductToAbsolute A k m φ.val) hz).symm.trans
    ((integralRelativeCapProductToAbsolute_π A k m φ.val c).trans hr.symm)

private theorem integralRelativeCapProductToAbsolute_subspace_representative
    (A W : Set X) (k m : ℕ) (φ : (integralRelativeCochains A).X k)
    (c : (integralSingularChains X).X (k + m))
    (a : (integralSingularChains W).X (k + m))
    (hca : c - (integralSingularChainMap (singularSubspaceInclusion W)).f (k + m) a ∈
      integralSingularChainsIn (k + m) A) :
    (integralSingularChainMap (singularSubspaceInclusion W)).f m
        (integralRelativeCapProductToAbsolute (subspaceIntersection A W) k m
          ((integralRelativeCochainMap (singularSubspaceInclusion W)
            (show MapsTo (singularSubspaceInclusion W) (subspaceIntersection A W) A from
              fun _ hx => hx)).f k φ)
          ((integralRelativeChainSequence (subspaceIntersection A W)).g.f (k + m) a)) =
      integralSingularCapProduct k m ((integralRelativeCochainInclusion A).f k φ) c := by
  let η := (integralRelativeCochainInclusion A).f k φ
  have hη : integralSingularCochainPullback k (singularSubspaceInclusion A) η = 0 :=
    congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains A => f.f k φ)
      (integralRelativeCochainInclusion_comp A)
  have hrem := integralSingularCapProduct_eq_zero_of_pullback_eq_zero k m η A hη hca
  rw [map_sub] at hrem
  have hφ := congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains W => f.f k φ)
    (integralRelativeCochainMap_inclusion (singularSubspaceInclusion W)
      (show MapsTo (singularSubspaceInclusion W) (subspaceIntersection A W) A from
        fun _ hx => hx))
  change (integralRelativeCochainInclusion (subspaceIntersection A W)).f k
      ((integralRelativeCochainMap (singularSubspaceInclusion W)
        (show MapsTo (singularSubspaceInclusion W) (subspaceIntersection A W) A from
          fun _ hx => hx)).f k φ) =
    integralSingularCochainPullback k (singularSubspaceInclusion W) η at hφ
  have hn := LinearMap.congr_fun
    (integralSingularCapProduct_natural k m (singularSubspaceInclusion W) η) a
  rw [integralRelativeCapProductToAbsolute_π, hφ]
  exact hn.trans (sub_eq_zero.mp hrem).symm

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

namespace DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X]

private theorem integralRelativeCohomologyCapToAbsolute_mayerVietoris_representative
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (α : LinearMap.ker ((integralRelativeCochains (A ∩ B)).sc k).g.hom)
    (β : LinearMap.ker ((integralRelativeCochains (A ∪ B)).sc (k + 1)).g.hom)
    (p q : integralSingularCochain k X)
    (hp : integralSingularCochainPullback k (singularSubspaceInclusion A) p = 0)
    (hq : integralSingularCochainPullback k (singularSubspaceInclusion B) q = 0)
    (hpq : p + q = (integralRelativeCochainInclusion (A ∩ B)).f k α.val)
    (hdp : integralSingularCoboundary X k (k + 1) p =
      (integralRelativeCochainInclusion (A ∪ B)).f (k + 1) β.val)
    (c : (integralSingularChains X).X (k + m + 1))
    (hcU : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A))
    (hcV : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B))
    (hdc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B))
    (z : LinearMap.ker ((integralRelativeChains (A ∩ B)).sc (k + m + 1)).g.hom)
    (hz : (integralRelativeChainSequence (A ∩ B)).g.f (k + m + 1) c = z.val)
    (a : (integralSingularChains ↥(U ∩ V)).X ((k + 1) + m))
    (w : LinearMap.ker
      ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)).g.hom)
    (hw : (integralRelativeChainSequence (subspaceIntersection (A ∪ B) (U ∩ V))).g.f
      ((k + 1) + m) a = w.val)
    (hca : ((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom c -
      (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f ((k + 1) + m) a ∈
        integralSingularChainsIn ((k + 1) + m) (A ∪ B)) :
    integralRelativeCohomologyCapToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V))
        (k + 1) m
        (integralRelativeCohomologyMap (k + 1) (singularSubspaceInclusion (U ∩ V))
          (show MapsTo (singularSubspaceInclusion (U ∩ V))
            (subspaceIntersection (A ∪ B) (U ∩ V)) (A ∪ B) from fun _ hx => hx)
          (moduleHomologyClass ((integralRelativeCochains (A ∪ B)).sc (k + 1)) β))
        (moduleHomologyClass
          ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)) w) =
      (-1 : ℤ) ^ (k + 1) •
        Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
          (TopCat.of X) U V hU hV hUV m
          (integralRelativeCohomologyCapToAbsolute (A ∩ B) k (m + 1)
            (moduleHomologyClass ((integralRelativeCochains (A ∩ B)).sc k) α)
            (moduleHomologyClass ((integralRelativeChains (A ∩ B)).sc (k + m + 1)) z)) := by
  have hd : integralSingularCoboundary X k (k + 1) (p + q) = 0 := by
    rw [hpq]
    have h := congrArg (fun f : (integralRelativeCochains (A ∩ B)).X k ⟶
      (integralSingularCochains X).X (k + 1) => f α.val)
      ((integralRelativeCochainInclusion (A ∩ B)).comm k (k + 1))
    change integralSingularCoboundary X k (k + 1)
        ((integralRelativeCochainInclusion (A ∩ B)).f k α.val) =
      (integralRelativeCochainInclusion (A ∩ B)).f (k + 1)
        ((integralRelativeCochains (A ∩ B)).d k (k + 1) α.val) at h
    have hα := α.property
    change (integralRelativeCochains (A ∩ B)).d k ((ComplexShape.up ℕ).next k) α.val = 0 at hα
    rw [CochainComplex.next] at hα
    rw [h, hα, map_zero]
    rfl
  obtain ⟨r, s, hr, hδ, hs⟩ := exists_integralSingularCapProduct_mayerVietoris_cycles
    k m p q U V A B hU hV hUV hp hq hd c hcU hcV hdc
  have hrclass := integralRelativeCohomologyCapToAbsolute_class_of_representative
    (A ∩ B) k (m + 1) α c z hz r (hr.trans (by rw [hpq]))
  erw [hrclass, hδ]
  let f := integralRelativeCochainMap (singularSubspaceInclusion (U ∩ V))
    (show MapsTo (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection (A ∪ B) (U ∩ V)) (A ∪ B) from fun _ hx => hx)
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.up ℕ) (k + 1)).map f
  let βW := moduleCycleMap P β
  have hβclass : integralRelativeCohomologyMap (k + 1) (singularSubspaceInclusion (U ∩ V))
      (show MapsTo (singularSubspaceInclusion (U ∩ V))
        (subspaceIntersection (A ∪ B) (U ∩ V)) (A ∪ B) from fun _ hx => hx)
      (moduleHomologyClass ((integralRelativeCochains (A ∪ B)).sc (k + 1)) β) =
    moduleHomologyClass
      ((integralRelativeCochains (subspaceIntersection (A ∪ B) (U ∩ V))).sc (k + 1)) βW :=
    moduleHomologyClass_map P β
  rw [hβclass, integralRelativeCohomologyCapToAbsolute_class]
  erw [← map_zsmul]
  congr 1
  apply Subtype.ext
  apply integralSingularChainInclusion_injective m (U ∩ V)
  rw [integralRelativeCapToAbsoluteCycleMap_apply]
  change (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f m
      (integralRelativeCapProductToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V))
        (k + 1) m (f.f (k + 1) β.val) w.val) =
    (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f m
      ((-1 : ℤ) ^ (k + 1) • s.val)
  rw [← hw]
  erw [map_zsmul]
  exact (integralRelativeCapProductToAbsolute_subspace_representative (A ∪ B) (U ∩ V)
    (k + 1) m β.val _ a hca).trans (by simpa only [hdp] using hs)

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

namespace DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X]

private theorem integralSingularSmallChains_cast {n t : ℕ} (h : n = t)
    {ι : Type*} (U : ι → Set X) (c : (integralSingularChains X).X n)
    (hc : c ∈ integralSingularSmallChains n U) :
    ((integralSingularChains X).XIsoOfEq h).hom c ∈ integralSingularSmallChains t U := by
  subst t
  exact hc

omit [TopologicalSpace X] in
private theorem inter_union_cover (U V A B : Set X)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ) :
    (A ∪ B) ∪ (U ∩ V) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hxUA : x ∈ U ∪ A := by rw [hUA]; trivial
  have hxVB : x ∈ V ∪ B := by rw [hVB]; trivial
  rcases hxUA with hxU | hxA
  · rcases hxVB with hxV | hxB
    · exact Or.inr ⟨hxU, hxV⟩
    · exact Or.inl (Or.inr hxB)
  · exact Or.inl (Or.inl hxA)

private theorem exists_relative_cap_mayerVietoris_representatives
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (γ : integralRelativeHomology (k + m + 1) (A ∩ B))
    (ω : integralRelativeHomology ((k + 1) + m) (subspaceIntersection (A ∪ B) (U ∩ V)))
    (hω : integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) ω =
        eqToHom (congrArg (fun i => integralRelativeHomology i (A ∪ B))
          (show k + m + 1 = (k + 1) + m by omega))
          (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
            (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) γ)) :
    ∃ (c : (integralSingularChains X).X (k + m + 1))
      (z : LinearMap.ker ((integralRelativeChains (A ∩ B)).sc (k + m + 1)).g.hom)
      (a : (integralSingularChains ↥(U ∩ V)).X ((k + 1) + m))
      (w : LinearMap.ker
        ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)).g.hom),
      c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A) ∧
      c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B) ∧
      (integralSingularChains X).d (k + m + 1) (k + m) c ∈
        integralSingularChainsIn (k + m) (A ∩ B) ∧
      (integralRelativeChainSequence (A ∩ B)).g.f (k + m + 1) c = z.val ∧
      moduleHomologyClass ((integralRelativeChains (A ∩ B)).sc (k + m + 1)) z = γ ∧
      (integralRelativeChainSequence (subspaceIntersection (A ∪ B) (U ∩ V))).g.f
        ((k + 1) + m) a = w.val ∧
      ((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c -
        (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f ((k + 1) + m) a ∈
          integralSingularChainsIn ((k + 1) + m) (A ∪ B) ∧
      moduleHomologyClass
        ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)) w = ω := by
  let T : Fin 3 → Bool → Set X := ![twoSetCover U A, twoSetCover V B,
    twoSetCover (U ∩ V) (A ∪ B)]
  have hT : ∀ j i, IsOpen (T j i) := by
    intro j
    fin_cases j
    · exact twoSetCover_isOpen U A hU hA
    · exact twoSetCover_isOpen V B hV hB
    · exact twoSetCover_isOpen (U ∩ V) (A ∪ B) (hU.inter hV) (hA.union hB)
  have hcover : (A ∪ B) ∪ (U ∩ V) = univ := inter_union_cover U V A B hUA hVB
  have hcoverT : ∀ j x, ∃ i, x ∈ T j i := by
    intro j
    fin_cases j
    · exact twoSetCover_cover U A hUA
    · exact twoSetCover_cover V B hVB
    · exact twoSetCover_cover (U ∩ V) (A ∪ B) (by rw [union_comm]; exact hcover)
  obtain ⟨c, z, hc, hdc, hz, hzclass⟩ :=
    exists_small_relative_homology_representative_finite_covers (k + m + 1) (A ∩ B) T hT hcoverT γ
  have hdeg : k + m + 1 = (k + 1) + m := by omega
  obtain ⟨zB, hzB, hzBclass⟩ := exists_integralRelativeCycle_projection_of_eq hdeg
    (A ∩ B) (A ∪ B) (inter_subset_left.trans subset_union_left) c z hz
  obtain ⟨a, w, hw, hwmap, hca⟩ := exists_relative_subspace_cycle_of_small
    ((k + 1) + m) (U ∩ V) (A ∪ B) (((integralSingularChains X).XIsoOfEq hdeg).hom c)
    (integralSingularSmallChains_cast hdeg (twoSetCover (U ∩ V) (A ∪ B)) c (hc 2)) zB hzB.symm
  have hwclass : moduleHomologyClass
      ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)) w = ω := by
    apply moduleHomologyClass_eq_of_openExcision ((k + 1) + m) (A ∪ B) (U ∩ V)
      (hA.union hB) (hU.inter hV) hcover w zB hwmap ω
    rw [hzBclass, hzclass]
    exact hω
  refine ⟨c, z, a, w, hc 0, hc 1, ?_, hz, hzclass, hw, hca, hwclass⟩
  have hnext : (ComplexShape.down ℕ).next (k + m + 1) = k + m :=
    (ComplexShape.down ℕ).next_eq' rfl
  rwa [hnext] at hdc

theorem integralRelativeCohomologyCapToAbsolute_mayerVietoris
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (α : integralRelativeCohomology k (A ∩ B))
    (γ : integralRelativeHomology (k + m + 1) (A ∩ B))
    (ω : integralRelativeHomology ((k + 1) + m) (subspaceIntersection (A ∪ B) (U ∩ V)))
    (hω : integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) ω =
        eqToHom (congrArg (fun i => integralRelativeHomology i (A ∪ B))
          (show k + m + 1 = (k + 1) + m by omega))
          (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
            (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) γ)) :
    integralRelativeCohomologyCapToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V))
        (k + 1) m
        (integralRelativeCohomologyMap (k + 1) (singularSubspaceInclusion (U ∩ V))
          (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V))
          (integralRelativeMayerVietorisConnecting k A B hA hB α)) ω =
      (-1 : ℤ) ^ (k + 1) •
        Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
          (TopCat.of X) U V hU hV hUV m
          (integralRelativeCohomologyCapToAbsolute (A ∩ B) k (m + 1) α γ) := by
  obtain ⟨φ, hφ⟩ := moduleHomologyClass_surjective ((integralRelativeCochains (A ∩ B)).sc k) α
  obtain ⟨β, p, q, hβ, hp, hq, hpq, hdp⟩ :=
    exists_integralRelativeMayerVietorisConnecting_cochain_representative k A B hA hB φ
  obtain ⟨c, z, a, w, hcU, hcV, hdc, hz, hzclass, hw, hca, hwclass⟩ :=
    exists_relative_cap_mayerVietoris_representatives k m U V A B hU hV hA hB hUA hVB γ ω hω
  have hs := integralRelativeCohomologyCapToAbsolute_mayerVietoris_representative
    k m U V A B hU hV hUV φ β p q hp hq hpq hdp c hcU hcV hdc z hz a w hw hca
  rw [hφ] at hβ
  rw [hφ, hzclass, hwclass, ← hβ] at hs
  exact hs

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

namespace DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X]

private theorem cap_mayerVietoris_set_transport
    (k m : ℕ) (U V A B C D : Set X)
    (hC : C = A ∩ B) (hD : D = A ∪ B)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (α : integralRelativeCohomology k C)
    (γ : integralRelativeHomology (k + m + 1) C)
    (ω : integralRelativeHomology ((k + 1) + m) (subspaceIntersection D (U ∩ V)))
    (hω : integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection_mapsTo D (U ∩ V)) ω =
        eqToHom (congrArg (fun i => integralRelativeHomology i D)
          (show k + m + 1 = (k + 1) + m by omega))
          (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
            (show C ⊆ D from by rw [hC, hD]; exact inter_subset_left.trans subset_union_left) γ)) :
    integralRelativeCohomologyCapToAbsolute (subspaceIntersection D (U ∩ V))
        (k + 1) m
        (integralRelativeCohomologyMap (k + 1) (singularSubspaceInclusion (U ∩ V))
          (subspaceIntersection_mapsTo D (U ∩ V))
          (eqToHom (congrArg (fun S => integralRelativeCohomology (k + 1) S) hD.symm)
            (integralRelativeMayerVietorisConnecting k A B hA hB
              (eqToHom (congrArg (fun S => integralRelativeCohomology k S) hC) α)))) ω =
      (-1 : ℤ) ^ (k + 1) •
        Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
          (TopCat.of X) U V hU hV hUV m
          (integralRelativeCohomologyCapToAbsolute C k (m + 1) α γ) := by
  subst C
  subst D
  exact integralRelativeCohomologyCapToAbsolute_mayerVietoris
    k m U V A B hU hV hA hB hUV hUA hVB α γ ω hω

theorem integralCohomologyWithSupportCapToAbsolute_mayerVietoris
    (k m : ℕ) (U V K L : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsClosed K) (hL : IsClosed L)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V) (hKU : K ⊆ U) (hLV : L ⊆ V)
    (α : integralRelativeCohomology k (K ∪ L)ᶜ)
    (γ : integralRelativeHomology (k + m + 1) (K ∪ L)ᶜ)
    (ω : integralRelativeHomology ((k + 1) + m)
      (subspaceIntersection (K ∩ L)ᶜ (U ∩ V)))
    (hω : integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection_mapsTo (K ∩ L)ᶜ (U ∩ V)) ω =
        eqToHom (congrArg (fun i => integralRelativeHomology i (K ∩ L)ᶜ)
          (show k + m + 1 = (k + 1) + m by omega))
          (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
            (show (K ∪ L)ᶜ ⊆ (K ∩ L)ᶜ from compl_subset_compl.mpr
              (inter_subset_left.trans subset_union_left)) γ)) :
    integralRelativeCohomologyCapToAbsolute (subspaceIntersection (K ∩ L)ᶜ (U ∩ V))
        (k + 1) m
        (integralRelativeCohomologyMap (k + 1) (singularSubspaceInclusion (U ∩ V))
          (subspaceIntersection_mapsTo (K ∩ L)ᶜ (U ∩ V))
          (integralCohomologyWithSupportMayerVietorisConnecting k K L hK hL α)) ω =
      (-1 : ℤ) ^ (k + 1) •
        Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
          (TopCat.of X) U V hU hV hUV m
          (integralRelativeCohomologyCapToAbsolute (K ∪ L)ᶜ k (m + 1) α γ) := by
  have hUA : U ∪ Kᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  have hVB : V ∪ Lᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ L
    · exact Or.inl (hLV hx)
    · exact Or.inr hx
  exact cap_mayerVietoris_set_transport k m U V Kᶜ Lᶜ (K ∪ L)ᶜ (K ∩ L)ᶜ
    (compl_union K L) (compl_inter K L) hU hV hK.isOpen_compl hL.isOpen_compl
    hUV hUA hVB α γ ω hω

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/RelativeCapMayerVietoris.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapMayerVietoris.lean ======
section


noncomputable section

open Set TopologicalSpace

open CategoryTheory

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

private def compactSubsetPreimage (W : Set X) (K : Compacts X) (hKW : (K : Set X) ⊆ W) : Compacts W :=
  ⟨Subtype.val ⁻¹' (K : Set X),
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' K.isCompact
      (by simpa only [Subtype.range_coe] using hKW)⟩

private theorem compactSubsetPreimage_map (W : Set X) (K : Compacts X)
    (hKW : (K : Set X) ⊆ W) :
    (compactSubsetPreimage W K hKW).map (singularSubspaceInclusion W)
      (singularSubspaceInclusion W).continuous = K := by
  apply SetLike.coe_injective
  change Subtype.val '' (Subtype.val ⁻¹' (K : Set X)) = (K : Set X)
  apply image_preimage_eq_of_subset
  simpa only [Subtype.range_coe] using hKW

private theorem integralCompactlySupportedCohomology_cap_family_on
    (k m : ℕ) (W : Set X)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m + 1) (K : Set X)ᶜ)
    (cW : ∀ L : Compacts W, integralRelativeHomology ((k + 1) + m) (L : Set W)ᶜ)
    (hc : ∀ L : Compacts W,
      integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion W)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cW L) =
      (eqToHom (congrArg (fun n => integralRelativeHomology n
        (L.map (singularSubspaceInclusion W) (singularSubspaceInclusion W).continuous : Set X)ᶜ)
        (show k + m + 1 = (k + 1) + m by omega)))
        (cX (L.map (singularSubspaceInclusion W) (singularSubspaceInclusion W).continuous)))
    (K : Compacts X) (hKW : (K : Set X) ⊆ W) :
    integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion W)
      (show MapsTo (singularSubspaceInclusion W)
        (compactSubsetPreimage W K hKW : Set W)ᶜ (K : Set X)ᶜ from fun _ hx => hx)
      (cW (compactSubsetPreimage W K hKW)) =
    (eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set X)ᶜ)
      (show k + m + 1 = (k + 1) + m by omega))) (cX K) := by
  let L := compactSubsetPreimage W K hKW
  have aux (J : Compacts X)
      (hJ : L.map (singularSubspaceInclusion W) (singularSubspaceInclusion W).continuous = J)
      (hmap : MapsTo (singularSubspaceInclusion W) (L : Set W)ᶜ (J : Set X)ᶜ) :
      integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion W) hmap (cW L) =
        (eqToHom (congrArg (fun n => integralRelativeHomology n (J : Set X)ᶜ)
          (show k + m + 1 = (k + 1) + m by omega))) (cX J) := by
    subst J
    exact hc L
  exact aux K (compactSubsetPreimage_map W K hKW) _

private theorem integralCompactlySupportedCohomology_cap_on_representative
    (k m : ℕ) (W : Set X)
    (c : ∀ L : Compacts W, integralRelativeHomology (k + m) (L : Set W)ᶜ)
    (D : integralCompactlySupportedCohomology k W →ₗ[ℤ] integralSingularHomology m W)
    (hD : ∀ (L : Compacts W) (β : integralRelativeCohomology k (L : Set W)ᶜ),
      D (integralRelativeToCompactlySupportedCohomology k L β) =
        integralRelativeCohomologyCapToAbsolute (L : Set W)ᶜ k m β (c L))
    (K : Compacts X) (hKW : (K : Set X) ⊆ W)
    (α : integralRelativeCohomology k (K : Set X)ᶜ) :
    D (integralRelativeToCompactlySupportedCohomologyOn k W K hKW α) =
      integralRelativeCohomologyCapToAbsolute (compactSubsetPreimage W K hKW : Set W)ᶜ k m
        (integralRelativeCohomologyMap k (singularSubspaceInclusion W)
          (show MapsTo (singularSubspaceInclusion W)
            (compactSubsetPreimage W K hKW : Set W)ᶜ (K : Set X)ᶜ from fun _ hx => hx) α)
        (c (compactSubsetPreimage W K hKW)) :=
  hD (compactSubsetPreimage W K hKW) _

private theorem integralCompactlySupportedCohomology_cap_family_inter
    [T2Space X] (k m : ℕ) (W : Set X)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m + 1) (K : Set X)ᶜ)
    (cW : ∀ L : Compacts W, integralRelativeHomology ((k + 1) + m) (L : Set W)ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hc : ∀ L : Compacts W,
      integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion W)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cW L) =
      (eqToHom (congrArg (fun n => integralRelativeHomology n
        (L.map (singularSubspaceInclusion W) (singularSubspaceInclusion W).continuous : Set X)ᶜ)
        (show k + m + 1 = (k + 1) + m by omega)))
        (cX (L.map (singularSubspaceInclusion W) (singularSubspaceInclusion W).continuous)))
    (A B : Compacts X) (hABW : ((A ⊓ B : Compacts X) : Set X) ⊆ W) :
    integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion W)
      (show MapsTo (singularSubspaceInclusion W)
        (compactSubsetPreimage W (A ⊓ B) hABW : Set W)ᶜ ((A ⊓ B : Compacts X) : Set X)ᶜ
        from fun _ hx => hx)
      (cW (compactSubsetPreimage W (A ⊓ B) hABW)) =
    (eqToHom (congrArg (fun n => integralRelativeHomology n ((A ⊓ B : Compacts X) : Set X)ᶜ)
      (show k + m + 1 = (k + 1) + m by omega)))
      (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
        (show ((A ⊔ B : Compacts X) : Set X)ᶜ ⊆ ((A ⊓ B : Compacts X) : Set X)ᶜ from
          compl_subset_compl.mpr (inf_le_left.trans le_sup_left)) (cX (A ⊔ B))) := by
  rw [hX (A ⊓ B) (A ⊔ B) (inf_le_left.trans le_sup_left)]
  exact integralCompactlySupportedCohomology_cap_family_on k m W cX cW hc (A ⊓ B) hABW


theorem integralCompactlySupportedCohomology_cap_mayerVietoris
    {X : Type} [TopologicalSpace X] [T2Space X]
    (k m : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m + 1) (K : Set X)ᶜ)
    (cW : ∀ L : Compacts ↥(U ∩ V),
      integralRelativeHomology ((k + 1) + m) (L : Set ↥(U ∩ V))ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hc : ∀ L : Compacts ↥(U ∩ V),
      integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cW L) =
      (eqToHom (congrArg (fun n => integralRelativeHomology n
        (L.map (singularSubspaceInclusion (U ∩ V))
          (singularSubspaceInclusion (U ∩ V)).continuous : Set X)ᶜ)
        (show k + m + 1 = (k + 1) + m by omega)))
        (cX (L.map (singularSubspaceInclusion (U ∩ V))
          (singularSubspaceInclusion (U ∩ V)).continuous)))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology (m + 1) X)
    (DW : integralCompactlySupportedCohomology (k + 1) ↥(U ∩ V) →ₗ[ℤ]
      integralSingularHomology m ↥(U ∩ V))
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k (m + 1) α (cX K))
    (hDW : ∀ (L : Compacts ↥(U ∩ V))
      (β : integralRelativeCohomology (k + 1) (L : Set ↥(U ∩ V))ᶜ),
      DW (integralRelativeToCompactlySupportedCohomology (k + 1) L β) =
        integralRelativeCohomologyCapToAbsolute (L : Set ↥(U ∩ V))ᶜ (k + 1) m β (cW L))
    (α : integralCompactlySupportedCohomology k ↥(U ∪ V)) :
    DW (integralCompactlySupportedMayerVietorisConnecting k U V hU hV α) =
      (-1 : ℤ) ^ (k + 1) •
        Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
          (TopCat.of X) U V hU hV hUV m
          (DX (integralCompactlySupportedCohomologyPushforward k
            (singularSubspaceInclusion (U ∪ V)) (hU.union hV).isOpenEmbedding_subtypeVal α)) := by
  obtain ⟨A, B, hA, hB, β, rfl⟩ :=
    integralCompactlySupportedCohomologyOn_union_exists_representative k U V hU hV α
  rw [integralCompactlySupportedMayerVietorisConnecting_representative k U V hU hV A B hA hB,
    integralRelativeToCompactlySupportedCohomologyOn_pushforward k (U ∪ V) (hU.union hV)
      (A ⊔ B) (union_subset_union hA hB), hDX]
  have hrep := integralCompactlySupportedCohomology_cap_on_representative
    (k + 1) m (U ∩ V) cW DW hDW (A ⊓ B) (fun _ hx => ⟨hA hx.1, hB hx.2⟩)
    (integralCohomologyWithSupportMayerVietorisConnecting k (A : Set X) (B : Set X)
      A.isCompact.isClosed B.isCompact.isClosed β)
  apply hrep.trans
  exact integralCohomologyWithSupportCapToAbsolute_mayerVietoris k m U V
    (A : Set X) (B : Set X) hU hV A.isCompact.isClosed B.isCompact.isClosed hUV hA hB
    β (cX (A ⊔ B))
    (cW (compactSubsetPreimage (U ∩ V) (A ⊓ B) (fun _ hx => ⟨hA hx.1, hB hx.2⟩)))
    (integralCompactlySupportedCohomology_cap_family_inter k m (U ∩ V) cX cW hX hc
      A B (fun _ hx => ⟨hA hx.1, hB hx.2⟩))

theorem exists_integralCompactlySupportedCohomology_cap_mayerVietoris
    {X : Type} [TopologicalSpace X] [T2Space X]
    (k m : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + m + 1) (K : Set X)ᶜ)
    (cW : ∀ L : Compacts ↥(U ∩ V),
      integralRelativeHomology ((k + 1) + m) (L : Set ↥(U ∩ V))ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hW : ∀ (K L : Compacts ↥(U ∩ V)) (h : K ≤ L),
      integralRelativeHomologyMap ((k + 1) + m) (ContinuousMap.id ↥(U ∩ V))
        (show (L : Set ↥(U ∩ V))ᶜ ⊆ (K : Set ↥(U ∩ V))ᶜ from
          compl_subset_compl.mpr h) (cW L) = cW K)
    (hc : ∀ L : Compacts ↥(U ∩ V),
      integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cW L) =
      (eqToHom (congrArg (fun n => integralRelativeHomology n
        (L.map (singularSubspaceInclusion (U ∩ V))
          (singularSubspaceInclusion (U ∩ V)).continuous : Set X)ᶜ)
        (show k + m + 1 = (k + 1) + m by omega)))
        (cX (L.map (singularSubspaceInclusion (U ∩ V))
          (singularSubspaceInclusion (U ∩ V)).continuous)))
    : ∃ (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology (m + 1) X)
      (DW : integralCompactlySupportedCohomology (k + 1) ↥(U ∩ V) →ₗ[ℤ]
        integralSingularHomology m ↥(U ∩ V)),
      (∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
        DX (integralRelativeToCompactlySupportedCohomology k K α) =
          integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k (m + 1) α (cX K)) ∧
      (∀ (L : Compacts ↥(U ∩ V))
        (β : integralRelativeCohomology (k + 1) (L : Set ↥(U ∩ V))ᶜ),
        DW (integralRelativeToCompactlySupportedCohomology (k + 1) L β) =
          integralRelativeCohomologyCapToAbsolute (L : Set ↥(U ∩ V))ᶜ (k + 1) m β (cW L)) ∧
      ∀ α : integralCompactlySupportedCohomology k ↥(U ∪ V),
        DW (integralCompactlySupportedMayerVietorisConnecting k U V hU hV α) =
          (-1 : ℤ) ^ (k + 1) •
            Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
              (TopCat.of X) U V hU hV hUV m
              (DX (integralCompactlySupportedCohomologyPushforward k
                (singularSubspaceInclusion (U ∪ V)) (hU.union hV).isOpenEmbedding_subtypeVal α)) := by
  obtain ⟨DX, hDX, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap k (m + 1) cX hX
  obtain ⟨DW, hDW, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap (k + 1) m cW hW
  exact ⟨DX, DW, hDX, hDW,
    integralCompactlySupportedCohomology_cap_mayerVietoris k m U V hU hV hUV
      cX cW hX hc DX DW hDX hDW⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapMayerVietoris.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapGluing.lean ======
section


noncomputable section

open CategoryTheory Set TopologicalSpace

universe u

namespace DifferentialGeometry.Topology

@[reducible] private local instance integerProdModule (P Q : Type*)
    [AddCommGroup P] [AddCommGroup Q] [Module ℤ P] [Module ℤ Q] :
    Module ℤ (P × Q) := Prod.instModule

private local instance integerSmulComm (P : Type*) [AddCommGroup P]
    [h : Module ℤ P] : @SMulCommClass ℤ ℤ P h.toSMul h.toSMul :=
  @smulCommClass_self ℤ P inferInstance h.toMulAction

@[reducible] private local instance integerLinearModule (P Q : Type*)
    [AddCommGroup P] [AddCommGroup Q] [Module ℤ P] [Module ℤ Q] :
    Module ℤ (P →ₗ[ℤ] Q) := LinearMap.module

private theorem prescribed_cap_natural
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (k m : ℕ) (f : C(Y, Z)) (hf : _root_.Topology.IsOpenEmbedding f)
    (cY : ∀ K : Compacts Y, integralRelativeHomology (k + m) (K : Set Y)ᶜ)
    (cZ : ∀ K : Compacts Z, integralRelativeHomology (k + m) (K : Set Z)ᶜ)
    (hY : ∀ (K L : Compacts Y) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id Y)
        (show (L : Set Y)ᶜ ⊆ (K : Set Y)ᶜ from compl_subset_compl.mpr h) (cY L) = cY K)
    (hZ : ∀ (K L : Compacts Z) (h : K ≤ L),
      integralRelativeHomologyMap (k + m) (ContinuousMap.id Z)
        (show (L : Set Z)ᶜ ⊆ (K : Set Z)ᶜ from compl_subset_compl.mpr h) (cZ L) = cZ K)
    (hc : ∀ K : Compacts Y,
      integralRelativeHomologyMap (k + m) f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) (cY K) =
          cZ (K.map f f.continuous))
    (DY : integralCompactlySupportedCohomology k Y →ₗ[ℤ] integralSingularHomology m Y)
    (DZ : integralCompactlySupportedCohomology k Z →ₗ[ℤ] integralSingularHomology m Z)
    (hDY : ∀ (K : Compacts Y) (α : integralRelativeCohomology k (K : Set Y)ᶜ),
      DY (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set Y)ᶜ k m α (cY K))
    (hDZ : ∀ (K : Compacts Z) (α : integralRelativeCohomology k (K : Set Z)ᶜ),
      DZ (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set Z)ᶜ k m α (cZ K)) :
    (integralSingularHomologyMap m f).comp DY =
      DZ.comp (integralCompactlySupportedCohomologyPushforward k f hf) := by
  obtain ⟨DY', DZ', hDY', hDZ', hn⟩ :=
    exists_integralCompactlySupportedCohomology_cap_natural k m f hf cY cZ hY hZ hc
  have hy : DY = DY' := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hDY K α).trans (hDY' K α).symm)
  have hz : DZ = DZ' := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hDZ K α).trans (hDZ' K α).symm)
  rwa [hy, hz]

private theorem relative_homology_map_cast
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {a b : ℕ} (h : a = b) (f : C(Y, Z)) {A : Set Y} {B : Set Z}
    (hf : MapsTo f A B) (c : integralRelativeHomology a A) :
    integralRelativeHomologyMap b f hf
      ((eqToHom (congrArg (fun n => integralRelativeHomology n A) h)) c) =
      (eqToHom (congrArg (fun n => integralRelativeHomology n B) h))
        (integralRelativeHomologyMap a f hf c) := by
  subst b
  rfl

private theorem compact_homology_family_coherent_of_map
    {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]
    (n : ℕ) (f : ContinuousMap Y X) (hf : _root_.Topology.IsOpenEmbedding f)
    (cY : ∀ K : Compacts Y, integralRelativeHomology n (K : Set Y)ᶜ)
    (cX : ∀ K : Compacts X, integralRelativeHomology n (K : Set X)ᶜ)
    (hX : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap n (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hc : ∀ K : Compacts Y,
      integralRelativeHomologyMap n f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) (cY K) =
          cX (K.map f f.continuous)) :
    ∀ (K L : Compacts Y) (h : K ≤ L),
      integralRelativeHomologyMap n (ContinuousMap.id Y)
        (show (L : Set Y)ᶜ ⊆ (K : Set Y)ᶜ from compl_subset_compl.mpr h) (cY L) = cY K := by
  intro K L h
  let hK : MapsTo f (K : Set Y)ᶜ (K.map f f.continuous : Set X)ᶜ :=
    mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)
  let hL : MapsTo f (L : Set Y)ᶜ (L.map f f.continuous : Set X)ᶜ :=
    mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)
  let hY : MapsTo (ContinuousMap.id Y) (L : Set Y)ᶜ (K : Set Y)ᶜ :=
    compl_subset_compl.mpr h
  have hmap : K.map f f.continuous ≤ L.map f f.continuous := image_mono h
  let hXmap : MapsTo (ContinuousMap.id X)
      (L.map f f.continuous : Set X)ᶜ (K.map f f.continuous : Set X)ᶜ :=
    compl_subset_compl.mpr hmap
  apply (integralRelativeHomologyMap_bijective_of_isOpenEmbedding n f hf K).injective
  calc
    integralRelativeHomologyMap n f hK
        (integralRelativeHomologyMap n (ContinuousMap.id Y) hY (cY L)) =
      integralRelativeHomologyMap n f (hK.comp hY) (cY L) :=
        (LinearMap.congr_fun
          (integralRelativeHomologyMap_comp n (ContinuousMap.id Y) f hY hK) (cY L)).symm
    _ = integralRelativeHomologyMap n (ContinuousMap.id X) hXmap
        (integralRelativeHomologyMap n f hL (cY L)) :=
      LinearMap.congr_fun
        (integralRelativeHomologyMap_comp n f (ContinuousMap.id X) hL hXmap) (cY L)
    _ = cX (K.map f f.continuous) :=
      (congrArg (integralRelativeHomologyMap n (ContinuousMap.id X) hXmap) (hc L)).trans
        (hX _ _ hmap)
    _ = integralRelativeHomologyMap n f hK (cY K) := (hc K).symm


variable {X : Type} [TopologicalSpace X] [T2Space X]

private def compactMayerVietorisDifference (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) :
    integralCompactlySupportedCohomology n ↥(U ∩ V) →ₗ[ℤ]
      (integralCompactlySupportedCohomology n U × integralCompactlySupportedCohomology n V) :=
  (integralCompactlySupportedCohomologyPushforward n
    (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
    (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
      ((hU.inter hV).preimage continuous_subtype_val))).prod
  (-(integralCompactlySupportedCohomologyPushforward n
    (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
    (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
      ((hU.inter hV).preimage continuous_subtype_val))))

private def compactMayerVietorisSum (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) :
    (integralCompactlySupportedCohomology n U × integralCompactlySupportedCohomology n V) →ₗ[ℤ]
      integralCompactlySupportedCohomology n ↥(U ∪ V) :=
  (integralCompactlySupportedCohomologyPushforward n
    (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V))
    (_root_.Topology.IsOpenEmbedding.inclusion subset_union_left
      (hU.preimage continuous_subtype_val))).coprod
  (integralCompactlySupportedCohomologyPushforward n
    (ContinuousMap.inclusion (subset_union_right : V ⊆ U ∪ V))
    (_root_.Topology.IsOpenEmbedding.inclusion subset_union_right
      (hV.preimage continuous_subtype_val)))

private theorem compact_mayerVietoris_exact_sum (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) :
    Function.Exact (compactMayerVietorisDifference n U V hU hV)
      (compactMayerVietorisSum n U V hU hV) := by
  rintro ⟨a, b⟩
  simpa only [compactMayerVietorisDifference, compactMayerVietorisSum,
    LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply, LinearMap.neg_apply,
    Set.mem_range, Prod.mk.injEq] using
    integralCompactlySupportedCohomology_mayerVietoris_exact_middle n U V hU hV a b

private theorem compact_mayerVietoris_exact_connecting (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) :
    Function.Exact (compactMayerVietorisSum n U V hU hV)
      (integralCompactlySupportedMayerVietorisConnecting n U V hU hV) := by
  intro x
  simpa only [compactMayerVietorisSum, LinearMap.coprod_apply, Set.mem_range,
    Prod.exists] using
    integralCompactlySupportedCohomology_mayerVietoris_exact_union n U V hU hV x

private theorem compact_mayerVietoris_exact_difference (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) :
    Function.Exact (integralCompactlySupportedMayerVietorisConnecting n U V hU hV)
      (compactMayerVietorisDifference (n + 1) U V hU hV) := by
  intro x
  simpa only [compactMayerVietorisDifference, LinearMap.prod_apply, Function.prod_apply, LinearMap.neg_apply,
    Prod.mk_eq_zero, neg_eq_zero, Set.mem_range] using
    integralCompactlySupportedCohomology_mayerVietoris_exact_inter n U V hU hV x

private theorem compact_union_inclusion_bijective (k : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : ∀ x : X, x ∈ U ∨ x ∈ V) :
    Function.Bijective (integralCompactlySupportedCohomologyPushforward k
      (singularSubspaceInclusion (U ∪ V)) (hU.union hV).isOpenEmbedding_subtypeVal) := by
  let e : ↥(U ∪ V) ≃ₜ X :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hcover x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk (fun x => hcover x) }
  exact integralCompactlySupportedCohomologyPushforward_homeomorph_bijective k e

private theorem cap_bijective_of_two_open_diagram
    (k r : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology (r + 1) X)
    (DU : integralCompactlySupportedCohomology k U →ₗ[ℤ] integralSingularHomology (r + 1) U)
    (DV : integralCompactlySupportedCohomology k V →ₗ[ℤ] integralSingularHomology (r + 1) V)
    (DW : integralCompactlySupportedCohomology k ↥(U ∩ V) →ₗ[ℤ] integralSingularHomology (r + 1) ↥(U ∩ V))
    (EU : integralCompactlySupportedCohomology (k + 1) U →ₗ[ℤ] integralSingularHomology r U)
    (EV : integralCompactlySupportedCohomology (k + 1) V →ₗ[ℤ] integralSingularHomology r V)
    (EW : integralCompactlySupportedCohomology (k + 1) ↥(U ∩ V) →ₗ[ℤ] integralSingularHomology r ↥(U ∩ V))
    (hWU : (integralSingularHomologyMap (r + 1)
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))).comp DW =
      DU.comp (integralCompactlySupportedCohomologyPushforward k
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
          ((hU.inter hV).preimage continuous_subtype_val))))
    (hWV : (integralSingularHomologyMap (r + 1)
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))).comp DW =
      DV.comp (integralCompactlySupportedCohomologyPushforward k
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
          ((hU.inter hV).preimage continuous_subtype_val))))
    (hEWU : (integralSingularHomologyMap r
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))).comp EW =
      EU.comp (integralCompactlySupportedCohomologyPushforward (k + 1)
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
          ((hU.inter hV).preimage continuous_subtype_val))))
    (hEWV : (integralSingularHomologyMap r
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))).comp EW =
      EV.comp (integralCompactlySupportedCohomologyPushforward (k + 1)
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
          ((hU.inter hV).preimage continuous_subtype_val))))
    (hUX : (integralSingularHomologyMap (r + 1) (singularSubspaceInclusion U)).comp DU =
      DX.comp (integralCompactlySupportedCohomologyPushforward k
        (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal))
    (hVX : (integralSingularHomologyMap (r + 1) (singularSubspaceInclusion V)).comp DV =
      DX.comp (integralCompactlySupportedCohomologyPushforward k
        (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal))
    (hconn : ∀ α : integralCompactlySupportedCohomology k ↥(U ∪ V),
      EW (integralCompactlySupportedMayerVietorisConnecting k U V hU hV α) =
        (-1 : ℤ) ^ (k + 1) •
          Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
            (TopCat.of X) U V hU hV hcover r
            (DX (integralCompactlySupportedCohomologyPushforward k
              (singularSubspaceInclusion (U ∪ V)) (hU.union hV).isOpenEmbedding_subtypeVal α)))
    (hDW : Function.Surjective DW) (hDU : Function.Bijective DU)
    (hDV : Function.Bijective DV) (hEW : Function.Bijective EW)
    (hEU : Function.Injective EU) (hEV : Function.Injective EV) :
    Function.Bijective DX := by
  let f₁ := compactMayerVietorisDifference k U V hU hV
  let f₂ := compactMayerVietorisSum k U V hU hV
  let f₃ := integralCompactlySupportedMayerVietorisConnecting k U V hU hV
  let f₄ := compactMayerVietorisDifference (k + 1) U V hU hV
  let g₁ := Homology.singularMayerVietorisDifferenceMap integralSingularCoefficients
    (TopCat.of X) U V (r + 1)
  let g₂ := Homology.singularMayerVietorisSumMap integralSingularCoefficients
    (TopCat.of X) U V (r + 1)
  let g₃ := (Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover r).hom
  let g₄ := Homology.singularMayerVietorisDifferenceMap integralSingularCoefficients
    (TopCat.of X) U V r
  let P := integralCompactlySupportedCohomologyPushforward k
    (singularSubspaceInclusion (U ∪ V)) (hU.union hV).isOpenEmbedding_subtypeVal
  let sign := (-1 : ℤ) ^ (k + 1)
  have hsign : sign * sign = 1 := by simp [sign, ← mul_pow]
  have hsign_smul {M : Type} [AddCommGroup M] [Module ℤ M] (x : M) :
      sign • (sign • x) = x := by rw [← mul_smul, hsign, one_smul]
  have hc₁ : g₁.comp DW = (DU.prodMap DV).comp f₁ := by
    ext a
    · exact LinearMap.congr_fun hWU a
    · change -integralSingularHomologyMap (r + 1)
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) (DW a) = DV (-_)
      have h := LinearMap.congr_fun hWV a
      dsimp only [LinearMap.comp_apply] at h
      rw [h, map_neg]
  have hc₂ : g₂.comp (DU.prodMap DV) = (DX.comp P).comp f₂ := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change integralSingularHomologyMap (r + 1) (singularSubspaceInclusion U) (DU a) +
      integralSingularHomologyMap (r + 1) (singularSubspaceInclusion V) (DV b) = _
    have hu := LinearMap.congr_fun hUX a
    have hv := LinearMap.congr_fun hVX b
    dsimp only [LinearMap.comp_apply] at hu hv
    rw [hu, hv]
    change DX _ + DX _ = DX (P (_ + _))
    rw [map_add, map_add]
    congr 1
    · have h := LinearMap.congr_fun (integralCompactlySupportedCohomologyPushforward_comp k
        (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V))
        (singularSubspaceInclusion (U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_left
          (hU.preimage continuous_subtype_val)) (hU.union hV).isOpenEmbedding_subtypeVal) a
      exact congrArg DX h
    · have h := LinearMap.congr_fun (integralCompactlySupportedCohomologyPushforward_comp k
        (ContinuousMap.inclusion (subset_union_right : V ⊆ U ∪ V))
        (singularSubspaceInclusion (U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_right
          (hV.preimage continuous_subtype_val)) (hU.union hV).isOpenEmbedding_subtypeVal) b
      exact congrArg DX h
  have hc₃ : g₃.comp (DX.comp P) = (sign • EW).comp f₃ := by
    ext a
    change g₃ (DX (P a)) = sign • EW (f₃ a)
    rw [hconn]
    exact (hsign_smul (g₃ (DX (P a)))).symm
  have hc₄ : g₄.comp (sign • EW) = (sign • (EU.prodMap EV)).comp f₄ := by
    ext a
    · change integralSingularHomologyMap r
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) (sign • EW a) =
          sign • EU _
      have h := LinearMap.congr_fun hEWU a
      dsimp only [LinearMap.comp_apply] at h
      have hm := (integralSingularHomologyMap r
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))).toAddMonoidHom.map_zsmul
          sign (EW a)
      exact hm.trans (congrArg (fun z => sign • z) h)
    · change -integralSingularHomologyMap r
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) (sign • EW a) =
          sign • EV (-_)
      have h := LinearMap.congr_fun hEWV a
      dsimp only [LinearMap.comp_apply] at h
      have hm := (integralSingularHomologyMap r
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))).toAddMonoidHom.map_zsmul
          sign (EW a)
      refine (congrArg Neg.neg hm).trans ((congrArg (fun z => -(sign • z)) h).trans ?_)
      exact (zsmul_neg _ sign).symm.trans
        (congrArg (fun z => sign • z) (map_neg EV _).symm)
  have hsEW : Function.Bijective (sign • EW) := by
    constructor
    · intro a b hab
      apply hEW.injective
      exact (hsign_smul (EW a)).symm.trans
        ((congrArg (fun y => sign • y) hab).trans (hsign_smul (EW b)))
    · intro z
      obtain ⟨a, ha⟩ := hEW.surjective (sign • z)
      refine ⟨a, ?_⟩
      change sign • EW a = z
      rw [ha, hsign_smul]
  have hsEUV : Function.Injective (sign • (EU.prodMap EV)) := by
    intro a b hab
    apply hEU.prodMap hEV
    exact (hsign_smul ((EU.prodMap EV) a)).symm.trans
      ((congrArg (fun y => sign • y) hab).trans (hsign_smul ((EU.prodMap EV) b)))
  have hmid := LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ DW (DU.prodMap DV) (DX.comp P) (sign • EW)
    (sign • (EU.prodMap EV)) hc₁ hc₂ hc₃ hc₄
    (compact_mayerVietoris_exact_sum k U V hU hV)
    (compact_mayerVietoris_exact_connecting k U V hU hV)
    (compact_mayerVietoris_exact_difference k U V hU hV)
    (Homology.singularMayerVietoris_exact_sum integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover (r + 1))
    (Homology.singularMayerVietoris_exact_connecting integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover r)
    (Homology.singularMayerVietoris_exact_difference integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover r)
    hDW (hDU.prodMap hDV) hsEW hsEUV
  have hP := compact_union_inclusion_bijective k U V hU hV hcover
  exact ⟨fun a b hab => by
    obtain ⟨a', rfl⟩ := hP.surjective a
    obtain ⟨b', rfl⟩ := hP.surjective b
    exact congrArg P (hmid.injective hab), fun x => by
      obtain ⟨a, ha⟩ := hmid.surjective x
      exact ⟨P a, ha⟩⟩

theorem integralCompactlySupportedCohomology_cap_bijective_succ_of_two_open_cover
    (k r : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (cX : ∀ K : Compacts X, integralRelativeHomology (k + r + 1) (K : Set X)ᶜ)
    (cU : ∀ K : Compacts U, integralRelativeHomology (k + r + 1) (K : Set U)ᶜ)
    (cV : ∀ K : Compacts V, integralRelativeHomology (k + r + 1) (K : Set V)ᶜ)
    (cW : ∀ K : Compacts ↥(U ∩ V), integralRelativeHomology (k + r + 1) (K : Set ↥(U ∩ V))ᶜ)
    (hXfamily : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap (k + r + 1) (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hcUX : ∀ K : Compacts U,
      integralRelativeHomologyMap (k + r + 1) (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cU K) =
          cX (K.map (singularSubspaceInclusion U) (singularSubspaceInclusion U).continuous))
    (hcVX : ∀ K : Compacts V,
      integralRelativeHomologyMap (k + r + 1) (singularSubspaceInclusion V)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cV K) =
          cX (K.map (singularSubspaceInclusion V) (singularSubspaceInclusion V).continuous))
    (hcWX : ∀ K : Compacts ↥(U ∩ V),
      integralRelativeHomologyMap (k + r + 1) (singularSubspaceInclusion (U ∩ V))
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cW K) =
          cX (K.map (singularSubspaceInclusion (U ∩ V)) (singularSubspaceInclusion (U ∩ V)).continuous))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology (r + 1) X)
    (DU : integralCompactlySupportedCohomology k U →ₗ[ℤ] integralSingularHomology (r + 1) U)
    (DV : integralCompactlySupportedCohomology k V →ₗ[ℤ] integralSingularHomology (r + 1) V)
    (DW : integralCompactlySupportedCohomology k ↥(U ∩ V) →ₗ[ℤ] integralSingularHomology (r + 1) ↥(U ∩ V))
    (EU : integralCompactlySupportedCohomology (k + 1) U →ₗ[ℤ] integralSingularHomology r U)
    (EV : integralCompactlySupportedCohomology (k + 1) V →ₗ[ℤ] integralSingularHomology r V)
    (EW : integralCompactlySupportedCohomology (k + 1) ↥(U ∩ V) →ₗ[ℤ] integralSingularHomology r ↥(U ∩ V))
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k (r + 1) α (cX K))
    (hDU : ∀ (K : Compacts U) (α : integralRelativeCohomology k (K : Set U)ᶜ),
      DU (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k (r + 1) α (cU K))
    (hDV : ∀ (K : Compacts V) (α : integralRelativeCohomology k (K : Set V)ᶜ),
      DV (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set V)ᶜ k (r + 1) α (cV K))
    (hDW : ∀ (K : Compacts ↥(U ∩ V)) (α : integralRelativeCohomology k (K : Set ↥(U ∩ V))ᶜ),
      DW (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set ↥(U ∩ V))ᶜ k (r + 1) α (cW K))
    (hEU : ∀ (K : Compacts U) (α : integralRelativeCohomology (k + 1) (K : Set U)ᶜ),
      EU (integralRelativeToCompactlySupportedCohomology (k + 1) K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ (k + 1) r α
          ((eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set U)ᶜ)
            (show k + r + 1 = (k + 1) + r by omega))) (cU K)))
    (hEV : ∀ (K : Compacts V) (α : integralRelativeCohomology (k + 1) (K : Set V)ᶜ),
      EV (integralRelativeToCompactlySupportedCohomology (k + 1) K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set V)ᶜ (k + 1) r α
          ((eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set V)ᶜ)
            (show k + r + 1 = (k + 1) + r by omega))) (cV K)))
    (hEW : ∀ (K : Compacts ↥(U ∩ V)) (α : integralRelativeCohomology (k + 1) (K : Set ↥(U ∩ V))ᶜ),
      EW (integralRelativeToCompactlySupportedCohomology (k + 1) K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set ↥(U ∩ V))ᶜ (k + 1) r α
          ((eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set ↥(U ∩ V))ᶜ)
            (show k + r + 1 = (k + 1) + r by omega))) (cW K)))
    (hsurjDW : Function.Surjective DW) (hbijDU : Function.Bijective DU)
    (hbijDV : Function.Bijective DV) (hbijEW : Function.Bijective EW)
    (hinjEU : Function.Injective EU) (hinjEV : Function.Injective EV) :
    Function.Bijective DX := by
  have hUfamily := compact_homology_family_coherent_of_map (k + r + 1)
    (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal cU cX hXfamily hcUX
  have hVfamily := compact_homology_family_coherent_of_map (k + r + 1)
    (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal cV cX hXfamily hcVX
  have hWfamily := compact_homology_family_coherent_of_map (k + r + 1)
    (singularSubspaceInclusion (U ∩ V)) (hU.inter hV).isOpenEmbedding_subtypeVal
    cW cX hXfamily hcWX
  have hdegree : k + r + 1 = (k + 1) + r := by omega
  let cUnext (K : Compacts U) : integralRelativeHomology ((k + 1) + r) (K : Set U)ᶜ :=
    (eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set U)ᶜ) hdegree)) (cU K)
  have hUnext (K L : Compacts U) (h : K ≤ L) :
      integralRelativeHomologyMap ((k + 1) + r) (ContinuousMap.id U)
        (show (L : Set U)ᶜ ⊆ (K : Set U)ᶜ from compl_subset_compl.mpr h) (cUnext L) = cUnext K := by
    exact (relative_homology_map_cast hdegree (ContinuousMap.id U)
      (show (L : Set U)ᶜ ⊆ (K : Set U)ᶜ from compl_subset_compl.mpr h) (cU L)).trans
        (congrArg (fun c => (eqToHom (congrArg
          (fun n => integralRelativeHomology n (K : Set U)ᶜ) hdegree)) c)
          (hUfamily K L h))
  let cVnext (K : Compacts V) : integralRelativeHomology ((k + 1) + r) (K : Set V)ᶜ :=
    (eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set V)ᶜ) hdegree)) (cV K)
  have hVnext (K L : Compacts V) (h : K ≤ L) :
      integralRelativeHomologyMap ((k + 1) + r) (ContinuousMap.id V)
        (show (L : Set V)ᶜ ⊆ (K : Set V)ᶜ from compl_subset_compl.mpr h) (cVnext L) = cVnext K := by
    exact (relative_homology_map_cast hdegree (ContinuousMap.id V)
      (show (L : Set V)ᶜ ⊆ (K : Set V)ᶜ from compl_subset_compl.mpr h) (cV L)).trans
        (congrArg (fun c => (eqToHom (congrArg
          (fun n => integralRelativeHomology n (K : Set V)ᶜ) hdegree)) c)
          (hVfamily K L h))
  let cWnext (K : Compacts ↥(U ∩ V)) : integralRelativeHomology ((k + 1) + r) (K : Set ↥(U ∩ V))ᶜ :=
    (eqToHom (congrArg (fun n => integralRelativeHomology n (K : Set ↥(U ∩ V))ᶜ) hdegree)) (cW K)
  have hWnext (K L : Compacts ↥(U ∩ V)) (h : K ≤ L) :
      integralRelativeHomologyMap ((k + 1) + r) (ContinuousMap.id ↥(U ∩ V))
        (show (L : Set ↥(U ∩ V))ᶜ ⊆ (K : Set ↥(U ∩ V))ᶜ from compl_subset_compl.mpr h) (cWnext L) = cWnext K := by
    exact (relative_homology_map_cast hdegree (ContinuousMap.id ↥(U ∩ V))
      (show (L : Set ↥(U ∩ V))ᶜ ⊆ (K : Set ↥(U ∩ V))ᶜ from compl_subset_compl.mpr h) (cW L)).trans
        (congrArg (fun c => (eqToHom (congrArg
          (fun n => integralRelativeHomology n (K : Set ↥(U ∩ V))ᶜ) hdegree)) c)
          (hWfamily K L h))
  have hcWU := integralRelativeHomology_family_map_of_comp (k + r + 1)
    (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) (singularSubspaceInclusion U)
    (Set.inclusion_injective inter_subset_left) hU.isOpenEmbedding_subtypeVal
    cW cU cX hcWX hcUX
  have hcWUnext (K : Compacts ↥(U ∩ V)) :
      integralRelativeHomologyMap ((k + 1) + r)
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
        (mapsTo_iff_image_subset.mpr (image_compl_subset (Set.inclusion_injective inter_subset_left)))
        (cWnext K) = cUnext (K.map (ContinuousMap.inclusion inter_subset_left)
          (ContinuousMap.inclusion inter_subset_left).continuous) := by
    dsimp only [cWnext, cUnext]
    rw [relative_homology_map_cast hdegree, hcWU]
    rfl
  have hcWV := integralRelativeHomology_family_map_of_comp (k + r + 1)
    (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) (singularSubspaceInclusion V)
    (Set.inclusion_injective inter_subset_right) hV.isOpenEmbedding_subtypeVal
    cW cV cX hcWX hcVX
  have hcWVnext (K : Compacts ↥(U ∩ V)) :
      integralRelativeHomologyMap ((k + 1) + r)
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
        (mapsTo_iff_image_subset.mpr (image_compl_subset (Set.inclusion_injective inter_subset_right)))
        (cWnext K) = cVnext (K.map (ContinuousMap.inclusion inter_subset_right)
          (ContinuousMap.inclusion inter_subset_right).continuous) := by
    dsimp only [cWnext, cVnext]
    rw [relative_homology_map_cast hdegree, hcWV]
    rfl
  apply cap_bijective_of_two_open_diagram k r U V hU hV hcover
    DX DU DV DW EU EV EW
  · exact prescribed_cap_natural k (r + 1)
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
      (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
        ((hU.inter hV).preimage continuous_subtype_val))
      cW cU hWfamily hUfamily hcWU
      DW DU hDW hDU
  · exact prescribed_cap_natural k (r + 1)
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
      (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
        ((hU.inter hV).preimage continuous_subtype_val))
      cW cV hWfamily hVfamily hcWV
      DW DV hDW hDV
  · exact prescribed_cap_natural (k + 1) r
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
      (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
        ((hU.inter hV).preimage continuous_subtype_val))
      cWnext cUnext hWnext hUnext hcWUnext
      EW EU hEW hEU
  · exact prescribed_cap_natural (k + 1) r
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
      (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
        ((hU.inter hV).preimage continuous_subtype_val))
      cWnext cVnext hWnext hVnext hcWVnext
      EW EV hEW hEV
  · exact prescribed_cap_natural k (r + 1) (singularSubspaceInclusion U)
      hU.isOpenEmbedding_subtypeVal cU cX hUfamily hXfamily hcUX DU DX hDU hDX
  · exact prescribed_cap_natural k (r + 1) (singularSubspaceInclusion V)
      hV.isOpenEmbedding_subtypeVal cV cX hVfamily hXfamily hcVX DV DX hDV hDX
  · apply integralCompactlySupportedCohomology_cap_mayerVietoris k r U V hU hV hcover
      cX cWnext hXfamily ?_ DX EW hDX hEW
    intro K
    dsimp only [cWnext]
    rw [relative_homology_map_cast hdegree, hcWX]
    rfl
  · exact hsurjDW
  · exact hbijDU
  · exact hbijDV
  · exact hbijEW
  · exact hinjEU
  · exact hinjEV

private theorem cap_bijective_zero_of_two_open_diagram
    (k : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology 0 X)
    (DU : integralCompactlySupportedCohomology k U →ₗ[ℤ] integralSingularHomology 0 U)
    (DV : integralCompactlySupportedCohomology k V →ₗ[ℤ] integralSingularHomology 0 V)
    (DW : integralCompactlySupportedCohomology k ↥(U ∩ V) →ₗ[ℤ] integralSingularHomology 0 ↥(U ∩ V))
    (hWU : (integralSingularHomologyMap 0
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))).comp DW =
      DU.comp (integralCompactlySupportedCohomologyPushforward k
        (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
          ((hU.inter hV).preimage continuous_subtype_val))))
    (hWV : (integralSingularHomologyMap 0
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))).comp DW =
      DV.comp (integralCompactlySupportedCohomologyPushforward k
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
        (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
          ((hU.inter hV).preimage continuous_subtype_val))))
    (hUX : (integralSingularHomologyMap 0 (singularSubspaceInclusion U)).comp DU =
      DX.comp (integralCompactlySupportedCohomologyPushforward k
        (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal))
    (hVX : (integralSingularHomologyMap 0 (singularSubspaceInclusion V)).comp DV =
      DX.comp (integralCompactlySupportedCohomologyPushforward k
        (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal))
    (hDW : Function.Surjective DW) (hDU : Function.Bijective DU)
    (hDV : Function.Bijective DV)
    [Subsingleton (integralCompactlySupportedCohomology (k + 1) ↥(U ∩ V))] :
    Function.Bijective DX := by
  let f₁ := compactMayerVietorisDifference k U V hU hV
  let f₂ := compactMayerVietorisSum k U V hU hV
  let g₁ := Homology.singularMayerVietorisDifferenceMap integralSingularCoefficients
    (TopCat.of X) U V 0
  let g₂ := Homology.singularMayerVietorisSumMap integralSingularCoefficients
    (TopCat.of X) U V 0
  let P := integralCompactlySupportedCohomologyPushforward k
    (singularSubspaceInclusion (U ∪ V)) (hU.union hV).isOpenEmbedding_subtypeVal
  have hc₁ : g₁.comp DW = (DU.prodMap DV).comp f₁ := by
    ext a
    · exact LinearMap.congr_fun hWU a
    · change -integralSingularHomologyMap 0
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) (DW a) = DV (-_)
      have h := LinearMap.congr_fun hWV a
      dsimp only [LinearMap.comp_apply] at h
      rw [h, map_neg]
  have hc₂ : g₂.comp (DU.prodMap DV) = (DX.comp P).comp f₂ := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change integralSingularHomologyMap 0 (singularSubspaceInclusion U) (DU a) +
      integralSingularHomologyMap 0 (singularSubspaceInclusion V) (DV b) = _
    have hu := LinearMap.congr_fun hUX a
    have hv := LinearMap.congr_fun hVX b
    dsimp only [LinearMap.comp_apply] at hu hv
    rw [hu, hv]
    change DX _ + DX _ = DX (P (_ + _))
    rw [map_add, map_add]
    congr 1
    · have h := LinearMap.congr_fun (integralCompactlySupportedCohomologyPushforward_comp k
        (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V))
        (singularSubspaceInclusion (U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_left
          (hU.preimage continuous_subtype_val)) (hU.union hV).isOpenEmbedding_subtypeVal) a
      exact congrArg DX h
    · have h := LinearMap.congr_fun (integralCompactlySupportedCohomologyPushforward_comp k
        (ContinuousMap.inclusion (subset_union_right : V ⊆ U ∪ V))
        (singularSubspaceInclusion (U ∪ V))
        (_root_.Topology.IsOpenEmbedding.inclusion subset_union_right
          (hV.preimage continuous_subtype_val)) (hU.union hV).isOpenEmbedding_subtypeVal) b
      exact congrArg DX h
  have hf₂ : Function.Surjective f₂ := by
    intro x
    obtain ⟨a, b, hab⟩ :=
      (integralCompactlySupportedCohomology_mayerVietoris_exact_union k U V hU hV x).mp
        (Subsingleton.elim _ _)
    exact ⟨(a, b), hab⟩
  have hmid := LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    f₁ f₂ g₁ g₂ DW (DU.prodMap DV) (DX.comp P) hc₁ hc₂
    (compact_mayerVietoris_exact_sum k U V hU hV)
    (Homology.singularMayerVietoris_exact_sum integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover 0)
    hDW (hDU.prodMap hDV) hf₂
    (Homology.singularMayerVietorisSumMap_zero_surjective integralSingularCoefficients
      (TopCat.of X) U V hcover)
  have hP := compact_union_inclusion_bijective k U V hU hV hcover
  exact ⟨fun a b hab => by
    obtain ⟨a', rfl⟩ := hP.surjective a
    obtain ⟨b', rfl⟩ := hP.surjective b
    exact congrArg P (hmid.injective hab), fun x => by
      obtain ⟨a, ha⟩ := hmid.surjective x
      exact ⟨P a, ha⟩⟩

theorem integralCompactlySupportedCohomology_cap_bijective_zero_of_two_open_cover
    (k : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (cX : ∀ K : Compacts X, integralRelativeHomology k (K : Set X)ᶜ)
    (cU : ∀ K : Compacts U, integralRelativeHomology k (K : Set U)ᶜ)
    (cV : ∀ K : Compacts V, integralRelativeHomology k (K : Set V)ᶜ)
    (cW : ∀ K : Compacts ↥(U ∩ V), integralRelativeHomology k (K : Set ↥(U ∩ V))ᶜ)
    (hXfamily : ∀ (K L : Compacts X) (h : K ≤ L),
      integralRelativeHomologyMap k (ContinuousMap.id X)
        (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (cX L) = cX K)
    (hcUX : ∀ K : Compacts U,
      integralRelativeHomologyMap k (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cU K) =
          cX (K.map (singularSubspaceInclusion U) (singularSubspaceInclusion U).continuous))
    (hcVX : ∀ K : Compacts V,
      integralRelativeHomologyMap k (singularSubspaceInclusion V)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cV K) =
          cX (K.map (singularSubspaceInclusion V) (singularSubspaceInclusion V).continuous))
    (hcWX : ∀ K : Compacts ↥(U ∩ V),
      integralRelativeHomologyMap k (singularSubspaceInclusion (U ∩ V))
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)) (cW K) =
          cX (K.map (singularSubspaceInclusion (U ∩ V)) (singularSubspaceInclusion (U ∩ V)).continuous))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology 0 X)
    (DU : integralCompactlySupportedCohomology k U →ₗ[ℤ] integralSingularHomology 0 U)
    (DV : integralCompactlySupportedCohomology k V →ₗ[ℤ] integralSingularHomology 0 V)
    (DW : integralCompactlySupportedCohomology k ↥(U ∩ V) →ₗ[ℤ] integralSingularHomology 0 ↥(U ∩ V))
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k 0 α (cX K))
    (hDU : ∀ (K : Compacts U) (α : integralRelativeCohomology k (K : Set U)ᶜ),
      DU (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k 0 α (cU K))
    (hDV : ∀ (K : Compacts V) (α : integralRelativeCohomology k (K : Set V)ᶜ),
      DV (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set V)ᶜ k 0 α (cV K))
    (hDW : ∀ (K : Compacts ↥(U ∩ V)) (α : integralRelativeCohomology k (K : Set ↥(U ∩ V))ᶜ),
      DW (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set ↥(U ∩ V))ᶜ k 0 α (cW K))
    (hsurjDW : Function.Surjective DW) (hbijDU : Function.Bijective DU)
    (hbijDV : Function.Bijective DV)
    [Subsingleton (integralCompactlySupportedCohomology (k + 1) ↥(U ∩ V))] :
    Function.Bijective DX := by
  have hUfamily := compact_homology_family_coherent_of_map k
    (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal cU cX hXfamily hcUX
  have hVfamily := compact_homology_family_coherent_of_map k
    (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal cV cX hXfamily hcVX
  have hWfamily := compact_homology_family_coherent_of_map k
    (singularSubspaceInclusion (U ∩ V)) (hU.inter hV).isOpenEmbedding_subtypeVal
    cW cX hXfamily hcWX
  have hcWU := integralRelativeHomology_family_map_of_comp k
    (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) (singularSubspaceInclusion U)
    (Set.inclusion_injective inter_subset_left) hU.isOpenEmbedding_subtypeVal
    cW cU cX hcWX hcUX
  have hcWV := integralRelativeHomology_family_map_of_comp k
    (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) (singularSubspaceInclusion V)
    (Set.inclusion_injective inter_subset_right) hV.isOpenEmbedding_subtypeVal
    cW cV cX hcWX hcVX
  apply cap_bijective_zero_of_two_open_diagram k U V hU hV hcover DX DU DV DW
  · exact prescribed_cap_natural k 0
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
      (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_left
        ((hU.inter hV).preimage continuous_subtype_val))
      cW cU hWfamily hUfamily hcWU DW DU hDW hDU
  · exact prescribed_cap_natural k 0
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
      (_root_.Topology.IsOpenEmbedding.inclusion inter_subset_right
        ((hU.inter hV).preimage continuous_subtype_val))
      cW cV hWfamily hVfamily hcWV DW DV hDW hDV
  · exact prescribed_cap_natural k 0 (singularSubspaceInclusion U)
      hU.isOpenEmbedding_subtypeVal cU cX hUfamily hXfamily hcUX DU DX hDU hDX
  · exact prescribed_cap_natural k 0 (singularSubspaceInclusion V)
      hV.isOpenEmbedding_subtypeVal cV cX hVfamily hXfamily hcVX DV DX hDV hDX
  · exact hsurjDW
  · exact hbijDU
  · exact hbijDV

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/CompactlySupportedCohomology/CapGluing.lean ======
