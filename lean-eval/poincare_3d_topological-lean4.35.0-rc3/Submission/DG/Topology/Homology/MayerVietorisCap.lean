-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/MayerVietoris.lean, DifferentialGeometry/Topology/Homology/CapSupport.lean, DifferentialGeometry/Topology/Homology/MayerVietorisCap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import Submission.DG.Topology.Homology.SmallChains.Union
import Submission.DG.Topology.Homology.SmallChains.QuasiIso
import Submission.DG.External.CanonicalTopology.Topology.Homology.CapProduct
import Submission.DG.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/MayerVietoris.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
noncomputable section
universe u
namespace DifferentialGeometry.Homology

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  (X : TopCat.{u}) (s t : Set X)

private theorem twoSetFamily_open (hs : IsOpen s) (ht : IsOpen t) :
    ∀ b, IsOpen (twoSetFamily X s t b) := by
  intro b
  cases b
  · exact ht
  · exact hs

private theorem twoSetFamily_cover (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) :
    ∀ x : X, ∃ b, x ∈ twoSetFamily X s t b := by
  intro x
  rcases hcover x with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

def singularMayerVietorisConnectingMap
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex R).homology (n + 1) ⟶
      ((TopCat.toSSet.obj (TopCat.of (s ∩ t : Set X))).chainComplex R).homology n :=
  (smallChainHomologyIso X (twoSetFamily X s t) R
    (twoSetFamily_open X s t hs ht) (twoSetFamily_cover X s t hcover) (n + 1)).inv ≫
      (subspaceSmallShortExact X s t R).δ (n + 1) n (by simp)

@[simp]
theorem small_inclusion_singularMayerVietorisConnectingMap
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ) :
    HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) (n + 1) ≫
      singularMayerVietorisConnectingMap R X s t hs ht hcover n =
      (subspaceSmallShortExact X s t R).δ (n + 1) n (by simp) := by
  change (smallChainHomologyIso X (twoSetFamily X s t) R
      (twoSetFamily_open X s t hs ht) (twoSetFamily_cover X s t hcover) (n + 1)).hom ≫
    ((smallChainHomologyIso X (twoSetFamily X s t) R
      (twoSetFamily_open X s t hs ht) (twoSetFamily_cover X s t hcover) (n + 1)).inv ≫ _) = _
  rw [Iso.hom_inv_id_assoc]

private theorem chain_biprod_component_ext
    {K L : ChainComplex (ModuleCat.{u} k) ℕ} (n : ℕ) (z w : (K ⊞ L).X n)
    (hfst : (biprod.fst : K ⊞ L ⟶ K).f n z = (biprod.fst : K ⊞ L ⟶ K).f n w)
    (hsnd : (biprod.snd : K ⊞ L ⟶ L).f n z = (biprod.snd : K ⊞ L ⟶ L).f n w) :
    z = w := by
  have hz := congrArg (fun f : (K ⊞ L).X n ⟶ (K ⊞ L).X n => f z)
    (HomologicalComplex.biprod_total_f K L n)
  have hw := congrArg (fun f : (K ⊞ L).X n ⟶ (K ⊞ L).X n => f w)
    (HomologicalComplex.biprod_total_f K L n)
  change (biprod.inl : K ⟶ K ⊞ L).f n ((biprod.fst : K ⊞ L ⟶ K).f n z) +
    (biprod.inr : L ⟶ K ⊞ L).f n ((biprod.snd : K ⊞ L ⟶ L).f n z) = z at hz
  change (biprod.inl : K ⟶ K ⊞ L).f n ((biprod.fst : K ⊞ L ⟶ K).f n w) +
    (biprod.inr : L ⟶ K ⊞ L).f n ((biprod.snd : K ⊞ L ⟶ L).f n w) = w at hw
  rw [hfst, hsnd] at hz
  exact hz.symm.trans hw

theorem singularMayerVietorisConnectingMap_representative
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t) (n : ℕ)
    (c : LinearMap.ker ((subspaceSmallShortComplex X s t R).X₃.sc (n + 1)).g.hom)
    (a : ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).X (n + 1))
    (b : ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R).X (n + 1))
    (hc : (SSet.chainComplexMap (firstSubspaceToSmall X s t) R).f (n + 1) a +
      (SSet.chainComplexMap (secondSubspaceToSmall X s t) R).f (n + 1) b = c.val)
    (z : LinearMap.ker ((subspaceSmallShortComplex X s t R).X₁.sc n).g.hom)
    (ha : (SSet.chainComplexMap (TopCat.toSSet.map
        (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R).f n z.val =
      ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).d (n + 1) n a)
    (hb : -(SSet.chainComplexMap (TopCat.toSSet.map
        (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R).f n z.val =
      ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R).d (n + 1) n b) :
    singularMayerVietorisConnectingMap R X s t hs ht hcover n
      (HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) (n + 1)
        (DifferentialGeometry.Topology.moduleHomologyClass
          ((subspaceSmallShortComplex X s t R).X₃.sc (n + 1)) c)) =
      DifferentialGeometry.Topology.moduleHomologyClass
        ((subspaceSmallShortComplex X s t R).X₁.sc n) z := by
  let K := (TopCat.toSSet.obj (TopCat.of s)).chainComplex R
  let L := (TopCat.toSSet.obj (TopCat.of t)).chainComplex R
  let w : (K ⊞ L).X (n + 1) :=
    (biprod.inl : K ⟶ K ⊞ L).f (n + 1) a +
      (biprod.inr : L ⟶ K ⊞ L).f (n + 1) b
  have hw : (subspaceSmallShortComplex X s t R).g.f (n + 1) w = c.val := by
    dsimp [w, subspaceSmallShortComplex, DifferentialGeometry.ShortComplex.pushoutShortComplex]
    simp only [map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      biprod.inl_desc, biprod.inr_desc]
    exact hc
  have hd : (subspaceSmallShortComplex X s t R).f.f n z.val =
      (K ⊞ L).d (n + 1) n w := by
    apply chain_biprod_component_ext n
    · have hl := congrArg (fun f => f.f n z.val)
        (biprod.lift_fst
          (SSet.chainComplexMap (TopCat.toSSet.map
            (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R)
          (-(SSet.chainComplexMap (TopCat.toSSet.map
            (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R)))
      change (biprod.fst : K ⊞ L ⟶ K).f n
          ((subspaceSmallShortComplex X s t R).f.f n z.val) = _ at hl
      rw [hl, ha]
      have hm := congrArg (fun f => f w) ((biprod.fst : K ⊞ L ⟶ K).comm (n + 1) n)
      change K.d (n + 1) n ((biprod.fst : K ⊞ L ⟶ K).f (n + 1) w) = _ at hm
      simp only [ModuleCat.comp_apply] at hm
      rw [← hm]
      congr 1
      dsimp [w]
      simp [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
    · have hl := congrArg (fun f => f.f n z.val)
        (biprod.lift_snd
          (SSet.chainComplexMap (TopCat.toSSet.map
            (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R)
          (-(SSet.chainComplexMap (TopCat.toSSet.map
            (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R)))
      change (biprod.snd : K ⊞ L ⟶ L).f n
          ((subspaceSmallShortComplex X s t R).f.f n z.val) = _ at hl
      rw [hl]
      change -(SSet.chainComplexMap (TopCat.toSSet.map
        (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R).f n z.val = _
      rw [hb]
      have hm := congrArg (fun f => f w) ((biprod.snd : K ⊞ L ⟶ L).comm (n + 1) n)
      change L.d (n + 1) n ((biprod.snd : K ⊞ L ⟶ L).f (n + 1) w) = _ at hm
      simp only [ModuleCat.comp_apply] at hm
      rw [← hm]
      congr 1
      dsimp [w]
      simp [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
  have h := congrArg (fun f => f (DifferentialGeometry.Topology.moduleHomologyClass
    ((subspaceSmallShortComplex X s t R).X₃.sc (n + 1)) c))
    (small_inclusion_singularMayerVietorisConnectingMap R X s t hs ht hcover n)
  exact h.trans (DifferentialGeometry.Topology.moduleHomologyClass_connecting
    (subspaceSmallShortExact X s t R) (n + 1) n (by simp) c w hw z hd)

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/MayerVietoris.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CapSupport.lean ======
section


noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSingularCapProduct_mem_carrier
    (k m : ℕ) (φ : integralSingularCochain k X) (A : Set X)
    {c : (integralSingularChains X).X (k + m)}
    (hc : c ∈ integralSingularChainsIn (k + m) A) :
    integralSingularCapProduct k m φ c ∈ integralSingularChainsIn m A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨integralSingularCapProduct k m
    (integralSingularCochainPullback k (singularSubspaceInclusion A) φ) b,
    LinearMap.congr_fun (integralSingularCapProduct_natural k m
      (singularSubspaceInclusion A) φ) b⟩

theorem integralSingularCapProduct_eq_zero_of_pullback_eq_zero
    (k m : ℕ) (φ : integralSingularCochain k X) (A : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    {c : (integralSingularChains X).X (k + m)}
    (hc : c ∈ integralSingularChainsIn (k + m) A) :
    integralSingularCapProduct k m φ c = 0 := by
  rw [integralSingularChainsIn_eq_range] at hc
  obtain ⟨b, rfl⟩ := hc
  have h := LinearMap.congr_fun (integralSingularCapProduct_natural k m
    (singularSubspaceInclusion A) φ) b
  simpa only [LinearMap.comp_apply, hφ, map_zero, LinearMap.zero_apply] using h.symm

theorem integralSingularCapProduct_mem_carrier_of_small
    (k m : ℕ) (φ : integralSingularCochain k X) (A B : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion B) φ = 0)
    {c : (integralSingularChains X).X (k + m)}
    (hc : c ∈ integralSingularSmallChains (k + m) (twoSetCover A B)) :
    integralSingularCapProduct k m φ c ∈ integralSingularChainsIn m A := by
  rw [integralSingularTwoSetSmallChains_eq, Submodule.mem_sup] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  rw [map_add, integralSingularCapProduct_eq_zero_of_pullback_eq_zero k m φ B hφ hb,
    add_zero]
  exact integralSingularCapProduct_mem_carrier k m φ A ha

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSingularCapProduct_coboundary_of_boundary_carrier
    (k m : ℕ) (φ : integralSingularCochain k X) (A : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) A) :
    integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c) =
      (-1 : ℤ) ^ (k + 1) • (integralSingularChains X).d (m + 1) m
        (integralSingularCapProduct k (m + 1) φ c) := by
  have h := LinearMap.congr_fun (integralSingularCapProduct_boundary k m φ) c
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
  have heval := map_zsmul
    (LinearMap.applyₗ (R := ℤ) (M₂ := (integralSingularChains X).X m) c)
    ((-1 : ℤ) ^ k) (((integralSingularChains X).d (m + 1) m).hom.comp
      (integralSingularCapProduct k (m + 1) φ))
  rw [integralSingularCapProduct_eq_zero_of_pullback_eq_zero k m φ A hφ hc] at h
  have hp := h.trans (congrArg (fun z =>
    integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom c) + z) heval)
  rw [pow_succ, mul_neg_one, neg_zsmul]
  exact eq_neg_of_add_eq_zero_left hp.symm

theorem integralSingularCapProduct_boundary_eq_zero_of_boundary_carrier
    (k m : ℕ) (φ : integralSingularCochain k X) (A : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    (hdφ : integralSingularCoboundary X k (k + 1) φ = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) A) :
    (integralSingularChains X).d (m + 1) m
      (integralSingularCapProduct k (m + 1) φ c) = 0 := by
  have h := integralSingularCapProduct_coboundary_of_boundary_carrier k m φ A hφ c hc
  rw [hdφ, map_zero, LinearMap.zero_apply] at h
  rcases Nat.even_or_odd (k + 1) with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using h.symm
  · simpa only [hk.neg_one_pow, neg_one_zsmul, neg_eq_zero] using h.symm

private theorem cap_sum_boundary_eq_zero
    (k m : ℕ) (φ ψ : integralSingularCochain k X) (A B : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    (hψ : integralSingularCochainPullback k (singularSubspaceInclusion B) ψ = 0)
    (hd : integralSingularCoboundary X k (k + 1) (φ + ψ) = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B)) :
    (integralSingularChains X).d (m + 1) m
        (integralSingularCapProduct k (m + 1) φ c) +
      (integralSingularChains X).d (m + 1) m
        (integralSingularCapProduct k (m + 1) ψ c) = 0 := by
  have hφc := integralSingularCapProduct_coboundary_of_boundary_carrier k m φ A hφ c
    (integralSingularChainsIn_mono (k + m) inter_subset_left hc)
  have hψc := integralSingularCapProduct_coboundary_of_boundary_carrier k m ψ B hψ c
    (integralSingularChainsIn_mono (k + m) inter_subset_right hc)
  have hsum := congrArg (fun L : integralSingularCochain (k + 1) X =>
    integralSingularCapProduct (k + 1) m L
      (((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom c)) hd
  rw [map_add, map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply,
    hφc, hψc] at hsum
  rcases Nat.even_or_odd (k + 1) with hk | hk
  · simpa only [hk.neg_one_pow, one_zsmul] using hsum
  · have hn := congrArg Neg.neg hsum
    simpa only [hk.neg_one_pow, neg_one_zsmul, neg_neg, neg_add_rev, neg_zero, add_comm] using hn

theorem integralSingularCapProduct_boundary_mem_inter_of_small
    (k m : ℕ) (φ ψ : integralSingularCochain k X) (U V A B : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    (hψ : integralSingularCochainPullback k (singularSubspaceInclusion B) ψ = 0)
    (hd : integralSingularCoboundary X k (k + 1) (φ + ψ) = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hcU : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A))
    (hcV : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B)) :
    (integralSingularChains X).d (m + 1) m
      (integralSingularCapProduct k (m + 1) φ c) ∈
        integralSingularChainsIn m (U ∩ V) := by
  rw [integralSingularChainsIn_inter]
  refine ⟨integralSingularChainsIn_boundary m U
    (integralSingularCapProduct_mem_carrier_of_small k (m + 1) φ U A hφ hcU), ?_⟩
  have hV := integralSingularChainsIn_boundary m V
    (integralSingularCapProduct_mem_carrier_of_small k (m + 1) ψ V B hψ hcV)
  rw [eq_neg_of_add_eq_zero_left (cap_sum_boundary_eq_zero k m φ ψ A B hφ hψ hd c hc)]
  exact (integralSingularChainsIn m V).neg_mem hV

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

private theorem exists_carrier_boundary_cycle (m : ℕ) (W : Set X)
    (b : (integralSingularChains X).X (m + 1))
    (hb : (integralSingularChains X).d (m + 1) m b ∈ integralSingularChainsIn m W) :
    ∃ z : LinearMap.ker ((integralSingularChains W).sc m).g.hom,
      (integralSingularChainMap (singularSubspaceInclusion W)).f m z.val =
        (integralSingularChains X).d (m + 1) m b := by
  let z := integralSingularChainRestriction m W ⟨_, hb⟩
  have hz : (integralSingularChainMap (singularSubspaceInclusion W)).f m z =
      (integralSingularChains X).d (m + 1) m b :=
    integralSingularChainRestriction_inclusion m W ⟨_, hb⟩
  refine ⟨⟨z, ?_⟩, hz⟩
  change (integralSingularChains W).d m ((ComplexShape.down ℕ).next m) z = 0
  apply integralSingularChainInclusion_injective ((ComplexShape.down ℕ).next m) W
  have h := congrArg (fun f : (integralSingularChains W).X m ⟶
    (integralSingularChains X).X ((ComplexShape.down ℕ).next m) => f z)
    ((integralSingularChainMap (singularSubspaceInclusion W)).comm m ((ComplexShape.down ℕ).next m))
  simp only [ModuleCat.comp_apply] at h
  rw [map_zero, ← h, hz]
  change (((integralSingularChains X).d (m + 1) m ≫
    (integralSingularChains X).d m ((ComplexShape.down ℕ).next m)) b) = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

private theorem inclusion_comp_apply (n : ℕ) (A B : Set X) (h : A ⊆ B)
    (z : (integralSingularChains A).X n) :
    (integralSingularChainMap (singularSubspaceInclusion B)).f n
      ((integralSingularChainMap (ContinuousMap.inclusion h)).f n z) =
        (integralSingularChainMap (singularSubspaceInclusion A)).f n z := by
  have he : (singularSubspaceInclusion B).comp (ContinuousMap.inclusion h) =
      singularSubspaceInclusion A := rfl
  rw [← he, integralSingularChainMap_comp]
  rfl

theorem exists_integralSingularCapProduct_inter_boundary_cycle
    (k m : ℕ) (φ ψ : integralSingularCochain k X) (U V A B : Set X)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    (hψ : integralSingularCochainPullback k (singularSubspaceInclusion B) ψ = 0)
    (hd : integralSingularCoboundary X k (k + 1) (φ + ψ) = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hcU : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A))
    (hcV : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B)) :
    ∃ a : (integralSingularChains U).X (m + 1),
      ∃ b : (integralSingularChains V).X (m + 1),
      ∃ z : LinearMap.ker ((integralSingularChains ↥(U ∩ V)).sc m).g.hom,
        (integralSingularChainMap (singularSubspaceInclusion U)).f (m + 1) a =
          integralSingularCapProduct k (m + 1) φ c ∧
        (integralSingularChainMap (singularSubspaceInclusion V)).f (m + 1) b =
          integralSingularCapProduct k (m + 1) ψ c ∧
        (integralSingularChains U).d (m + 1) m a =
          (integralSingularChainMap (ContinuousMap.inclusion
            (show U ∩ V ⊆ U from inter_subset_left))).f m z.val ∧
        (integralSingularChains V).d (m + 1) m b =
          -(integralSingularChainMap (ContinuousMap.inclusion
            (show U ∩ V ⊆ V from inter_subset_right))).f m z.val ∧
        integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
            (((integralSingularChains X).XIsoOfEq
              (show k + m + 1 = (k + 1) + m by omega)).hom c) =
          (-1 : ℤ) ^ (k + 1) •
            (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f m z.val := by
  let a := integralSingularChainRestriction (m + 1) U
    ⟨_, integralSingularCapProduct_mem_carrier_of_small k (m + 1) φ U A hφ hcU⟩
  let b := integralSingularChainRestriction (m + 1) V
    ⟨_, integralSingularCapProduct_mem_carrier_of_small k (m + 1) ψ V B hψ hcV⟩
  have ha := integralSingularChainRestriction_inclusion (m + 1) U
    ⟨_, integralSingularCapProduct_mem_carrier_of_small k (m + 1) φ U A hφ hcU⟩
  have hb := integralSingularChainRestriction_inclusion (m + 1) V
    ⟨_, integralSingularCapProduct_mem_carrier_of_small k (m + 1) ψ V B hψ hcV⟩
  obtain ⟨z, hz⟩ := exists_carrier_boundary_cycle m (U ∩ V)
    (integralSingularCapProduct k (m + 1) φ c)
    (integralSingularCapProduct_boundary_mem_inter_of_small k m φ ψ U V A B
      hφ hψ hd c hcU hcV hc)
  refine ⟨a, b, z, ha, hb, ?_, ?_, ?_⟩
  · apply integralSingularChainInclusion_injective m U
    rw [integralSingularChainMap_boundary, ha]
    exact hz.symm.trans (inclusion_comp_apply m (U ∩ V) U inter_subset_left z.val).symm
  · apply integralSingularChainInclusion_injective m V
    rw [integralSingularChainMap_boundary, hb, map_neg]
    have hinc := inclusion_comp_apply m (U ∩ V) V inter_subset_right z.val
    have he := hinc.trans hz
    rw [he]
    have hφc := integralSingularCapProduct_coboundary_of_boundary_carrier k m φ A hφ c
      (integralSingularChainsIn_mono (k + m) inter_subset_left hc)
    have hψc := integralSingularCapProduct_coboundary_of_boundary_carrier k m ψ B hψ c
      (integralSingularChainsIn_mono (k + m) inter_subset_right hc)
    have hsum := congrArg (fun L : integralSingularCochain (k + 1) X =>
      integralSingularCapProduct (k + 1) m L
        (((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c)) hd
    rw [map_add, map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply,
      hφc, hψc] at hsum
    rcases Nat.even_or_odd (k + 1) with hk | hk
    · simp only [hk.neg_one_pow, one_zsmul] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    · simp only [hk.neg_one_pow, neg_one_zsmul] at hsum
      exact eq_neg_of_add_eq_zero_right (by
        simpa only [neg_add, neg_neg, neg_zero] using congrArg Neg.neg hsum)
  · rw [integralSingularCapProduct_coboundary_of_boundary_carrier k m φ A hφ c
      (integralSingularChainsIn_mono (k + m) inter_subset_left hc), hz]

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/CapSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/MayerVietorisCap.lean ======
section


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X]

private theorem first_subspace_inclusion (U V : Set X) :
    SSet.chainComplexMap (Homology.firstSubspaceToSmall (TopCat.of X) U V)
        integralSingularCoefficients ≫
      Homology.smallChainMap (TopCat.of X) (Homology.twoSetFamily (TopCat.of X) U V)
        integralSingularCoefficients =
      integralSingularChainMap (singularSubspaceInclusion U) := by
  exact (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj integralSingularCoefficients).map_comp
    (Homology.firstSubspaceToSmall (TopCat.of X) U V)
    (Homology.smallSingularSimplices (TopCat.of X)
      (Homology.twoSetFamily (TopCat.of X) U V)).ι).symm

private theorem second_subspace_inclusion (U V : Set X) :
    SSet.chainComplexMap (Homology.secondSubspaceToSmall (TopCat.of X) U V)
        integralSingularCoefficients ≫
      Homology.smallChainMap (TopCat.of X) (Homology.twoSetFamily (TopCat.of X) U V)
        integralSingularCoefficients =
      integralSingularChainMap (singularSubspaceInclusion V) := by
  exact (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj integralSingularCoefficients).map_comp
    (Homology.secondSubspaceToSmall (TopCat.of X) U V)
    (Homology.smallSingularSimplices (TopCat.of X)
      (Homology.twoSetFamily (TopCat.of X) U V)).ι).symm

theorem integralSingularMayerVietorisConnectingMap_ambient_representative
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V) (m : ℕ)
    (a : (integralSingularChains U).X (m + 1))
    (b : (integralSingularChains V).X (m + 1))
    (z : LinearMap.ker ((integralSingularChains ↥(U ∩ V)).sc m).g.hom)
    (ha : (integralSingularChains U).d (m + 1) m a =
      (integralSingularChainMap (ContinuousMap.inclusion
        (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val)
    (hb : (integralSingularChains V).d (m + 1) m b =
      -(integralSingularChainMap (ContinuousMap.inclusion
        (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val) :
    ∃ c : LinearMap.ker ((integralSingularChains X).sc (m + 1)).g.hom,
      c.val = (integralSingularChainMap (singularSubspaceInclusion U)).f (m + 1) a +
        (integralSingularChainMap (singularSubspaceInclusion V)).f (m + 1) b ∧
      Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
        (TopCat.of X) U V hU hV hUV m
          (moduleHomologyClass ((integralSingularChains X).sc (m + 1)) c) =
        moduleHomologyClass ((integralSingularChains ↥(U ∩ V)).sc m) z := by
  let P := SSet.chainComplexMap (Homology.firstSubspaceToSmall (TopCat.of X) U V)
    integralSingularCoefficients
  let Q := SSet.chainComplexMap (Homology.secondSubspaceToSmall (TopCat.of X) U V)
    integralSingularCoefficients
  let J := Homology.smallChainMap (TopCat.of X) (Homology.twoSetFamily (TopCat.of X) U V)
    integralSingularCoefficients
  let S := Homology.subspaceSmallShortComplex (TopCat.of X) U V integralSingularCoefficients
  let w := P.f (m + 1) a + Q.f (m + 1) b
  have hw : S.X₃.d (m + 1) m w = 0 := by
    have hP := congrArg (fun f => f a) (P.comm (m + 1) m)
    have hQ := congrArg (fun f => f b) (Q.comm (m + 1) m)
    change S.X₃.d (m + 1) m (P.f (m + 1) a) =
      P.f m ((integralSingularChains U).d (m + 1) m a) at hP
    change S.X₃.d (m + 1) m (Q.f (m + 1) b) =
      Q.f m ((integralSingularChains V).d (m + 1) m b) at hQ
    change S.X₃.d (m + 1) m (P.f (m + 1) a + Q.f (m + 1) b) = 0
    rw [map_add, hP, hQ, ha, hb]
    have hneg := map_neg (Q.f m).hom
      ((integralSingularChainMap (ContinuousMap.inclusion
        (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val)
    have hsq := (Homology.subspaceSmallChainSquare (TopCat.of X) U V
      integralSingularCoefficients).w
    have h := congrArg (fun f => f.f m z.val) hsq
    change P.f m ((integralSingularChainMap (ContinuousMap.inclusion
      (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val) =
      Q.f m ((integralSingularChainMap (ContinuousMap.inclusion
        (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val) at h
    exact (congrArg (fun y => P.f m ((integralSingularChainMap (ContinuousMap.inclusion
      (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val) + y) hneg).trans
      (by
        change P.f m ((integralSingularChainMap (ContinuousMap.inclusion
          (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val) +
          -(Q.f m ((integralSingularChainMap (ContinuousMap.inclusion
            (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val)) = 0
        exact (congrArg (fun x => x + -(Q.f m ((integralSingularChainMap (ContinuousMap.inclusion
          (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val))) h).trans
            (add_neg_cancel _))
  let wc : LinearMap.ker (S.X₃.sc (m + 1)).g.hom := ⟨w, by
    change S.X₃.d (m + 1) ((ComplexShape.down ℕ).next (m + 1)) w = 0
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)]
    exact hw⟩
  let f := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) (m + 1)).map J
  let c := moduleCycleMap f wc
  have hc : c.val = (integralSingularChainMap (singularSubspaceInclusion U)).f (m + 1) a +
      (integralSingularChainMap (singularSubspaceInclusion V)).f (m + 1) b := by
    change J.f (m + 1) (P.f (m + 1) a + Q.f (m + 1) b) = _
    rw [map_add]
    have hp := congrArg (fun g => g.f (m + 1) a) (first_subspace_inclusion U V)
    have hq := congrArg (fun g => g.f (m + 1) b) (second_subspace_inclusion U V)
    exact congrArg₂ (· + ·) hp hq
  refine ⟨c, hc, ?_⟩
  have hclass := moduleHomologyClass_map f wc
  have h := Homology.singularMayerVietorisConnectingMap_representative
    integralSingularCoefficients (TopCat.of X) U V hU hV hUV m wc a b rfl z ha.symm hb.symm
  have he : HomologicalComplex.homologyMap J (m + 1)
      (moduleHomologyClass (S.X₃.sc (m + 1)) wc) =
      moduleHomologyClass ((integralSingularChains X).sc (m + 1)) c := hclass
  exact (congrArg (Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hUV m) he).symm.trans h

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set

namespace DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X]

theorem exists_integralSingularCapProduct_mayerVietoris_cycles
    (k m : ℕ) (φ ψ : integralSingularCochain k X) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hφ : integralSingularCochainPullback k (singularSubspaceInclusion A) φ = 0)
    (hψ : integralSingularCochainPullback k (singularSubspaceInclusion B) ψ = 0)
    (hd : integralSingularCoboundary X k (k + 1) (φ + ψ) = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hcU : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A))
    (hcV : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B)) :
    ∃ r : LinearMap.ker ((integralSingularChains X).sc (m + 1)).g.hom,
      ∃ z : LinearMap.ker ((integralSingularChains ↥(U ∩ V)).sc m).g.hom,
        r.val = integralSingularCapProduct k (m + 1) (φ + ψ) c ∧
        Homology.singularMayerVietorisConnectingMap integralSingularCoefficients
          (TopCat.of X) U V hU hV hUV m
            (moduleHomologyClass ((integralSingularChains X).sc (m + 1)) r) =
          moduleHomologyClass ((integralSingularChains ↥(U ∩ V)).sc m) z ∧
        integralSingularCapProduct (k + 1) m (integralSingularCoboundary X k (k + 1) φ)
            (((integralSingularChains X).XIsoOfEq
              (show k + m + 1 = (k + 1) + m by omega)).hom c) =
          (-1 : ℤ) ^ (k + 1) •
            (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f m z.val := by
  obtain ⟨a, b, z, ha, hb, hda, hdb, hsign⟩ :=
    exists_integralSingularCapProduct_inter_boundary_cycle k m φ ψ U V A B
      hφ hψ hd c hcU hcV hc
  obtain ⟨r, hr, hδ⟩ := integralSingularMayerVietorisConnectingMap_ambient_representative
    U V hU hV hUV m a b z hda hdb
  refine ⟨r, z, ?_, hδ, hsign⟩
  rw [hr, ha, hb, map_add, LinearMap.add_apply]

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Homology/MayerVietorisCap.lean ======
