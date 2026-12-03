-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/CompactSectionModels.lean.
-- Adapted from same LOT tree, obligation o164, session x0609, commit 790113343c7d885c19d64e8366477aa4966fa989;
-- Submission/Lib/HS304CompactSections/CompactSections/Basic.lean.
-- This compact-section model is inlined pending acceptance of that library candidate.
import Mathlib
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}}

/-- A section is supported in K when every restriction disjoint from K vanishes. -/
def sectionsSupportedIn (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X) (K : Set X) :
    Submodule R (F.obj.obj (op U)) where
  carrier s := ∀ (V : Opens X) (hVU : V ≤ U), Disjoint (V : Set X) K →
    (F.obj.map (homOfLE hVU).op).hom s = 0
  zero_mem' := by
    intro V hVU hVK
    exact map_zero (F.obj.map (homOfLE hVU).op).hom
  add_mem' := by
    intro s t hs ht V hVU hVK
    rw [map_add, hs V hVU hVK, ht V hVU hVK, add_zero]
  smul_mem' := by
    intro r s hs V hVU hVK
    rw [map_smul, hs V hVU hVK, smul_zero]

theorem sectionsSupportedIn_mono (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X)
    {K L : Set X} (hKL : K ⊆ L) : sectionsSupportedIn F U K ≤ sectionsSupportedIn F U L := by
  intro s hs V hVU hVL
  exact hs V hVU (hVL.mono_right hKL)

/-- Actual compactly supported sections on U; the compact support lies inside U. -/
def compactSections (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X) :
    Submodule R (F.obj.obj (op U)) where
  carrier s := ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ s ∈ sectionsSupportedIn F U K
  zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, (sectionsSupportedIn F U ∅).zero_mem⟩
  add_mem' := by
    rintro s t ⟨K, hK, hKU, hs⟩ ⟨L, hL, hLU, ht⟩
    refine ⟨K ∪ L, hK.union hL, Set.union_subset hKU hLU, ?_⟩
    exact (sectionsSupportedIn F U (K ∪ L)).add_mem
      (sectionsSupportedIn_mono F U Set.subset_union_left hs)
      (sectionsSupportedIn_mono F U Set.subset_union_right ht)
  smul_mem' := by
    rintro r s ⟨K, hK, hKU, hs⟩
    exact ⟨K, hK, hKU, (sectionsSupportedIn F U K).smul_mem r hs⟩

theorem sectionsSupportedIn_map {F G : X.Sheaf (ModuleCat.{0} R)} (a : F ⟶ G)
    (U : Opens X) (K : Set X) {s : F.obj.obj (op U)} (hs : s ∈ sectionsSupportedIn F U K) :
    (a.hom.app (op U)).hom s ∈ sectionsSupportedIn G U K := by
  intro V hVU hVK
  have hn := ConcreteCategory.congr_hom (a.hom.naturality (homOfLE hVU).op) s
  calc
    (G.obj.map (homOfLE hVU).op).hom ((a.hom.app (op U)).hom s) =
        (a.hom.app (op V)).hom ((F.obj.map (homOfLE hVU).op).hom s) := hn.symm
    _ = 0 := by rw [hs V hVU hVK, map_zero]

/-- A sheaf morphism acts on the same actual compactly supported sections. -/
def compactSectionsMap {F G : X.Sheaf (ModuleCat.{0} R)} (a : F ⟶ G) (U : Opens X) :
    compactSections F U →ₗ[R] compactSections G U where
  toFun s := ⟨(a.hom.app (op U)).hom s.val, by
    obtain ⟨K, hK, hKU, hs⟩ := s.property
    exact ⟨K, hK, hKU, sectionsSupportedIn_map a U K hs⟩⟩
  map_add' s t := by apply Subtype.ext; exact map_add _ _ _
  map_smul' r s := by apply Subtype.ext; exact map_smul _ _ _

/-- The compact-support section functor uses the actual module of sections. -/
def compactSectionsFunctor (U : Opens X) : X.Sheaf (ModuleCat.{0} R) ⥤ ModuleCat.{0} R where
  obj F := ModuleCat.of R (compactSections F U)
  map a := ModuleCat.ofHom (compactSectionsMap a U)
  map_id F := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    rfl
  map_comp a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    rfl

theorem compactSectionsFunctor_additive (U : Opens X) :
    (compactSectionsFunctor (R := R) U).Additive where
  map_add := by
    intro F G a b
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    rfl

end

end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
