-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualModels/CompactExtension.lean.
-- Inlined from this LOT tree, o164, session x0609, commit 2692212b37a38a5c41f13602de59b5ab5d4a3fd7;
-- Submission/Lib/HS304CompactSections/CompactSections/Extension.lean.
-- Reuse of the shared candidate definitions pending its acceptance.
-- Adapted from: here:o164
import Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}}

theorem sectionRestriction_comp (F : X.Sheaf (ModuleCat.{0} R))
    {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : F.obj.obj (op U)) :
    F.obj.map (homOfLE hWV).op (F.obj.map (homOfLE hVU).op s) =
      F.obj.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← Functor.map_comp_apply]
  rfl

theorem sectionsSupportedIn_restrict (F : X.Sheaf (ModuleCat.{0} R))
    {U V : Opens X} (hVU : V ≤ U) (K : Set X) {s : F.obj.obj (op U)}
    (hs : s ∈ sectionsSupportedIn F U K) :
    (F.obj.map (homOfLE hVU).op).hom s ∈ sectionsSupportedIn F V K := by
  intro W hWV hWK
  change F.obj.map (homOfLE hWV).op (F.obj.map (homOfLE hVU).op s) = 0
  rw [sectionRestriction_comp]
  exact hs W (hWV.trans hVU) hWK

/-- A section with closed support inside an open subset extends uniquely by zero. -/
theorem existsUnique_extension_of_closed_support (F : X.Sheaf (ModuleCat.{0} R))
    {U V : Opens X} (hUV : U ≤ V) (K : Set X) (hK : IsClosed K) (hKU : K ⊆ U)
    (s : F.obj.obj (op U)) (hs : s ∈ sectionsSupportedIn F U K) :
    ∃! t : F.obj.obj (op V),
      (F.obj.map (homOfLE hUV).op).hom t = s ∧ t ∈ sectionsSupportedIn F V K := by
  let W : Opens X := V ⊓ ⟨Kᶜ, hK.isOpen_compl⟩
  have hWV : W ≤ V := inf_le_left
  have hWK : Disjoint (W : Set X) K := Set.disjoint_left.mpr (by
    intro x hx hxK
    exact hx.2 hxK)
  let A : Bool → Opens X
    | false => U
    | true => W
  let sa : ∀ b : Bool, F.obj.obj (op (A b))
    | false => s
    | true => 0
  have hAV : ∀ b : Bool, A b ≤ V := by
    intro b
    cases b
    · exact hUV
    · exact hWV
  have hcover : V ≤ iSup A := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Opens.mem_iSup.mpr ⟨false, hKU hxK⟩
    · exact Opens.mem_iSup.mpr ⟨true, hx, hxK⟩
  have hcomp : TopCat.Presheaf.IsCompatible F.obj A sa := by
    intro a b
    cases a <;> cases b
    · rfl
    · change F.obj.map (Opens.infLELeft U W).op s =
        F.obj.map (Opens.infLERight U W).op 0
      rw [map_zero]
      exact hs (U ⊓ W) inf_le_left (hWK.mono_left inf_le_right)
    · change F.obj.map (Opens.infLELeft W U).op 0 =
        F.obj.map (Opens.infLERight W U).op s
      rw [map_zero]
      exact (hs (W ⊓ U) inf_le_right (hWK.mono_left inf_le_left)).symm
    · rfl
  obtain ⟨t, ht, huniq⟩ := F.existsUnique_gluing' A V
    (fun b => homOfLE (hAV b)) hcover sa hcomp
  have htK : t ∈ sectionsSupportedIn F V K := by
    intro O hOV hOK
    have hOW : O ≤ W := by
      intro x hx
      exact ⟨hOV hx, fun hxK => Set.disjoint_left.mp hOK hx hxK⟩
    change F.obj.map (homOfLE hOV).op t = 0
    rw [← sectionRestriction_comp F hOW hWV t]
    have htW : F.obj.map (homOfLE hWV).op t = 0 := ht true
    rw [htW, map_zero]
  refine ⟨t, ⟨ht false, htK⟩, ?_⟩
  intro t' ht'
  apply huniq t'
  intro b
  cases b
  · exact ht'.1
  · exact ht'.2 W hWV hWK

theorem extension_unique_of_closed_support (F : X.Sheaf (ModuleCat.{0} R))
    {U V : Opens X} (hUV : U ≤ V) (K : Set X) (hK : IsClosed K) (hKU : K ⊆ U)
    (s t : F.obj.obj (op V)) (hs : s ∈ sectionsSupportedIn F V K)
    (ht : t ∈ sectionsSupportedIn F V K)
    (hst : (F.obj.map (homOfLE hUV).op).hom s = (F.obj.map (homOfLE hUV).op).hom t) :
    s = t := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_extension_of_closed_support F hUV K hK hKU
    ((F.obj.map (homOfLE hUV).op).hom s) (sectionsSupportedIn_restrict F hUV K hs)
  exact (huniq s ⟨rfl, hs⟩).trans (huniq t ⟨hst.symm, ht⟩).symm

/-- The source-open support condition makes compact extension independent of a witness. -/
def IsCompactExtension (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X} (hUV : U ≤ V)
    (s : F.obj.obj (op U)) (t : F.obj.obj (op V)) : Prop :=
  (F.obj.map (homOfLE hUV).op).hom t = s ∧
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ t ∈ sectionsSupportedIn F V K

theorem compactExtension_unique [T2Space X] (F : X.Sheaf (ModuleCat.{0} R))
    {U V : Opens X} (hUV : U ≤ V) (s : F.obj.obj (op U)) (t t' : F.obj.obj (op V))
    (ht : IsCompactExtension F hUV s t) (ht' : IsCompactExtension F hUV s t') : t = t' := by
  obtain ⟨K, hK, hKU, htK⟩ := ht.2
  obtain ⟨L, hL, hLU, htL⟩ := ht'.2
  exact extension_unique_of_closed_support F hUV (K ∪ L) (hK.union hL).isClosed
    (Set.union_subset hKU hLU) t t'
    (sectionsSupportedIn_mono F V Set.subset_union_left htK)
    (sectionsSupportedIn_mono F V Set.subset_union_right htL)
    (ht.1.trans ht'.1.symm)

theorem existsUnique_compactExtension [T2Space X] (F : X.Sheaf (ModuleCat.{0} R))
    {U V : Opens X} (hUV : U ≤ V) (s : compactSections F U) :
    ∃! t : F.obj.obj (op V), IsCompactExtension F hUV s.val t := by
  obtain ⟨K, hK, hKU, hs⟩ := s.property
  obtain ⟨t, ht, huniq⟩ := existsUnique_extension_of_closed_support F hUV K hK.isClosed hKU s.val hs
  refine ⟨t, ⟨ht.1, K, hK, hKU, ht.2⟩, ?_⟩
  intro t' ht'
  exact compactExtension_unique F hUV s.val t' t ht' ⟨ht.1, K, hK, hKU, ht.2⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
