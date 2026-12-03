-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualModels/CompactCorestriction.lean.
-- Inlined from this LOT tree, o164, session x0609, commit 2692212b37a38a5c41f13602de59b5ab5d4a3fd7;
-- Submission/Lib/HS304CompactSections/CompactSections/Corestriction.lean.
-- Reuse of the shared candidate definitions pending its acceptance.
-- Adapted from: here:o164
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.CompactExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}} [T2Space X]

def extendCompactSection (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) (s : compactSections F U) : F.obj.obj (op V) :=
  (existsUnique_compactExtension F hUV s).exists.choose

theorem extendCompactSection_spec (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) (s : compactSections F U) :
    IsCompactExtension F hUV s.val (extendCompactSection F hUV s) :=
  (existsUnique_compactExtension F hUV s).exists.choose_spec

theorem compactExtension_add (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) {s s' : F.obj.obj (op U)} {t t' : F.obj.obj (op V)}
    (ht : IsCompactExtension F hUV s t) (ht' : IsCompactExtension F hUV s' t') :
    IsCompactExtension F hUV (s + s') (t + t') := by
  refine ⟨by rw [map_add, ht.1, ht'.1], ?_⟩
  obtain ⟨K, hK, hKU, htK⟩ := ht.2
  obtain ⟨L, hL, hLU, htL⟩ := ht'.2
  exact ⟨K ∪ L, hK.union hL, Set.union_subset hKU hLU,
    (sectionsSupportedIn F V (K ∪ L)).add_mem
      (sectionsSupportedIn_mono F V Set.subset_union_left htK)
      (sectionsSupportedIn_mono F V Set.subset_union_right htL)⟩

theorem compactExtension_smul (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) (r : R) {s : F.obj.obj (op U)} {t : F.obj.obj (op V)}
    (ht : IsCompactExtension F hUV s t) : IsCompactExtension F hUV (r • s) (r • t) := by
  refine ⟨by rw [map_smul, ht.1], ?_⟩
  obtain ⟨K, hK, hKU, htK⟩ := ht.2
  exact ⟨K, hK, hKU, (sectionsSupportedIn F V K).smul_mem r htK⟩

def compactExtensionLinear (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X} (hUV : U ≤ V) :
    compactSections F U →ₗ[R] F.obj.obj (op V) where
  toFun := extendCompactSection F hUV
  map_add' s t := compactExtension_unique F hUV (s + t).val _ _
    (extendCompactSection_spec F hUV (s + t))
    (compactExtension_add F hUV (extendCompactSection_spec F hUV s)
      (extendCompactSection_spec F hUV t))
  map_smul' r s := compactExtension_unique F hUV (r • s).val _ _
    (extendCompactSection_spec F hUV (r • s))
    (compactExtension_smul F hUV r (extendCompactSection_spec F hUV s))

/-- Extension by zero is the actual covariant map on compact sections. -/
def compactCorestrict (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X} (hUV : U ≤ V) :
    compactSections F U →ₗ[R] compactSections F V :=
  (compactExtensionLinear F hUV).codRestrict (compactSections F V) (by
    intro s
    obtain ⟨K, hK, hKU, htK⟩ := (extendCompactSection_spec F hUV s).2
    exact ⟨K, hK, hKU.trans hUV, htK⟩)

theorem compactCorestrict_restrict (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) (s : compactSections F U) :
    (F.obj.map (homOfLE hUV).op).hom (compactCorestrict F hUV s).val = s.val :=
  (extendCompactSection_spec F hUV s).1

theorem compactCorestrict_injective (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) : Function.Injective (compactCorestrict F hUV) := by
  intro s t h
  apply Subtype.ext
  have he := congrArg (fun z : compactSections F V =>
    (F.obj.map (homOfLE hUV).op).hom z.val) h
  simpa only [compactCorestrict_restrict] using he

/-- Extension retains every specified compact support witness. -/
theorem compactCorestrict_support (F : X.Sheaf (ModuleCat.{0} R)) {U V : Opens X}
    (hUV : U ≤ V) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U)
    (s : compactSections F U) (hs : s.val ∈ sectionsSupportedIn F U K) :
    (compactCorestrict F hUV s).val ∈ sectionsSupportedIn F V K := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_extension_of_closed_support F hUV K hK.isClosed hKU s.val hs
  have he : extendCompactSection F hUV s = t :=
    compactExtension_unique F hUV s.val _ _ (extendCompactSection_spec F hUV s)
      ⟨ht.1, K, hK, hKU, ht.2⟩
  change extendCompactSection F hUV s ∈ sectionsSupportedIn F V K
  rw [he]
  exact ht.2

theorem compactCorestrict_id (F : X.Sheaf (ModuleCat.{0} R)) (U : Opens X) :
    compactCorestrict F (le_refl U) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  simpa using compactCorestrict_restrict F (le_refl U) s

theorem compactCorestrict_comp (F : X.Sheaf (ModuleCat.{0} R)) {U V W : Opens X}
    (hUV : U ≤ V) (hVW : V ≤ W) :
    (compactCorestrict F hVW).comp (compactCorestrict F hUV) =
      compactCorestrict F (hUV.trans hVW) := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  obtain ⟨K, hK, hKU, hs⟩ := s.property
  apply compactExtension_unique F (hUV.trans hVW) s.val
    _ _ ?_ (extendCompactSection_spec F (hUV.trans hVW) s)
  constructor
  · change (F.obj.map (homOfLE (hUV.trans hVW)).op).hom
      (compactCorestrict F hVW (compactCorestrict F hUV s)).val = s.val
    calc
      _ = (F.obj.map (homOfLE hUV).op).hom
          ((F.obj.map (homOfLE hVW).op).hom
            (compactCorestrict F hVW (compactCorestrict F hUV s)).val) :=
        (sectionRestriction_comp F hUV hVW _).symm
      _ = (F.obj.map (homOfLE hUV).op).hom (compactCorestrict F hUV s).val :=
        congrArg (F.obj.map (homOfLE hUV).op).hom
          (compactCorestrict_restrict F hVW (compactCorestrict F hUV s))
      _ = s.val := compactCorestrict_restrict F hUV s
  · exact ⟨K, hK, hKU, compactCorestrict_support F hVW K hK (hKU.trans hUV) _
      (compactCorestrict_support F hUV K hK hKU s hs)⟩

theorem compactCorestrict_naturality {F G : X.Sheaf (ModuleCat.{0} R)} (a : F ⟶ G)
    {U V : Opens X} (hUV : U ≤ V) :
    (compactSectionsMap a V).comp (compactCorestrict F hUV) =
      (compactCorestrict G hUV).comp (compactSectionsMap a U) := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  apply compactExtension_unique G hUV ((compactSectionsMap a U) s).val
    _ _ ?_ (extendCompactSection_spec G hUV ((compactSectionsMap a U) s))
  constructor
  · have hn := ConcreteCategory.congr_hom (a.hom.naturality (homOfLE hUV).op)
      (compactCorestrict F hUV s).val
    change (a.hom.app (op U)).hom
      ((F.obj.map (homOfLE hUV).op).hom (compactCorestrict F hUV s).val) =
      (G.obj.map (homOfLE hUV).op).hom
        ((a.hom.app (op V)).hom (compactCorestrict F hUV s).val) at hn
    change (G.obj.map (homOfLE hUV).op).hom
      ((a.hom.app (op V)).hom (compactCorestrict F hUV s).val) =
        (a.hom.app (op U)).hom s.val
    rw [← hn, compactCorestrict_restrict]
  · obtain ⟨K, hK, hKU, htK⟩ := (extendCompactSection_spec F hUV s).2
    exact ⟨K, hK, hKU, sectionsSupportedIn_map a V K htK⟩

/-- A covariant diagram on opens; its cosheaf condition is a separate assertion. -/
def compactSectionDiagram (F : X.Sheaf (ModuleCat.{0} R)) : Opens X ⥤ ModuleCat.{0} R where
  obj U := ModuleCat.of R (compactSections F U)
  map i := ModuleCat.ofHom (compactCorestrict F i.le)
  map_id U := by
    apply ModuleCat.hom_ext
    exact compactCorestrict_id F U
  map_comp i j := by
    apply ModuleCat.hom_ext
    exact (compactCorestrict_comp F i.le j.le).symm

def compactSectionDiagramMap {F G : X.Sheaf (ModuleCat.{0} R)} (a : F ⟶ G) :
    compactSectionDiagram F ⟶ compactSectionDiagram G where
  app U := ModuleCat.ofHom (compactSectionsMap a U)
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    exact compactCorestrict_naturality a i.le

end

end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
