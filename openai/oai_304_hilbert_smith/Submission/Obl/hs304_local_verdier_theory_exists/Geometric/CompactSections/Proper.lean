-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Proper.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Corestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X Y : TopCat.{0}}

theorem sectionsSupportedIn_push (F : X.Sheaf (ModuleCat.{0} R)) (q : X ⟶ Y)
    (V : Opens Y) (L : Set X) {s : F.obj.obj (op ((Opens.map q).obj V))}
    (hs : s ∈ sectionsSupportedIn F ((Opens.map q).obj V) L) :
    s ∈ sectionsSupportedIn ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) V
      (q '' L) := by
  intro W hWV hWL
  change (F.obj.map (homOfLE
    (show (Opens.map q).obj W ≤ (Opens.map q).obj V from fun x hx => hWV hx)).op).hom s = 0
  apply hs
  apply Set.disjoint_left.mpr
  intro x hx hxL
  exact Set.disjoint_left.mp hWL hx ⟨x, hxL, rfl⟩

theorem sectionsSupportedIn_of_push (F : X.Sheaf (ModuleCat.{0} R)) (q : X ⟶ Y)
    (V : Opens Y) (K : Set Y) (hK : IsClosed K)
    {s : F.obj.obj (op ((Opens.map q).obj V))}
    (hs : s ∈ sectionsSupportedIn ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) V K) :
    s ∈ sectionsSupportedIn F ((Opens.map q).obj V) (q ⁻¹' K) := by
  let W : Opens Y := V ⊓ ⟨Kᶜ, hK.isOpen_compl⟩
  have hWV : W ≤ V := inf_le_left
  have hWK : Disjoint (W : Set Y) K := Set.disjoint_left.mpr (by
    intro y hy hyK
    exact hy.2 hyK)
  have hpWV : (Opens.map q).obj W ≤ (Opens.map q).obj V := fun x hx => hWV hx
  have hsW : (F.obj.map (homOfLE hpWV).op).hom s = 0 := hs W hWV hWK
  intro O hOV hOK
  have hOW : O ≤ (Opens.map q).obj W := by
    intro x hx
    exact ⟨hOV hx, fun hxK => Set.disjoint_left.mp hOK hx hxK⟩
  change (F.obj.map (homOfLE hOV).op).hom s = 0
  calc
    _ = (F.obj.map (homOfLE hOW).op).hom ((F.obj.map (homOfLE hpWV).op).hom s) :=
      (sectionRestriction_comp F hOW hpWV s).symm
    _ = 0 := by rw [hsW, map_zero]

variable [T2Space X] [T2Space Y]

/-- For a proper map, compact sections of the direct image are exactly compact
sections on the inverse-image open, with the same underlying sections. -/
def properCompactSectionsEquiv (F : X.Sheaf (ModuleCat.{0} R)) (q : X ⟶ Y)
    (hq : IsProperMap q) (V : Opens Y) :
    compactSections ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) V ≃ₗ[R]
      compactSections F ((Opens.map q).obj V) where
  toFun s := ⟨s.val, by
    obtain ⟨K, hK, hKV, hs⟩ := s.property
    exact ⟨q ⁻¹' K, hq.isCompact_preimage hK, fun x hx => hKV hx,
      sectionsSupportedIn_of_push F q V K hK.isClosed hs⟩⟩
  invFun s := ⟨s.val, by
    obtain ⟨L, hL, hLV, hs⟩ := s.property
    refine ⟨q '' L, hL.image q.hom.continuous, ?_, sectionsSupportedIn_push F q V L hs⟩
    rintro y ⟨x, hx, rfl⟩
    exact hLV hx⟩
  left_inv s := by apply Subtype.ext; rfl
  right_inv s := by apply Subtype.ext; rfl
  map_add' s t := by apply Subtype.ext; rfl
  map_smul' r s := by apply Subtype.ext; rfl

def properCompactSectionsNatIso (q : X ⟶ Y) (hq : IsProperMap q) (V : Opens Y) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) q ⋙ compactSectionsFunctor V ≅
      compactSectionsFunctor ((Opens.map q).obj V) :=
  NatIso.ofComponents (fun F => (properCompactSectionsEquiv F q hq V).toModuleIso) (by
    intro F G a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    rfl)

theorem properCompactSections_corestrict (F : X.Sheaf (ModuleCat.{0} R)) (q : X ⟶ Y)
    (hq : IsProperMap q) {U V : Opens Y} (hUV : U ≤ V)
    (s : compactSections ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) U) :
    properCompactSectionsEquiv F q hq V
        (compactCorestrict ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) hUV s) =
      compactCorestrict F (show (Opens.map q).obj U ≤ (Opens.map q).obj V from fun x hx => hUV hx)
        (properCompactSectionsEquiv F q hq U s) := by
  apply Subtype.ext
  let hpre : (Opens.map q).obj U ≤ (Opens.map q).obj V := fun x hx => hUV hx
  apply compactExtension_unique F hpre (properCompactSectionsEquiv F q hq U s).val
    _ _ ?_ (extendCompactSection_spec F hpre (properCompactSectionsEquiv F q hq U s))
  constructor
  · exact compactCorestrict_restrict
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) hUV s
  · obtain ⟨K, hK, hKU, htK⟩ :=
      (extendCompactSection_spec ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) hUV s).2
    exact ⟨q ⁻¹' K, hq.isCompact_preimage hK, fun x hx => hKU hx,
      sectionsSupportedIn_of_push F q V K hK.isClosed htK⟩

/-- The proper comparison is natural also in the open, using the actual extension maps. -/
def properCompactSectionDiagramIso (F : X.Sheaf (ModuleCat.{0} R)) (q : X ⟶ Y)
    (hq : IsProperMap q) :
    compactSectionDiagram ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj F) ≅
      Opens.map q ⋙ compactSectionDiagram F :=
  NatIso.ofComponents (fun U => (properCompactSectionsEquiv F q hq U).toModuleIso) (by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact properCompactSections_corestrict F q hq i.le s)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
