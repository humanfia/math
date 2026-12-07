-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenRestriction.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Support
import Mathlib.Topology.Sheaves.Functors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

variable {R : Type} [Ring R] {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i)

theorem sectionsSupportedIn_openRestriction_image
    (F : Y.Sheaf (ModuleCat.{0} R)) (U : Opens X) (C : Set X)
    (s : ((hi.sheafPullback (ModuleCat.{0} R)).obj F).obj.obj (op U))
    (hs : s ∈ sectionsSupportedIn ((hi.sheafPullback (ModuleCat.{0} R)).obj F) U C) :
    s ∈ sectionsSupportedIn F (hi.functor.obj U) (i '' C) := by
  intro W hWU hWC
  let V : Opens X := (Opens.map i).obj W
  have hVU : V ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hWU hx
    exact (hi.injective hyx) ▸ hy
  have hVC : Disjoint (V : Set X) C := Set.disjoint_left.mpr (by
    intro x hx hxC
    exact Set.disjoint_left.mp hWC hx ⟨x, hxC, rfl⟩)
  have hz : F.obj.map (hi.functor.map (homOfLE hVU)).op s = 0 := hs V hVU hVC
  have he : hi.functor.obj V = W := by
    apply Opens.ext
    apply Set.image_preimage_eq_of_subset
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hWU hy
    exact ⟨x, hxy⟩
  have hm : Mono (F.obj.map (eqToHom he).op) := inferInstance
  apply (ModuleCat.mono_iff_injective _).mp hm
  rw [map_zero, ← Functor.map_comp_apply]
  exact hz

theorem sectionsSupportedIn_openRestriction_preimage
    (F : Y.Sheaf (ModuleCat.{0} R)) (U : Opens X) (C : Set Y)
    (s : F.obj.obj (op (hi.functor.obj U)))
    (hs : s ∈ sectionsSupportedIn F (hi.functor.obj U) C) :
    s ∈ sectionsSupportedIn ((hi.sheafPullback (ModuleCat.{0} R)).obj F) U (i ⁻¹' C) := by
  intro V hVU hVC
  apply hs (hi.functor.obj V) (hi.functor.map (homOfLE hVU)).le
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hxC
  exact Set.disjoint_left.mp hVC hx hxC

/-- Open restriction identifies the actual compact sections with those on the
image open, without choosing an extension or a resolution. -/
def openRestrictionCompactSectionsEquiv (F : Y.Sheaf (ModuleCat.{0} R)) (U : Opens X) :
    compactSections ((hi.sheafPullback (ModuleCat.{0} R)).obj F) U ≃ₗ[R]
      compactSections F (hi.functor.obj U) where
  toFun s := ⟨s.val, by
    obtain ⟨C, hC, hCU, hsC⟩ := s.property
    exact ⟨i '' C, hC.image i.hom.continuous, Set.image_mono hCU,
      sectionsSupportedIn_openRestriction_image i hi F U C s.val hsC⟩⟩
  invFun s := ⟨s.val, by
    obtain ⟨C, hC, hCU, hsC⟩ := s.property
    have hCrange : C ⊆ Set.range i := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hCU hy
      exact ⟨x, hxy⟩
    refine ⟨i ⁻¹' C, hi.isInducing.isCompact_preimage' hC hCrange, ?_,
      sectionsSupportedIn_openRestriction_preimage i hi F U C s.val hsC⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hCU hx
    exact (hi.injective hyx) ▸ hy⟩
  left_inv s := Subtype.ext rfl
  right_inv s := Subtype.ext rfl
  map_add' s t := Subtype.ext rfl
  map_smul' r s := Subtype.ext rfl

def openRestrictionCompactSectionsNatIso (U : Opens X) :
    hi.sheafPullback (ModuleCat.{0} R) ⋙ compactSectionsFunctor U ≅
      compactSectionsFunctor (hi.functor.obj U) :=
  NatIso.ofComponents (fun F => (openRestrictionCompactSectionsEquiv i hi F U).toModuleIso) (by
    intro F G a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    rfl)

theorem openRestriction_isFlasque (F : Y.Sheaf (ModuleCat.{0} R))
    [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((hi.sheafPullback (ModuleCat.{0} R)).obj F) where
  epi e := TopCat.Presheaf.IsFlasque.epi (F := F.obj) (hi.functor.map e.unop).op

variable [T2Space X] [T2Space Y]

theorem openRestrictionCompactSections_corestrict (F : Y.Sheaf (ModuleCat.{0} R))
    {U V : Opens X} (hUV : U ≤ V)
    (s : compactSections ((hi.sheafPullback (ModuleCat.{0} R)).obj F) U) :
    openRestrictionCompactSectionsEquiv i hi F V
        (compactCorestrict ((hi.sheafPullback (ModuleCat.{0} R)).obj F) hUV s) =
      compactCorestrict F (hi.functor.map (homOfLE hUV)).le
        (openRestrictionCompactSectionsEquiv i hi F U s) := by
  apply Subtype.ext
  apply compactExtension_unique F (hi.functor.map (homOfLE hUV)).le
    (openRestrictionCompactSectionsEquiv i hi F U s).val _ _ ?_
    (extendCompactSection_spec F (hi.functor.map (homOfLE hUV)).le
      (openRestrictionCompactSectionsEquiv i hi F U s))
  constructor
  · exact compactCorestrict_restrict ((hi.sheafPullback (ModuleCat.{0} R)).obj F) hUV s
  · obtain ⟨C, hC, hCU, htC⟩ :=
      (extendCompactSection_spec ((hi.sheafPullback (ModuleCat.{0} R)).obj F) hUV s).2
    exact ⟨i '' C, hC.image i.hom.continuous, Set.image_mono hCU,
      sectionsSupportedIn_openRestriction_image i hi F V C _ htC⟩

def openRestrictionCompactSectionDiagramIso (F : Y.Sheaf (ModuleCat.{0} R)) :
    compactSectionDiagram ((hi.sheafPullback (ModuleCat.{0} R)).obj F) ≅
      hi.functor ⋙ compactSectionDiagram F :=
  NatIso.ofComponents (fun U => (openRestrictionCompactSectionsEquiv i hi F U).toModuleIso) (by
    intro U V e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact openRestrictionCompactSections_corestrict i hi F e.le s)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
