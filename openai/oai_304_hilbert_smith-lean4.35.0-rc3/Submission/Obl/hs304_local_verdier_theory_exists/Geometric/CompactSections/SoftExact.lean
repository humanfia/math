-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/SoftExact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Support
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.LeftExact
import Submission.Lib.HS304SheafCharacters.CompactExtensionQuotients

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- Compact sections lift when the kernel extends near compact sets. The
correction is made on a compact annulus, so the lift stays compact. -/
theorem compactSectionsMap_surjective_of_compact_extension_kernel
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁) (U : Opens X) :
    Function.Surjective (compactSectionsMap S.g U) := by
  intro s
  obtain ⟨C, hC, hCU, hsC⟩ := s.property
  obtain ⟨V, hVU, hCV, t, ht⟩ :=
    sheaf_lift_near_compact_of_kernel_extension S hS hker U s.val C hC hCU
  obtain ⟨D, hD, hCD, hDV⟩ := exists_compact_between hC V.isOpen hCV
  let O : Opens X := ⟨interior D, isOpen_interior⟩
  have hOV : O ≤ V := fun x hx => hDV (interior_subset hx)
  have hOU : O ≤ U := hOV.trans hVU
  obtain ⟨E, hE, hCE, hEO⟩ := exists_compact_between hC O.isOpen hCD
  let B : Opens X := V ⊓ ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hBV : B ≤ V := inf_le_left
  have hsB : S.X₃.obj.map (homOfLE (hBV.trans hVU)).op s.val = 0 :=
    hsC B (hBV.trans hVU)
      (Set.disjoint_left.mpr (by intro x hx hxC; exact hx.2 hxC))
  have htB : S.g.hom.app (op B) (S.X₂.obj.map (homOfLE hBV).op t) = 0 := by
    calc
      _ = S.X₃.obj.map (homOfLE hBV).op (S.g.hom.app (op V) t) :=
        ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hBV).op) t
      _ = 0 := by rw [ht, sectionRestriction_comp]; exact hsB
  obtain ⟨u, hu⟩ := moduleSheaf_sections_exact_of_left_exact
    hS.exact hS.mono_f B (S.X₂.obj.map (homOfLE hBV).op t) htB
  let A : Set X := D \ interior E
  have hA : IsCompact A := hD.diff isOpen_interior
  have hAB : A ⊆ B := by
    intro x hx
    exact ⟨hDV hx.1, fun hxC => hx.2 (hCE hxC)⟩
  obtain ⟨v, W, hWB, hAW, hv⟩ := hker B u A hA hAB
  have hWV : W ≤ V := hWB.trans hBV
  have htW : S.X₂.obj.map (homOfLE hWV).op t =
      S.f.hom.app (op W) (S.X₁.obj.map (homOfLE (le_top : W ≤ ⊤)).op v) := by
    calc
      _ = S.X₂.obj.map (homOfLE hWB).op
          (S.X₂.obj.map (homOfLE hBV).op t) := (sectionRestriction_comp _ _ _ _).symm
      _ = S.X₂.obj.map (homOfLE hWB).op (S.f.hom.app (op B) u) := by rw [hu]
      _ = S.f.hom.app (op W) (S.X₁.obj.map (homOfLE hWB).op u) :=
        (ConcreteCategory.congr_hom (S.f.hom.naturality (homOfLE hWB).op) u).symm
      _ = _ := by rw [← hv]
  let t' : S.X₂.obj.obj (op V) :=
    t - S.f.hom.app (op V) (S.X₁.obj.map (homOfLE (le_top : V ≤ ⊤)).op v)
  have ht'W : S.X₂.obj.map (homOfLE hWV).op t' = 0 := by
    dsimp [t']
    rw [map_sub]
    have hn := ConcreteCategory.congr_hom (S.f.hom.naturality (homOfLE hWV).op)
      (S.X₁.obj.map (homOfLE (le_top : V ≤ ⊤)).op v)
    change S.f.hom.app (op W) (S.X₁.obj.map (homOfLE hWV).op
      (S.X₁.obj.map (homOfLE (le_top : V ≤ ⊤)).op v)) =
      S.X₂.obj.map (homOfLE hWV).op (S.f.hom.app (op V)
        (S.X₁.obj.map (homOfLE (le_top : V ≤ ⊤)).op v)) at hn
    rw [← hn, sectionRestriction_comp, htW, sub_self]
  have ht'g : S.g.hom.app (op V) t' = S.X₃.obj.map (homOfLE hVU).op s.val := by
    have hfg : S.f.hom.app (op V) ≫ S.g.hom.app (op V) = 0 := by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
      rfl
    have hz : S.g.hom.app (op V) (S.f.hom.app (op V)
        (S.X₁.obj.map (homOfLE (le_top : V ≤ ⊤)).op v)) = 0 :=
      ConcreteCategory.congr_hom hfg
        (S.X₁.obj.map (homOfLE (le_top : V ≤ ⊤)).op v)
    dsimp [t']
    rw [map_sub, ht, hz, sub_zero]
  let L : Set X := D \ W
  have hL : IsCompact L := hD.diff W.isOpen
  have hLO : L ⊆ O := by
    intro x hx
    have hxE : x ∈ interior E := by
      by_contra hxE
      exact hx.2 (hAW ⟨hx.1, hxE⟩)
    exact hEO (interior_subset hxE)
  have ht'L : S.X₂.obj.map (homOfLE hOV).op t' ∈ sectionsSupportedIn S.X₂ O L := by
    intro Q hQO hQL
    have hQW : Q ≤ W := by
      intro x hx
      by_contra hxW
      exact Set.disjoint_left.mp hQL hx ⟨interior_subset (hQO hx), hxW⟩
    change S.X₂.obj.map (homOfLE hQO).op (S.X₂.obj.map (homOfLE hOV).op t') = 0
    rw [sectionRestriction_comp]
    rw [← sectionRestriction_comp S.X₂ hQW hWV t', ht'W, map_zero]
  let tO : compactSections S.X₂ O :=
    ⟨S.X₂.obj.map (homOfLE hOV).op t', L, hL, hLO, ht'L⟩
  let tU := compactCorestrict S.X₂ hOU tO
  refine ⟨tU, Subtype.ext ?_⟩
  apply compactExtension_unique S.X₃ hOU
    (S.X₃.obj.map (homOfLE hOU).op s.val) _ s.val
  · constructor
    · have hn := ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hOU).op) tU.val
      change S.g.hom.app (op O) (S.X₂.obj.map (homOfLE hOU).op tU.val) =
        S.X₃.obj.map (homOfLE hOU).op (S.g.hom.app (op U) tU.val) at hn
      change S.X₃.obj.map (homOfLE hOU).op (S.g.hom.app (op U) tU.val) = _
      rw [← hn, compactCorestrict_restrict]
      change S.g.hom.app (op O) (S.X₂.obj.map (homOfLE hOV).op t') = _
      calc
        _ = S.X₃.obj.map (homOfLE hOV).op (S.g.hom.app (op V) t') :=
          ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hOV).op) t'
        _ = _ := by rw [ht'g, sectionRestriction_comp]
    · obtain ⟨Z, hZ, hZO, htZ⟩ := (extendCompactSection_spec S.X₂ hOU tO).2
      exact ⟨Z, hZ, hZO, sectionsSupportedIn_map S.g U Z htZ⟩
  · exact ⟨rfl, C, hC, hCD, hsC⟩

local instance softExactCompactAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

theorem compactSections_shortExact_of_compact_extension_kernel
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁) (U : Opens X) :
    (S.map (compactSectionsFunctor U)).ShortExact := by
  have hlim := compactSectionsFunctor_preservesFiniteLimits (K := K) U
  have he := ((Functor.preservesFiniteLimits_tfae (compactSectionsFunctor (R := K) U)).out
    4 1 rfl rfl).mp hlim S hS
  refine { exact := he.1, mono_f := he.2, epi_g := ?_ }
  exact (ModuleCat.epi_iff_surjective _).mpr
    (compactSectionsMap_surjective_of_compact_extension_kernel hS hker U)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
