-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/FlabbyExact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.ModuleFlabbyExact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Support

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

/-- Compact section lifts can retain a prescribed compact support when the kernel is flabby. -/
theorem compactSections_supported_lift_of_flabby_kernel
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (U : Opens X) (C : Set X) (hC : IsCompact C)
    (s : S.X₃.obj.obj (op U)) (hs : s ∈ sectionsSupportedIn S.X₃ U C) :
    ∃ t : S.X₂.obj.obj (op U), t ∈ sectionsSupportedIn S.X₂ U C ∧
      S.g.hom.app (op U) t = s := by
  obtain ⟨t, ht⟩ := moduleSheaf_sections_surjective_of_flabby_kernel hS U s
  let V : Opens X := U ⊓ ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hVU : V ≤ U := inf_le_left
  have hsV : S.X₃.obj.map (homOfLE hVU).op s = 0 :=
    hs V hVU (Set.disjoint_left.mpr (by intro x hx hxC; exact hx.2 hxC))
  have htV : S.g.hom.app (op V) (S.X₂.obj.map (homOfLE hVU).op t) = 0 := by
    calc
      S.g.hom.app (op V) (S.X₂.obj.map (homOfLE hVU).op t) =
          S.X₃.obj.map (homOfLE hVU).op (S.g.hom.app (op U) t) :=
        ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hVU).op) t
      _ = 0 := by rw [ht]; exact hsV
  obtain ⟨u, hu⟩ :=
    Submission.Lib.HS304SheafCharacters.moduleSheaf_sections_exact_of_left_exact
      hS.exact hS.mono_f V (S.X₂.obj.map (homOfLE hVU).op t) htV
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective
    (S.X₁.obj.map (homOfLE hVU).op)).mp
      (TopCat.Presheaf.IsFlasque.epi (F := S.X₁.obj) _) u
  refine ⟨t - S.f.hom.app (op U) v, ?_, ?_⟩
  · apply sectionsSupportedIn_of_restriction_zero S.X₂ U C hC.isClosed
    rw [map_sub]
    have hn : S.f.hom.app (op V) (S.X₁.obj.map (homOfLE hVU).op v) =
        S.X₂.obj.map (homOfLE hVU).op (S.f.hom.app (op U) v) :=
      ConcreteCategory.congr_hom (S.f.hom.naturality (homOfLE hVU).op) v
    rw [← hn, hv, hu, sub_self]
  · have hfg : S.f.hom.app (op U) ≫ S.g.hom.app (op U) = 0 := by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
      rfl
    have hz : S.g.hom.app (op U) (S.f.hom.app (op U) v) = 0 :=
      ConcreteCategory.congr_hom hfg v
    rw [map_sub, ht, hz, sub_zero]

theorem compactSectionsMap_surjective_of_flabby_kernel
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (U : Opens X) :
    Function.Surjective (compactSectionsMap S.g U) := by
  intro s
  obtain ⟨C, hC, hCU, hs⟩ := s.property
  obtain ⟨t, htC, ht⟩ := compactSections_supported_lift_of_flabby_kernel hS U C hC s.val hs
  exact ⟨⟨t, C, hC, hCU, htC⟩, Subtype.ext ht⟩

local instance compactFlabbyExactAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

/-- Compact sections preserve a short exact sequence with flabby kernel. -/
theorem compactSections_shortExact_of_flabby_kernel
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (U : Opens X) :
    (S.map (compactSectionsFunctor U)).ShortExact := by
  have hlim := compactSectionsFunctor_preservesFiniteLimits (K := K) U
  have he := ((Functor.preservesFiniteLimits_tfae (compactSectionsFunctor (R := K) U)).out
    4 1 rfl rfl).mp hlim S hS
  refine { exact := he.1, mono_f := he.2, epi_g := ?_ }
  exact (ModuleCat.epi_iff_surjective _).mpr
    (compactSectionsMap_surjective_of_flabby_kernel hS U)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
