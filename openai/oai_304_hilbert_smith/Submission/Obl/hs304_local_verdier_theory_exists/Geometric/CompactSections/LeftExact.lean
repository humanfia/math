-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/LeftExact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Basic
import Submission.Lib.HS304SheafCharacters.ModuleSheafExactSections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}}

theorem moduleSheaf_mono_sections_injective {F G : X.Sheaf (ModuleCat.{0} K)}
    (a : F ⟶ G) [Mono a] (U : Opens X) : Function.Injective (a.hom.app (op U)) := by
  have h : Mono ((TopCat.Sheaf.forget (ModuleCat.{0} K) X).map a) := inferInstance
  have happ : Mono (a.hom.app (op U)) :=
    Functor.map_mono ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U))
      ((TopCat.Sheaf.forget (ModuleCat.{0} K) X).map a)
  exact (ModuleCat.mono_iff_injective _).mp happ

theorem compactSectionsMap_injective {F G : X.Sheaf (ModuleCat.{0} K)}
    (a : F ⟶ G) [Mono a] (U : Opens X) : Function.Injective (compactSectionsMap a U) := by
  intro s t hst
  apply Subtype.ext
  apply moduleSheaf_mono_sections_injective a U
  exact congrArg Subtype.val hst

theorem compactSections_supported_preimage {F G : X.Sheaf (ModuleCat.{0} K)}
    (a : F ⟶ G) [Mono a] (U : Opens X) (C : Set X) (s : F.obj.obj (op U))
    (hs : (a.hom.app (op U)).hom s ∈ sectionsSupportedIn G U C) :
    s ∈ sectionsSupportedIn F U C := by
  intro V hVU hVC
  apply moduleSheaf_mono_sections_injective a V
  have hn := ConcreteCategory.congr_hom (a.hom.naturality (homOfLE hVU).op) s
  calc
    a.hom.app (op V) ((F.obj.map (homOfLE hVU).op).hom s) =
        (G.obj.map (homOfLE hVU).op).hom ((a.hom.app (op U)).hom s) := hn
    _ = 0 := hs V hVU hVC
    _ = a.hom.app (op V) 0 := (map_zero _).symm

/-- Kernel lifts of compact sections retain their specified compact support. -/
theorem compactSections_exact_of_left_exact
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.Exact) (hf : Mono S.f)
    (U : Opens X) (s : compactSections S.X₂ U) (hs : compactSectionsMap S.g U s = 0) :
    ∃ t : compactSections S.X₁ U, compactSectionsMap S.f U t = s := by
  have : Mono S.f := hf
  obtain ⟨t, ht⟩ := Submission.Lib.HS304SheafCharacters.moduleSheaf_sections_exact_of_left_exact
    hS hf U s.val (congrArg Subtype.val hs)
  obtain ⟨C, hC, hCU, hsC⟩ := s.property
  have htC : t ∈ sectionsSupportedIn S.X₁ U C :=
    compactSections_supported_preimage S.f U C t (by simpa only [ht] using hsC)
  exact ⟨⟨t, C, hC, hCU, htC⟩, Subtype.ext ht⟩

local instance compactLeftExactAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

theorem compactSectionsFunctor_preservesMonomorphisms (U : Opens X) :
    (compactSectionsFunctor (R := K) U).PreservesMonomorphisms where
  preserves a := (ModuleCat.mono_iff_injective _).mpr (compactSectionsMap_injective a U)

theorem compactSectionsFunctor_preservesFiniteLimits (U : Opens X) :
    PreservesFiniteLimits (compactSectionsFunctor (R := K) U) := by
  apply ((Functor.preservesFiniteLimits_tfae (compactSectionsFunctor (R := K) U)).out 2 4).mp
  intro S ⟨hS, hf⟩
  have : Mono S.f := hf
  refine ⟨(ShortComplex.moduleCat_exact_iff _).mpr ?_,
    (ModuleCat.mono_iff_injective _).mpr (compactSectionsMap_injective S.f U)⟩
  intro s hs
  exact compactSections_exact_of_left_exact hS hf U s hs

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
