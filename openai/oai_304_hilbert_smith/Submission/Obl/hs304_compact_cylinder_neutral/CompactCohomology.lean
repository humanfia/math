import Submission.Lib.HS304SheafCharacters.ProperCompactDerived
import Submission.Lib.HS304SheafCharacters.CompactSectionsCoproduct

/-! Global sections on a compact Hausdorff space can be derived termwise
on bounded-below complexes of compact-extending sheaves. -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [CompactSpace X]

/-- Global sections on a compact space preserve a short exact sequence
whose kernel extends sections near compact subsets. -/
theorem compact_globalSections_shortExact
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁) :
    (S.map (moduleSheafGlobalSections (K := K) X)).ShortExact := by
  let G := moduleSheafGlobalSections (K := K) X
  have : PreservesFiniteLimits G := by
    exact inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K) ⋙
        (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op ⊤)))
  have : Epi (G.map S.g) := (ModuleCat.epi_iff_surjective _).mpr (by
    intro t
    obtain ⟨V, hV, hCV, s, hs⟩ := sheaf_lift_near_compact_of_kernel_extension
      S hS hker ⊤ t Set.univ isCompact_univ (by simp)
    have e : V = ⊤ := le_antisymm le_top (fun _ _ => hCV trivial)
    subst V
    refine ⟨s, ?_⟩
    change S.g.hom.app (op ⊤) s = t
    simpa using hs)
  have hleft := (((Functor.preservesFiniteLimits_tfae G).out 2 4 rfl rfl).mpr
    (inferInstance : PreservesFiniteLimits G)) S ⟨hS.exact, hS.mono_f⟩
  exact
    { exact := hleft.1
      mono_f := hleft.2
      epi_g := by
        change Epi (G.map S.g)
        infer_instance }

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
  [HasDerivedCategory (ModuleCat.{0} K)]

/-- The canonical derived global-section unit is an isomorphism for
complexes whose terms extend sections near compact subsets. -/
theorem compact_globalSections_rightDerivedFunctorPlusUnit_isIso
    (L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.obj.X n)) :
    IsIso ((moduleSheafGlobalSections (K := K) X).rightDerivedFunctorPlusUnit.app L) := by
  apply rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (moduleSheafGlobalSections (K := K) X) HasCompactSectionExtension
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun A hA => @injective_hasCompactSectionExtension K _ X A hA)
    (fun A B hA hB => hasCompactSectionExtension_biprod A B hA hB)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => compact_globalSections_shortExact S hS h₁) L hL

end
end Submission.Obl.hs304_compact_cylinder_neutral
