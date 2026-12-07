-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/FlasqueDerivedGlobalSections.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ModuleFlasqueExactness
import Submission.Obl.hs304_compact_source_bounded.LocalExactness
import Submission.Lib.HS304SheafCharacters.DerivedExtensionClass
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves

/-! Actual derived global sections of flasque complexes on arbitrary spaces. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {K : Type} [Field K] (X : TopCat.{0})

theorem moduleSheafFlasque_biprod
    (F G : TopCat.Sheaf (ModuleCat.{0} K) X)
    [TopCat.Sheaf.IsFlasque F] [TopCat.Sheaf.IsFlasque G] :
    TopCat.Sheaf.IsFlasque (F ⊞ G) := by
  have : TopCat.Sheaf.IsFlasque (∏ᶜ pairFunction F G) :=
    sheafProduct_isFlasque (pairFunction F G) (by intro j; cases j <;> assumption)
  have : TopCat.Sheaf.IsFlasque (F ⨯ G) := by
    change TopCat.Sheaf.IsFlasque (∏ᶜ pairFunction F G)
    assumption
  exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
    (Retract.ofIso (biprod.isoProd F G))

/-- Global sections preserve short exact sequences with flasque kernel,
without any compactness assumption on the base. -/
theorem flasque_globalSections_shortExact
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] :
    (S.map (moduleSheafGlobalSections X)).ShortExact := by
  have hf : Mono S.f := hS.mono_f
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := moduleSheaf_epi_sections_of_flasque_kernel K X S hS ⊤ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro s hs
    exact moduleSheaf_sections_exact_of_left_exact hS.exact hS.mono_f ⊤ s hs
  · change Mono (S.f.hom.app (op ⊤))
    have : Mono S.f.hom :=
      inferInstanceAs (Mono ((TopCat.Sheaf.forget (ModuleCat.{0} K) X).map S.f))
    infer_instance

/-- Direct image along any continuous map preserves a short exact
sequence whose kernel is flasque: the required lifts exist on each
actual inverse-image open subset. -/
theorem flasque_pushforward_shortExact {Y : TopCat.{0}} (q : X ⟶ Y)
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q)).ShortExact := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  have hsections : ∀ U : (Opens Y)ᵒᵖ, Epi ((P.map S.g).hom.app U) := by
    intro U
    exact moduleSheaf_epi_sections_of_flasque_kernel K X S hS ((Opens.map q).obj U.unop)
  have hg : Epi (P.map S.g).hom := by
    letI := hsections
    exact NatTrans.epi_of_epi_app _
  have : Epi (P.map S.g) := Functor.epi_of_epi_map (TopCat.Sheaf.forget (ModuleCat.{0} K) Y) hg
  have hleft := (((Functor.preservesFiniteLimits_tfae P).out 2 4 rfl rfl).mpr
    (inferInstance : PreservesFiniteLimits P)) S ⟨hS.exact, hS.mono_f⟩
  exact { exact := hleft.1, mono_f := hleft.2, epi_g := ‹Epi (P.map S.g)› }

section Pushforward

variable {Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]

/-- The actual total direct-image unit is invertible on bounded-below
flasque complexes for every continuous map. -/
theorem flasque_pushforward_rightDerivedFunctorPlusUnit_isIso (q : X ⟶ Y)
    (L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlusUnit.app L) := by
  apply rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) TopCat.Sheaf.IsFlasque
    (fun e h => by
      have := h
      exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
        (Retract.ofIso e.symm))
    (fun A hA => @Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque
      K _ X A hA)
    (fun A B hA hB => @moduleSheafFlasque_biprod K _ X A B hA hB)
    (fun S hS h₁ h₂ => @moduleSheaf_isFlasque_of_shortExact K _ X S hS h₁ h₂)
    (fun S hS h₁ => @flasque_pushforward_shortExact K _ X Y q S hS h₁) L hL

end Pushforward

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- The actual chosen total derived unit is invertible on bounded-below
complexes of flasque module sheaves on any topological space. -/
theorem flasque_globalSections_rightDerivedFunctorPlusUnit_isIso
    (L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) :
    IsIso ((moduleSheafGlobalSections X).rightDerivedFunctorPlusUnit.app L) := by
  apply rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (moduleSheafGlobalSections X) TopCat.Sheaf.IsFlasque
    (fun e h => by
      have := h
      exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
        (Retract.ofIso e.symm))
    (fun A hA => @Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque
      K _ X A hA)
    (fun A B hA hB => @moduleSheafFlasque_biprod K _ X A B hA hB)
    (fun S hS h₁ h₂ => @moduleSheaf_isFlasque_of_shortExact K _ X S hS h₁ h₂)
    (fun S hS h₁ => @flasque_globalSections_shortExact K _ X S hS h₁) L hL

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
