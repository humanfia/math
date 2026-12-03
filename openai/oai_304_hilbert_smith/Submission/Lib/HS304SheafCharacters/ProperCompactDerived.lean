-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.ProperCompactAcyclic
import Submission.Lib.HS304SheafCharacters.DerivedExtensionClass

/-!
# Computing proper total direct image on compact-extending complexes

The canonical unit for the actual bounded below derived direct-image
functor is invertible on complexes of compact-extending module sheaves.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

attribute [local instance] Submission.Lib.HS304CoefficientSheaf.modulePushforward_additive

noncomputable section

open CategoryTheory CategoryTheory.Limits

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]

/-- Proper total direct image can be computed termwise on any bounded
below complex whose sheaves extend sections near compact subsets. -/
theorem closed_compact_rightDerivedFunctorPlusUnit_isIso
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.obj.X n)) :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlusUnit.app L) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  have : P.Additive := ⟨rfl⟩
  apply rightDerivedFunctorPlusUnit_isIso_of_extensionClass P HasCompactSectionExtension
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun A hA => @injective_hasCompactSectionExtension K _ X A hA)
    (fun A B hA hB => hasCompactSectionExtension_biprod A B hA hB)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => closed_compact_pushforward_shortExact q hq hK S hS h₁) L hL

end

end Submission.Lib.HS304SheafCharacters
