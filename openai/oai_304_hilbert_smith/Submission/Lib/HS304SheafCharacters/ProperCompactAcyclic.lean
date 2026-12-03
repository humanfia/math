-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.ProperCompactExtension
import Submission.Lib.HS304SheafCharacters.GodementFlasque
import Submission.Lib.HS304SheafCharacters.AcyclicExtensionClass
import Submission.Lib.HS304SheafCharacters.CompactExtensionSums
import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage

/-!
# Proper direct-image acyclicity for compact section extension

The actual positive right-derived functors of a closed map with compact
fibers vanish on module sheaves that extend sections near compact sets.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

attribute [local instance] Submission.Lib.HS304CoefficientSheaf.modulePushforward_additive

noncomputable section

open CategoryTheory CategoryTheory.Limits

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X]

/-- Compact-extending sheaves are acyclic for proper direct image,
expressed with Mathlib's actual positive right-derived functors. -/
theorem closed_compact_rightDerived_isZero
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    (hF : HasCompactSectionExtension F) (n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerived (n + 1)).obj F) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} K) q
  have : P.Additive := ⟨rfl⟩
  apply rightDerived_isZero_of_extensionClass P HasCompactSectionExtension
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun A hA => @injective_hasCompactSectionExtension K _ X A hA)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => closed_compact_pushforward_shortExact q hq hK S hS h₁) F hF n

/-- Coproducts of compact-extending sheaves remain proper-direct-image acyclic. -/
theorem closed_compact_rightDerived_coproduct_isZero
    (q : X ⟶ Y) (hq : IsClosedMap q)
    (hK : ∀ y : Y, IsCompact (q ⁻¹' {y})) {ι : Type}
    (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X)
    (hF : ∀ i, HasCompactSectionExtension (F i)) (n : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerived (n + 1)).obj (∐ F)) :=
  closed_compact_rightDerived_isZero q hq hK _ (hasCompactSectionExtension_coproduct F hF) n

end

end Submission.Lib.HS304SheafCharacters
