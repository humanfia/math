-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.GodementInjectives
import Submission.Lib.HS304SheafCharacters.SheafProductSections
import Submission.Lib.HS304SheafCharacters.CompactSectionExtension

/-!
# Flasque injective presentations and compact section extension

The canonical product of point skyscrapers is flasque as well as injective.
An arbitrary injective sheaf retracts from this target, so it has the
compact-neighborhood section-extension property used for soft resolutions.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

variable {K : Type} [Field K] {X : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat.{0} K) X)

/-- Point-skyscraper products give enough injectives for module sheaves. -/
scoped instance moduleSheaf_enoughInjectives :
    EnoughInjectives (TopCat.Sheaf (ModuleCat.{0} K) X) where
  presentation F := ⟨godementInjectivePresentation F⟩

/-- The canonical Godement target is flasque. -/
theorem godementSheaf_isFlasque : TopCat.Sheaf.IsFlasque (godementSheaf F) :=
  sheafProduct_isFlasque (fun x : X => godementComponent F x)
    (fun x => skyscraperSheaf_isFlasque x ((sheafStalk x).obj F))

/-- Every injective module sheaf extends sections on neighborhoods of compact sets. -/
theorem injective_hasCompactSectionExtension [Injective F] : HasCompactSectionExtension F := by
  have := godementUnit_mono F
  have := godementSheaf_isFlasque F
  let r := Injective.factorThru (𝟙 F) (godementUnit F)
  exact hasCompactSectionExtension_of_retract (godementUnit F) r
    (Injective.comp_factorThru (𝟙 F) (godementUnit F))
    (hasCompactSectionExtension_of_isFlasque (godementSheaf F))

end

end Submission.Lib.HS304SheafCharacters
