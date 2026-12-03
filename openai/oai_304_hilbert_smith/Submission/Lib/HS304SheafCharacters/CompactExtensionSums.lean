-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactSectionExtension

/-!
# Isomorphisms and finite sums for compact section extension
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- Compact section extension is invariant under isomorphisms. -/
theorem hasCompactSectionExtension_of_iso
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} (e : F ≅ G)
    (hF : HasCompactSectionExtension F) : HasCompactSectionExtension G :=
  hasCompactSectionExtension_of_retract e.inv e.hom e.inv_hom_id hF

/-- Binary biproducts preserve compact section extension. -/
theorem hasCompactSectionExtension_biprod
    (F G : TopCat.Sheaf (ModuleCat.{0} K) X)
    (hF : HasCompactSectionExtension F) (hG : HasCompactSectionExtension G) :
    HasCompactSectionExtension (F ⊞ G) := by
  have h : HasCompactSectionExtension (∐ pairFunction F G) :=
    hasCompactSectionExtension_coproduct _ (by intro i; cases i <;> assumption)
  exact hasCompactSectionExtension_of_iso (biprod.isoCoprod F G).symm h

end

end Submission.Lib.HS304SheafCharacters
