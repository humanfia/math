-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.ExactDerivedHomology
import Submission.Lib.HS304ProperSheaves.CompactDerivedSupport

/-! Compact derived stalk support controls all actual cohomology sheaves. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

variable {K : Type} [Field K] {X : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- Every cohomology sheaf has zero stalk outside the same compact bound
that supports the total derived stalks. -/
theorem compactDerivedSupport_cohomology_stalks
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (hA : HasCompactDerivedStalkSupport A) :
    ∃ C : Set X, IsCompact C ∧ ∀ x : X, x ∉ C → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) x).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A)) := by
  obtain ⟨C, hC, hA⟩ := hA
  exact ⟨C, hC, fun x hx n =>
    exact_image_homology_isZero_of_derived_isZero (sheafStalk (K := K) x) A (hA x hx) n⟩

end

end Submission.Lib.HS304ProperSheaves
