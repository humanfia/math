-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/CompactCohomologySupport.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/CompactCohomologySupport.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ExactDerivedHomology
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.CompactDerivedSupport

/-! Compact derived stalk support controls all actual cohomology sheaves. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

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

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
