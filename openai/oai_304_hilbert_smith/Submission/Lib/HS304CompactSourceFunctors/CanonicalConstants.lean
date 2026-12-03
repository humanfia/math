-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants

set_option autoImplicit false

namespace Submission.Lib.HS304CompactSourceFunctors

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance canonicalConstantsDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The fixed coefficient-one map is the accepted canonical derived map. -/
theorem canonicalConstantPush_eq {X Y : TopCat.{0}} (f : X ⟶ Y) :
    canonicalConstantPush f =
      Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
        (ModuleCat.of ℝ ℝ) f := rfl

/-- The actual coefficient-one identification is invertible for a homeomorphism. -/
theorem canonicalConstantPush_isIso_of_iso {X Y : TopCat.{0}} (e : X ≅ Y) :
    IsIso (canonicalConstantPush e.hom) := by
  rw [canonicalConstantPush_eq]
  exact Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush_isIso_of_iso
    ℝ (ModuleCat.of ℝ ℝ) e

theorem canonicalConstantPush_homeo (X Y : TestSpace) (g : X.top ≃ₜ Y.top) :
    IsIso (canonicalConstantPush (TopCat.ofHom (g : C(X.top, Y.top)))) := by
  exact canonicalConstantPush_isIso_of_iso (TopCat.isoOfHomeo g)

end

end Submission.Lib.HS304CompactSourceFunctors
