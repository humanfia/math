import Submission.Lib.HS304ProperSheaves.ExactDerivedHomologyNatIso
import Submission.Lib.HS304ProperSheaves.PointStalks
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance pullbackStalkChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X

/-- Every actual inverse image preserves the cohomology stalk at the
selected source point, naturally on the full bounded-below derived category. -/
def derivedPullbackCohomologyStalkIso {X Y : TopCat.{0}}
    (f : X ⟶ Y) (x : X) (q : ℤ) :
    derivedPullback (R := ℝ) f ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf X) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x ≅
      DerivedCategory.Plus.homologyFunctor (RealSheaf Y) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (f x) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (exactDerivedHomologyNatIso (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f) q) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (sheafPullbackStalkNatIso (K := ℝ) f x).symm

end
end Submission.Obl.hs304_compact_character_class_covariance
