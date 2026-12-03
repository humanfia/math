import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_verdier_sphere_line
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {X Y : TopCat.{0}}
  [HasDerivedCategory.{1} (RealSheaf X)] [HasDerivedCategory.{1} (RealSheaf Y)]

/-- The corresponding actual derived inverse image, in any single degree. -/
def derivedConstantPullbackIso (f : X ⟶ Y) (q : ℤ) :
    (derivedPullback (R := ℝ) f).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) q).obj (realConstant Y)) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj (realConstant X) :=
  derivedPullbackSingleIso f q _ ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).mapIso
      (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f)

/-- The same isomorphism for the accepted locally constant model. -/
def derivedLocallyConstantPullbackIso (f : X ⟶ Y) (q : ℤ) :
    (derivedPullback (R := ℝ) f).obj
        ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) q).obj (lcSheaf Y)) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj (lcSheaf X) :=
  (derivedPullback (R := ℝ) f).mapIso
      ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) q).mapIso (realConstantIsoLC Y).symm) ≪≫
    derivedConstantPullbackIso f q ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).mapIso (realConstantIsoLC X)

end
end Submission.Obl.hs304_compact_character_class_covariance
