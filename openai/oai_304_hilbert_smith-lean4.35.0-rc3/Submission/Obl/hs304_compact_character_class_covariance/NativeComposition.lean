import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Mathlib.CategoryTheory.Whiskering

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeCompositionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeCompositionTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
  (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))

/-- The global ambient comparison is built from the specified underlying
push functors and the actual canonical derived-composition isomorphism. -/
def nativeCompositionAmbientIso :
    ((T.push X Y f).functor ⋙ (T.push Y Z g).functor) ⋙ testInclusion Z.top ≅
      (T.push X Z (g.comp f)).functor ⋙ testInclusion Z.top :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.push X Y f).functor (T.underlyingPush Y Z g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (T.underlyingPush X Y f) (derivedPush (TopCat.ofHom g)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (testInclusion X.top)
      (derivedPushforwardCompIso ℝ (TopCat.ofHom f) (TopCat.ofHom g)).symm ≪≫
    (T.underlyingPush X Z (g.comp f)).symm

/-- Fullness lifts this canonical ambient comparison to native core objects.
It is not asserted to preserve the pairings. -/
def nativeCompositionIso :
    (T.push X Y f).functor ⋙ (T.push Y Z g).functor ≅
      (T.push X Z (g.comp f)).functor :=
  ((Functor.whiskeringRight (TestCategory X.top) (TestCategory Z.top) (Ambient Z.top)).obj
    (testInclusion Z.top)).preimageIso (nativeCompositionAmbientIso T X Y Z f g)

/-- Every component retains its specified full-inclusion image. -/
theorem nativeCompositionIso_hom (A : TestCategory X.top) :
    (testInclusion Z.top).map ((nativeCompositionIso T X Y Z f g).hom.app A) =
      (nativeCompositionAmbientIso T X Y Z f g).hom.app A := by
  let W := (Functor.whiskeringRight (TestCategory X.top) (TestCategory Z.top) (Ambient Z.top)).obj
    (testInclusion Z.top)
  change (W.map ((W.preimageIso (nativeCompositionAmbientIso T X Y Z f g)).hom)).app A = _
  rw [Functor.preimageIso_hom, W.map_preimage]

theorem nativeCompositionIso_inv (A : TestCategory X.top) :
    (testInclusion Z.top).map ((nativeCompositionIso T X Y Z f g).inv.app A) =
      (nativeCompositionAmbientIso T X Y Z f g).inv.app A := by
  let W := (Functor.whiskeringRight (TestCategory X.top) (TestCategory Z.top) (Ambient Z.top)).obj
    (testInclusion Z.top)
  change (W.map ((W.preimageIso (nativeCompositionAmbientIso T X Y Z f g)).inv)).app A = _
  rw [Functor.preimageIso_inv, W.map_preimage]

/-- The ratio of any supplied global comparison and the canonical one is
a natural automorphism on the complete native source test category. -/
def nativeCompositionDefect
    (v : (T.push X Y f).functor ⋙ (T.push Y Z g).functor ≅
      (T.push X Z (g.comp f)).functor) :
    (T.push X Z (g.comp f)).functor ≅ (T.push X Z (g.comp f)).functor :=
  (nativeCompositionIso T X Y Z f g).symm ≪≫ v

/-- Conjugation by the underlying comparison makes the same defect an
actual natural automorphism of the global total derived direct image. -/
def ambientCompositionDefect
    (v : (T.push X Y f).functor ⋙ (T.push Y Z g).functor ≅
      (T.push X Z (g.comp f)).functor) :
    testInclusion X.top ⋙ derivedPush (TopCat.ofHom (g.comp f)) ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom (g.comp f)) :=
  (T.underlyingPush X Z (g.comp f)).symm ≪≫
    Functor.isoWhiskerRight (nativeCompositionDefect T X Y Z f g v) (testInclusion Z.top) ≪≫
    T.underlyingPush X Z (g.comp f)

end
end Submission.Obl.hs304_compact_character_class_covariance
