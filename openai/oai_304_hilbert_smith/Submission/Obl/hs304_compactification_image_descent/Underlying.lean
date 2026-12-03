import Submission.Lib.HS304CompactSourceFunctors.TestPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The literal inclusion of the core into the local full subcategory is fully faithful. -/
def coreToLocalFullyFaithful {X : TestSpace} (L : LocalCategoryData X) :
    (coreToLocal L).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom

/-- Any functor identified with that inclusion is fully faithful. -/
def coreEmbeddingFullyFaithful {X : TestSpace} (L : LocalCategoryData X)
    (e : TestCategory X.top ⥤ LocalCategory L) (ce : e ≅ coreToLocal L) :
    e.FullyFaithful :=
  (coreToLocalFullyFaithful L).ofIso ce.symm

/-- Two core images of the same actual derived direct image are naturally isomorphic. -/
def actualImageIso {X Y : TestSpace} (f : C(X.top, Y.top))
    (F G : TestCategory X.top ⥤ TestCategory Y.top)
    (hF : F ⋙ testInclusion Y.top ≅ testInclusion X.top ⋙ derivedPush (TopCat.ofHom f))
    (hG : G ⋙ testInclusion Y.top ≅ testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)) :
    F ≅ G :=
  Functor.fullyFaithfulCancelRight (testInclusion Y.top) (hF ≪≫ hG.symm)

/-- The composition of two actual core direct images is again an actual core direct image. -/
def actualImageComp {X Y Z : TestSpace} (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (F : TestCategory X.top ⥤ TestCategory Y.top)
    (G : TestCategory Y.top ⥤ TestCategory Z.top)
    (hF : F ⋙ testInclusion Y.top ≅ testInclusion X.top ⋙ derivedPush (TopCat.ofHom f))
    (hG : G ⋙ testInclusion Z.top ≅ testInclusion Y.top ⋙ derivedPush (TopCat.ofHom g)) :
    (F ⋙ G) ⋙ testInclusion Z.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom (g.comp f)) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F hG ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight hF (derivedPush (TopCat.ofHom g)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (testInclusion X.top)
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
        (R := ℝ) (TopCat.ofHom f) (TopCat.ofHom g)).symm

end

end Submission.Obl.hs304_compactification_image_descent
