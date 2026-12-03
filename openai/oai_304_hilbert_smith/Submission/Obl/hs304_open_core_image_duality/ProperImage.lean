-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/ProperImage.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor
import Submission.Lib.HS304CompactSourceFunctors.TestPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- The literal compact-core inclusion into the local category is fully faithful. -/
def coreToLocalFullyFaithful {X : TestSpace} (L : LocalCategoryData X) :
    (coreToLocal L).FullyFaithful where
  preimage f := ObjectProperty.homMk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))
  (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

/-- The given comparison with the literal inclusion makes e fully faithful. -/
def systemComparisonFullyFaithful (X : TestSpace) : (e X).functor.FullyFaithful :=
  (coreToLocalFullyFaithful (L X)).ofIso (ce X).symm

/-- Proper local image and actual core image agree in the ambient category. -/
def properComparisonUnderlying (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) :
    testPush (TopCat.ofHom f) ⋙ (e Y).functor ≅
      (e X).functor ⋙ (M.proper X Y f hf).functor := by
  apply ((whiskeringRight _ _ _).obj (localInclusion (L Y))).preimageIso
  let cX : (e X).functor ⋙ localInclusion (L X) ≅ testInclusion X.top :=
    isoWhiskerRight (ce X) (localInclusion (L X))
  let cY : (e Y).functor ⋙ localInclusion (L Y) ≅ testInclusion Y.top :=
    isoWhiskerRight (ce Y) (localInclusion (L Y))
  exact Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ cY ≪≫ testPushUnderlying (TopCat.ofHom f) ≪≫
    isoWhiskerRight cX.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (M.properUnderlying X Y f hf).symm ≪≫
    (Functor.associator _ _ _).symm

/-- The actual direct image of a proper map, with the given system's duality. -/
def properCorePush (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) : ExactDualityFunctor (D X) (D Y) :=
  reflectExact (e Y) (systemComparisonFullyFaithful M D e ce Y)
    (testPush (TopCat.ofHom f)) (composeExact (e X) (M.proper X Y f hf))
    (properComparisonUnderlying M D e ce X Y f hf)

/-- Its underlying image is the literal derived direct image. -/
def properCorePushUnderlying (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) :
    (properCorePush M D e ce X Y f hf).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) :=
  testPushUnderlying (TopCat.ofHom f)

/-- The reflected proper push preserves the specified local proper pairing. -/
def properCorePushComparison (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) :
    DualityFunctor.CompatibleIso
      ((properCorePush M D e ce X Y f hf).toDualityFunctor.comp (e Y).toDualityFunctor)
      ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor) :=
  reflectDualityFunctorComparison (e Y).toDualityFunctor
    (systemComparisonFullyFaithful M D e ce Y) (testPush (TopCat.ofHom f))
    (composeExact (e X) (M.proper X Y f hf)).toDualityFunctor
    (properComparisonUnderlying M D e ce X Y f hf)

end
end Submission.Obl.hs304_open_core_image_duality
