-- Adapted from: here:o166
-- From x0899, commit a99206b, CanonicalNativeOpenPush.lean.
import Submission.Lib.HS304CharacterRefinement.RestrictionComparison
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304ProperSheaves.CanonicalOpenBaseChange
import Mathlib.CategoryTheory.Whiskering

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304CharacterRefinement

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance canonicalNativeOpenDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalNativeOpenTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalNativeOpenLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j)

/-- Core inclusion followed by the specified native open restriction. -/
def nativeCoreOpenRestriction (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : TestCategory X.top ⥤ LocalCategory (T.localData U) :=
  (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X U i hi).functor

/-- The actual ambient comparison for this restriction on every core object. -/
def nativeCoreOpenAmbientIso (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    nativeCoreOpenRestriction T X U i hi ⋙ localInclusion (T.localData U) ≅
      testInclusion X.top ⋙ derivedPullback (R := ℝ) (TopCat.ofHom i) := by
  let I := (T.inclusionDuality X).functor
  let J := localInclusion (T.localData X)
  let R := T.localTheory.ambientRestriction X U i hi
  exact isoWhiskerLeft I (T.localTheory.restrictionUnderlying X U i hi) ≪≫
    isoWhiskerRight (isoWhiskerRight (T.inclusionUnderlying X) J) R.functor ≪≫
    isoWhiskerLeft (testInclusion X.top) (ambientRestrictionPullbackIso i hi R)

/-- Native core direct image, then native open restriction of the result. -/
def nativeRestrictedCorePush (X Y V : TestSpace) (f : C(X.top, Y.top))
    (k : C(V.top, Y.top)) (hk : Topology.IsOpenEmbedding k) :
    TestCategory X.top ⥤ LocalCategory (T.localData V) :=
  (T.push X Y f).functor ⋙ nativeCoreOpenRestriction T Y V k hk

/-- Its comparison is the actual derived push followed by actual pullback. -/
def nativeRestrictedCorePushAmbientIso (X Y V : TestSpace) (f : C(X.top, Y.top))
    (k : C(V.top, Y.top)) (hk : Topology.IsOpenEmbedding k) :
    nativeRestrictedCorePush T X Y V f k hk ⋙ localInclusion (T.localData V) ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
        derivedPullback (R := ℝ) (TopCat.ofHom k) :=
  isoWhiskerLeft (T.push X Y f).functor (nativeCoreOpenAmbientIso T Y V k hk) ≪≫
    isoWhiskerRight (T.underlyingPush X Y f) (derivedPullback (R := ℝ) (TopCat.ofHom k))

/-- The exact native restricted direct image inverts the same map as its
actual ambient derived direct image and inverse image. -/
theorem nativeRestrictedCorePush_map_isIso (X Y V : TestSpace) (f : C(X.top, Y.top))
    (k : C(V.top, Y.top)) (hk : Topology.IsOpenEmbedding k)
    {A B : TestCategory X.top} (s : A ⟶ B)
    [IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map
      ((derivedPush (TopCat.ofHom f)).map ((testInclusion X.top).map s)))] :
    IsIso ((nativeRestrictedCorePush T X Y V f k hk).map s) := by
  let J := localInclusion (T.localData V)
  let e := nativeRestrictedCorePushAmbientIso T X Y V f k hk
  have h : IsIso ((testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
      derivedPullback (R := ℝ) (TopCat.ofHom k)).map s) := by
    change IsIso ((derivedPullback (R := ℝ) (TopCat.ofHom k)).map
      ((derivedPush (TopCat.ofHom f)).map ((testInclusion X.top).map s)))
    infer_instance
  letI : IsIso (J.map ((nativeRestrictedCorePush T X Y V f k hk).map s)) :=
    (NatIso.isIso_map_iff e s).mpr h
  exact isIso_of_reflects_iso _ J

/-- Native restriction to the source open followed by its native proper image. -/
def nativeProperFromCoreOpen (X U V : TestSpace) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (hg : IsProperMap g) (hi : Topology.IsOpenEmbedding i) :
    TestCategory X.top ⥤ LocalCategory (T.localData V) :=
  nativeCoreOpenRestriction T X U i hi ⋙ (T.localTheory.proper U V g hg).functor

/-- Its actual ambient comparison is pullback followed by direct image. -/
def nativeProperFromCoreOpenAmbientIso (X U V : TestSpace) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (hg : IsProperMap g) (hi : Topology.IsOpenEmbedding i) :
    nativeProperFromCoreOpen T X U V g i hg hi ⋙ localInclusion (T.localData V) ≅
      testInclusion X.top ⋙ derivedPullback (R := ℝ) (TopCat.ofHom i) ⋙
        derivedPush (TopCat.ofHom g) :=
  isoWhiskerLeft (nativeCoreOpenRestriction T X U i hi)
      (T.localTheory.properUnderlying U V g hg) ≪≫
    isoWhiskerRight (nativeCoreOpenAmbientIso T X U i hi) (derivedPush (TopCat.ofHom g))

/-- A canonical AMBIENT native open-base-change comparison using the literal
accepted derived mate, distinct from the separately supplied compatible comparison. -/
def canonicalNativeOpenPushAmbientIso (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hg : IsProperMap g) (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    nativeRestrictedCorePush T X Y V f k hk ⋙ localInclusion (T.localData V) ≅
      nativeProperFromCoreOpen T X U V g i hg hi ⋙ localInclusion (T.localData V) :=
  nativeRestrictedCorePushAmbientIso T X Y V f k hk ≪≫
    isoWhiskerLeft (testInclusion X.top)
      (Submission.Lib.HS304ProperSheaves.canonicalOpenBaseChangeIso ℝ
        (TopCat.ofHom f) (TopCat.ofHom g) (TopCat.ofHom i) (TopCat.ofHom k) hi hk sq) ≪≫
    (nativeProperFromCoreOpenAmbientIso T X U V g i hg hi).symm

/-- Lift the actual ambient comparison through the fully faithful native
inclusion. This is a natural isomorphism on ALL source core objects.
No pairing-preservation assertion is built into this chosen comparison. -/
def canonicalNativeOpenPushIso (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hg : IsProperMap g) (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    nativeRestrictedCorePush T X Y V f k hk ≅ nativeProperFromCoreOpen T X U V g i hg hi :=
  ((Functor.FullyFaithful.ofFullyFaithful (localInclusion (T.localData V))).whiskeringRight
    (TestCategory X.top)).preimageIso
      (canonicalNativeOpenPushAmbientIso T X Y U V f g i k hg hi hk sq)

/-- The full-inclusion image of every chosen native component is exactly
the explicit ambient canonical-mate chain above. -/
theorem canonicalNativeOpenPushIso_hom (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hg : IsProperMap g) (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k))
    (A : TestCategory X.top) :
    (localInclusion (T.localData V)).map
        ((canonicalNativeOpenPushIso T X Y U V f g i k hg hi hk sq).hom.app A) =
      (canonicalNativeOpenPushAmbientIso T X Y U V f g i k hg hi hk sq).hom.app A := by
  exact congrArg (fun τ => NatTrans.app τ A)
    (((Functor.FullyFaithful.ofFullyFaithful (localInclusion (T.localData V))).whiskeringRight
      (TestCategory X.top)).map_preimage
        (canonicalNativeOpenPushAmbientIso T X Y U V f g i k hg hi hk sq).hom)

end

end Submission.Lib.HS304CharacterRefinement
