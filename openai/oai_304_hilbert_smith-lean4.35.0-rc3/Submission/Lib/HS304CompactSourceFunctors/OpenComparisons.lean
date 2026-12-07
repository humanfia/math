-- Adapted from: here:o164
import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction

set_option autoImplicit false

namespace Submission.Lib.HS304CompactSourceFunctors

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance openComparisonsDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The pinned cochain-level restriction is the actual derived inverse image. -/
def ambientOpenRestrictionPullbackIso (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (ambientOpenRestriction X U i hi).functor ≅
      Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom i) :=
  Submission.Lib.HS304TestTopology.derivedOpenRestrictionPullbackIso ℝ (TopCat.ofHom i) hi

def ambientOpenRestrictionIdentity (X : TestSpace)
    (hi : Topology.IsOpenEmbedding (ContinuousMap.id X.top)) :
    (ambientOpenRestriction X X (ContinuousMap.id X.top) hi).functor ≅ 𝟭 (Ambient X.top) :=
  ambientOpenRestrictionPullbackIso X X (ContinuousMap.id X.top) hi ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedPullbackIdIso ℝ

def ambientOpenRestrictionComposition (X U V : TestSpace)
    (i : C(U.top, X.top)) (k : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hik : Topology.IsOpenEmbedding (i.comp k)) :
    (ambientOpenRestriction X U i hi).functor ⋙
      (ambientOpenRestriction U V k hk).functor ≅
        (ambientOpenRestriction X V (i.comp k) hik).functor :=
  Functor.isoWhiskerRight (ambientOpenRestrictionPullbackIso X U i hi) _ ≪≫
    Functor.isoWhiskerLeft _ (ambientOpenRestrictionPullbackIso U V k hk) ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPullbackCompIso ℝ
      (TopCat.ofHom k) (TopCat.ofHom i)).symm ≪≫
    (ambientOpenRestrictionPullbackIso X V (i.comp k) hik).symm

/-- Actual open base change at the ambient derived-sheaf endpoints. -/
def ambientOpenBaseChange (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    derivedPush (TopCat.ofHom f) ⋙ (ambientOpenRestriction Y V k hk).functor ≅
      (ambientOpenRestriction X U i hi).functor ⋙ derivedPush (TopCat.ofHom g) :=
  Submission.Lib.HS304TestTopology.derivedPushforwardOpenSquareIso ℝ
    (TopCat.ofHom f) (TopCat.ofHom g) (TopCat.ofHom i) (TopCat.ofHom k) hi hk sq

end

end Submission.Lib.HS304CompactSourceFunctors
