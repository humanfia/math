-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/BallSourceTransport.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PushModels

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance ballSourceDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance ballSourceTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance ballSourceSemiRetracts (d : ℕ) : (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- Proper-duality comparison and the canonical constant comparison identify
the pushed dual of a constant source with the pushed specified ball dual.
All maps are the ones supplied by the fixed Geometry. -/
lemma source_dual_push_of_ball_model {j : ℕ} (T : Geometry j) (X : TestSpace) (n : ℕ)
    (u : (TestSpace.closedBall n).top ≃ₜ X.top) (Q : TestCategory X.top)
    (hQ : Nonempty (Q.obj ≅ realConstantComplex X.top))
    (g : C(X.top, (TestSpace.sphere (2 * j + 3)).top))
    (h : semialgebraicObjects (2 * j + 3)
      ((derivedPush (TopCat.ofHom (g.comp (u : C((TestSpace.closedBall n).top, X.top))))).obj
        ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj)) :
    semialgebraicObjects (2 * j + 3)
      (((T.push X (TestSpace.sphere (2 * j + 3)) g).functor.obj ((T.duality X).obj Q)).obj) := by
  obtain ⟨eQ⟩ := hQ
  let B := TestSpace.closedBall n
  let S := TestSpace.sphere (2 * j + 3)
  let F := T.push B X (u : C(B.top, X.top))
  let G := T.push X S g
  haveI : IsIso (canonicalConstantPush (TopCat.ofHom (u : C(B.top, X.top)))) :=
    T.localTheory.homeoConstantIso B X u
  let e : Q ≅ F.functor.obj (T.ballObject n) :=
    (testInclusion X.top).preimageIso
      (eQ ≪≫ asIso (canonicalConstantPush (TopCat.ofHom (u : C(B.top, X.top)))) ≪≫
        (derivedPush (TopCat.ofHom (u : C(B.top, X.top)))).mapIso (T.ballObjectIso n).symm ≪≫
        ((T.underlyingPush B X (u : C(B.top, X.top))).app (T.ballObject n)).symm)
  let a : (T.duality X).obj Q ≅ F.functor.obj ((T.duality B).obj (T.ballObject n)) :=
    ((T.duality X).functor.mapIso e.op).symm ≪≫ (F.compare (T.ballObject n)).symm
  let eTarget : (G.functor.obj ((T.duality X).obj Q)).obj ≅
      (derivedPush (TopCat.ofHom (g.comp (u : C(B.top, X.top))))).obj
        ((T.duality B).obj (T.ballObject n)).obj :=
    (testInclusion S.top).mapIso (G.functor.mapIso a) ≪≫
      (T.underlyingPush X S g).app _ ≪≫
      (derivedPush (TopCat.ofHom g)).mapIso
        ((T.underlyingPush B X (u : C(B.top, X.top))).app _) ≪≫
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ)
        (TopCat.ofHom (u : C(B.top, X.top))) (TopCat.ofHom g)).symm.app _
  exact (semialgebraicObjects (2 * j + 3)).prop_of_iso eTarget.symm h

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
