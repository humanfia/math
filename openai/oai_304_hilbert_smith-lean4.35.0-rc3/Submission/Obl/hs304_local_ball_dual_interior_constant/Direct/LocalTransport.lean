-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/LocalTransport.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.ConstantModels
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.DualityHom
import Submission.Lib.HS304FiniteConstantForms

set_option autoImplicit false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance transportDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance transportTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Normalization applies to every local object with the actual constant underlying complex. -/
def normalizedConstantDualIso
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (a : A.obj ≅ realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj A ≅ A := by
  let q : A ≅ (M.finiteConstants U).obj realLine :=
    (localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))).preimageIso
      (a ≪≫ (finiteRealIso M U).symm)
  exact (M.duality _).functor.mapIso q.symm.op ≪≫
    (Submission.Lib.HS304FiniteConstantForms.localPositiveLine M U).pairing.symm ≪≫ q.symm

/-- Proper duality, viewed in the fixed ambient derived categories. -/
def properDualAmbientIso (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) :
    ((M.duality Y).obj ((M.proper X Y f hf).functor.obj A)).obj ≅
      (derivedPush (TopCat.ofHom f)).obj ((M.duality X).obj A).obj :=
  (localInclusion (L Y)).mapIso
      ((M.proper X Y f hf).toDualityFunctor.compare A).symm ≪≫
    (M.properUnderlying X Y f hf).app ((M.duality X).obj A)

/-- Any two local models of constants are canonically compared under a homeomorphism. -/
def homeoConstantLocalIso (X Y : TestSpace) (g : X.top ≃ₜ Y.top)
    (hg : IsProperMap (g : C(X.top, Y.top)))
    (A : LocalCategory (L X)) (B : LocalCategory (L Y))
    (a : A.obj ≅ realConstantComplex X.top)
    (b : B.obj ≅ realConstantComplex Y.top) :
    (M.proper X Y (g : C(X.top, Y.top)) hg).functor.obj A ≅ B := by
  let f : X.top ⟶ Y.top := TopCat.ofHom (g : C(X.top, Y.top))
  letI : IsIso (canonicalConstantPush f) := M.homeoConstantIso X Y g
  exact (localInclusion (L Y)).preimageIso
    ((M.properUnderlying X Y (g : C(X.top, Y.top)) hg).app A ≪≫
      (derivedPush f).mapIso a ≪≫ (asIso (canonicalConstantPush f)).symm ≪≫ b.symm)

/-- The shifted dual of a local constant transports through an actual homeomorphism. -/
def homeoConstantDualShiftIso (X Y : TestSpace) (g : X.top ≃ₜ Y.top)
    (hg : IsProperMap (g : C(X.top, Y.top)))
    (A : LocalCategory (L X)) (B : LocalCategory (L Y))
    (a : A.obj ≅ realConstantComplex X.top)
    (b : B.obj ≅ realConstantComplex Y.top) (s : ℤ)
    (e : (M.duality X).obj A ≅ A⟦s⟧) :
    (M.duality Y).obj B ≅ B⟦s⟧ := by
  let F := M.proper X Y (g : C(X.top, Y.top)) hg
  letI := F.commShift
  let q := homeoConstantLocalIso M X Y g hg A B a b
  exact (M.duality Y).functor.mapIso q.op ≪≫
    (F.toDualityFunctor.compare A).symm ≪≫ F.functor.mapIso e ≪≫
    (F.functor.commShiftIso s).app A ≪≫ (shiftFunctor _ s).mapIso q

/-- The chosen literal point object in the auxiliary local category. -/
abbrev localPointConstant := (coreToLocal (L TestSpace.point)).obj pointConstant

/-- The chosen literal ball object in the auxiliary local category. -/
abbrev localBallConstant (n : ℕ) :=
  (coreToLocal (L (TestSpace.closedBall n))).obj (ballConstant n)

/-- Once point normalization is known, the zero-dimensional ball needs no new calculation. -/
def zeroBallDualShiftIso (s : ℤ)
    (e : (M.duality TestSpace.point).obj (localPointConstant (L := L)) ≅
      (localPointConstant (L := L))⟦s⟧) :
    (M.duality (TestSpace.closedBall 0)).obj (localBallConstant (L := L) 0) ≅
      (localBallConstant (L := L) 0)⟦s⟧ := by
  apply homeoConstantDualShiftIso M TestSpace.point (TestSpace.closedBall 0)
    zeroBallPointHomeomorph.symm
    zeroBallPointHomeomorph.symm.isProperMap
    (localPointConstant (L := L)) (localBallConstant (L := L) 0)
    (Iso.refl _) (Iso.refl _) s e

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
