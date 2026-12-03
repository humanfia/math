import Submission.Obl.hs304_local_point_ball_models.PointCohomology
import Submission.Obl.hs304_local_point_ball_models.ConstantPullback
import Submission.Obl.hs304_local_point_ball_models.ProperHom
import Submission.Obl.hs304_local_point_ball_models.LinearAdjunction
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance pointDualCohomDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointDualCohomAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance pointDualCohomLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance pointDualCohomPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance
local instance pointDualCohomPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f
local instance pointDualCohomNativePushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := ℝ) f).Linear ℝ := by
  change (derivedPush f).Linear ℝ
  exact Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Proper Hom reversal, including actual derived inverse image, is coefficient linear. -/
def properPullbackDualHomLinearEquiv (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) (B : LocalCategory (L Y)) :
    ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom f)).obj
      ((M.duality Y).obj B).obj ⟶ A.obj) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom f)).obj ((M.duality X).obj A).obj ⟶ B.obj) :=
  (linearAdjunctionHomEquivOfRight ℝ
    (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := ℝ) (TopCat.ofHom f)) ((M.duality Y).obj B).obj A.obj).trans
    (properDualHomLinearEquiv M X Y f hf A B)

/-- A normalized self-dual constant chart computes every actual point-dual cohomology group. -/
def pointDualCohomologyCostalkLinearEquiv
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (X : TestSpace) (N : LocalCategory (L X))
    (ni : N.obj ≅ realConstantComplex X.top)
    (nd : (M.duality X).obj N ≅ N) (z : X.top) (q : ℤ) :
    sheafStalk TestSpace.point.top (cohomologySheaf TestSpace.point.top
      ((M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x)).obj q)
        ⟨0, rfl⟩ ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X.top)⟦q⟧) := by
  let p := TestSpace.point
  let P : LocalCategory (L p) := (coreToLocal (L p)).obj x
  let A := (M.duality p).obj P
  let B : LocalCategory (L X) := N⟦q⟧
  let f : C(p.top, X.top) := ContinuousMap.const p.top z
  let F := derivedPush (TopCat.ofHom f)
  let G := Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom f)
  let beta : G.obj N.obj ≅ realConstantComplex p.top :=
    G.mapIso ni ≪≫ derivedRealConstantPullbackIso (TopCat.ofHom f)
  letI : CompactSpace p.top := pointPushPointCompact
  letI : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  have hf : IsProperMap f := f.continuous.isProperMap
  let u : ((M.duality X).obj B).obj ≅ N.obj⟦-q⟧ :=
    (localInclusion (L X)).mapIso
      (dualShiftObjIso (M.duality X) N q ≪≫ (shiftFunctor _ (-q)).mapIso nd) ≪≫
        ((localInclusion (L X)).commShiftIso (-q)).app N
  let eLeft : G.obj ((M.duality X).obj B).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf p.top) q).obj (realConstant p.top) :=
    G.mapIso u ≪≫ (G.commShiftIso (-q)).app N.obj ≪≫
      (shiftFunctor _ (-q)).mapIso beta ≪≫ shiftedConstantSingleIso p.top q
  let eSource : F.obj ((M.duality p).obj A).obj ≅ F.obj (realConstantComplex p.top) :=
    F.mapIso ((localInclusion (L p)).mapIso ((M.duality p).eta P).symm ≪≫ xi)
  let eTarget : B.obj ≅ (realConstantComplex X.top)⟦q⟧ :=
    ((localInclusion (L X)).commShiftIso q).app N ≪≫ (shiftFunctor _ q).mapIso ni
  exact (pointCohomologyHomLinearEquiv A.obj q).symm.trans
    ((Linear.homCongr ℝ eLeft.symm (Iso.refl A.obj)).trans
    ((properPullbackDualHomLinearEquiv M p X f hf A B).trans
      (Linear.homCongr ℝ eSource eTarget)))

/-- Point-dual cohomology is precisely Euclidean local cohomology in every integer degree. -/
def pointDualEuclideanCostalkLinearEquiv
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (z : (TestSpace.euclideanOpen (2 * j + 3) U).top) (q : ℤ) :
    sheafStalk TestSpace.point.top (cohomologySheaf TestSpace.point.top
      ((M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x)).obj q)
        ⟨0, rfl⟩ ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶
          (realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top)⟦q⟧) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let N : LocalCategory (L X) := (M.finiteConstants U).obj realLine
  let ni : N.obj ≅ realConstantComplex X.top := finiteRealIso M U
  exact pointDualCohomologyCostalkLinearEquiv M x xi X N ni
    (normalizedConstantDualIso M U N ni) z q

end

end Submission.Obl.hs304_local_point_ball_models
