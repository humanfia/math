-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/StalkCostalkLinear.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.StalkHom
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.StalkCostalk

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance stalkLinearDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance stalkLinearAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance stalkLinearLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance stalkLinearTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance stalkLinearPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The full dual of the actual dual-cohomology stalk is the actual costalk Hom module. -/
def localDualStalkCostalkLinearEquiv
    (x : TestCategory TestSpace.point.top)
    (xi : (testInclusion TestSpace.point.top).obj x ≅ realConstantComplex TestSpace.point.top)
    (xd : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧)
    (X : TestSpace) (A : LocalCategory (L X)) (r : ℤ) (z : X.top) :
    Module.Dual ℝ (sheafStalk X.top
      (cohomologySheaf X.top ((M.duality X).obj A).obj r) z) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ A.obj⟦(2 * j + 3 : ℤ) - r⟧) := by
  let p := TestSpace.point
  let d : ℤ := 2 * j + 3
  let P : LocalCategory (L p) := (coreToLocal (L p)).obj x
  let Q : LocalCategory (L p) := P⟦-r⟧
  let f : C(p.top, X.top) := ContinuousMap.const p.top z
  let F := derivedPush (TopCat.ofHom f)
  letI : CompactSpace p.top := pointPushPointCompact
  letI : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  have hf : IsProperMap f := f.continuous.isProperMap
  let u : Q.obj ≅ (realConstantComplex p.top)⟦-r⟧ :=
    ((localInclusion (L p)).commShiftIso (-r)).app P ≪≫
      (shiftFunctor _ (-r)).mapIso xi
  let v : ((M.duality p).obj Q).obj ≅ (realConstantComplex p.top)⟦r - d⟧ :=
    (localInclusion (L p)).mapIso
      (dualShiftObjIso (M.duality p) P (-r) ≪≫
        (shiftFunctor _ (-(-r))).mapIso xd ≪≫
        (shiftFunctorAdd' _ (-d) (-(-r)) (r - d) (by omega)).symm.app P) ≪≫
      ((localInclusion (L p)).commShiftIso (r - d)).app P ≪≫
        (shiftFunctor _ (r - d)).mapIso xi
  let eLeft : F.obj Q.obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) r).obj
        ((skyscraperSheafFunctor z).obj (ModuleCat.of ℝ ℝ)) :=
    F.mapIso u ≪≫ pointDerivedConstantSkyscraperIso X z r
  let eRight : F.obj ((M.duality p).obj Q).obj ≅
      (F.obj (realConstantComplex p.top))⟦r - d⟧ :=
    F.mapIso v ≪≫ (F.commShiftIso (r - d)).app (realConstantComplex p.top)
  let E := shiftEquiv' (Ambient X.top) (r - d) (d - r) (by omega)
  letI : E.functor.Additive := by
    change (shiftFunctor (Ambient X.top) (r - d)).Additive
    infer_instance
  letI : E.functor.Linear ℝ := by
    change (shiftFunctor (Ambient X.top) (r - d)).Linear ℝ
    let ι : Ambient X.top ⥤ DerivedCategory (RealSheaf X.top) := DerivedCategory.Plus.ι
    haveI : (shiftFunctor (Ambient X.top) (r - d) ⋙ ι).Linear ℝ :=
      Functor.linear_of_iso ℝ (ι.commShiftIso (r - d)).symm
    constructor
    intro U V g s
    apply ι.map_injective
    rw [ι.map_smul]
    exact (shiftFunctor (Ambient X.top) (r - d) ⋙ ι).map_smul s g
  exact (ModuleCat.homLinearEquiv (S := ℝ)).symm.trans
    ((cohomologyStalkHomLinearEquiv X.top ((M.duality X).obj A).obj r z).symm.trans
    ((Linear.homCongr ℝ (Iso.refl ((M.duality X).obj A).obj) eLeft.symm).trans
    ((properDualHomLinearEquiv M p X f hf Q A).trans
    ((Linear.homCongr ℝ eRight (Iso.refl A.obj)).trans
      (linearAdjunctionHomEquiv ℝ
        E.toAdjunction
        (F.obj (realConstantComplex p.top)) A.obj)))))

/-- A one-dimensional actual costalk identifies the dual-cohomology stalk with the real line. -/
def localDualStalkLineIsoOfCostalkLine
    (x : TestCategory TestSpace.point.top)
    (xi : (testInclusion TestSpace.point.top).obj x ≅ realConstantComplex TestSpace.point.top)
    (xd : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧)
    (X : TestSpace) (A : LocalCategory (L X)) (r : ℤ) (z : X.top)
    (e : ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstantComplex TestSpace.point.top) ⟶ A.obj⟦(2 * j + 3 : ℤ) - r⟧) ≃ₗ[ℝ] ℝ) :
    sheafStalk X.top (cohomologySheaf X.top ((M.duality X).obj A).obj r) z ≃ₗ[ℝ] ℝ :=
  vectorLineOfDualLine ((localDualStalkCostalkLinearEquiv M x xi xd X A r z).trans e)

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
