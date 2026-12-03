-- Adapted from: here:o181, session x0659, commit e2ea532.
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ProperHom
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.StalkDetection
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance stalkCostalkDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance stalkCostalkLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance stalkCostalkTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance stalkCostalkPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Normalized point duality identifies actual dual stalks with actual local-cohomology Hom sets. -/
theorem local_dual_stalk_costalk_zero_aux
    (x : TestCategory TestSpace.point.top)
    (xi : (testInclusion TestSpace.point.top).obj x ≅ realConstantComplex TestSpace.point.top)
    (xd : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧)
    (X : TestSpace) (A : LocalCategory (L X)) (r : ℤ) (z : X.top) :
    IsZero (sheafStalk X.top (cohomologySheaf X.top ((M.duality X).obj A).obj r) z) ↔
      Subsingleton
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
  let e := (Iso.homCongr (Iso.refl ((M.duality X).obj A).obj) eLeft.symm).trans
    ((properDualHomEquiv M p X f hf Q A).trans
    ((Iso.homCongr eRight (Iso.refl A.obj)).trans
      ((shiftEquiv' (Ambient X.top) (r - d) (d - r) (by omega)).toAdjunction.homEquiv
        (F.obj (realConstantComplex p.top)) A.obj)))
  rw [cohomology_stalk_zero_iff_hom_skyscraper_subsingleton]
  constructor
  · intro h
    exact ⟨fun f g => e.symm.injective (h.elim _ _)⟩
  · intro h
    exact ⟨fun f g => e.injective (h.elim _ _)⟩

end

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
