import Submission.Obl.hs304_compact_character_class_covariance.GlobalModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance globalCompositionPinDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance globalCompositionPinTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

theorem nativeCompositionAmbientIso_hom_formula {j : ℕ} (T : Geometry j)
    (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)) (A : TestCategory X.top) :
    (nativeCompositionAmbientIso T X Y Z f g).hom.app A =
      (T.underlyingPush Y Z g).hom.app ((T.push X Y f).functor.obj A) ≫
        (derivedPush (TopCat.ofHom g)).map ((T.underlyingPush X Y f).hom.app A) ≫
          (derivedPushforwardCompIso ℝ (TopCat.ofHom f) (TopCat.ofHom g)).inv.app A.obj ≫
            (T.underlyingPush X Z (g.comp f)).inv.app A := by
  dsimp only [nativeCompositionAmbientIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rfl

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  [IsIso (planeCoefficientMap T)]

/-- The coefficient-plane comparison cancels from canonical total
postcomposition by the naturality of the actual derived composition iso. -/
theorem globalTotalPushIso_reduced (X Y : TestSpace) (t : C(C.Orbit, X.top))
    (g : C(X.top, Y.top)) :
    globalTotalPushIso T C X Y t g =
      (derivedPush (TopCat.ofHom g)).mapIso
        ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) X (C.testMap X t)).app (spherePlane T).obj) ≪≫
      (derivedPushforwardCompIso ℝ (TopCat.ofHom (C.testMap X t)) (TopCat.ofHom g)).symm.app
        ((testInclusion (TestSpace.sphere (2 * j + 3)).top).obj (spherePlane T).obj) ≪≫
      ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) Y
        (C.testMap Y (g.comp t))).app (spherePlane T).obj).symm := by
  let F := derivedPush (TopCat.ofHom (C.testMap X t))
  let G := derivedPush (TopCat.ofHom g)
  let H := derivedPush (TopCat.ofHom (C.testMap Y (g.comp t)))
  let α : F ⋙ G ≅ H := (derivedPushforwardCompIso ℝ
    (TopCat.ofHom (C.testMap X t)) (TopCat.ofHom g)).symm
  let a := asIso (planeCoefficientMap T)
  let x := G.mapIso ((T.underlyingPush (TestSpace.sphere (2 * j + 3)) X
    (C.testMap X t)).app (spherePlane T).obj)
  let y := (T.underlyingPush (TestSpace.sphere (2 * j + 3)) Y
    (C.testMap Y (g.comp t))).app (spherePlane T).obj
  have hx : G.mapIso (globalTotalAmbientIso T C X t) = x ≪≫ (F ⋙ G).mapIso a := by
    change G.mapIso (_ ≪≫ F.mapIso a) = _
    rw [G.mapIso_trans]
    rfl
  change G.mapIso (globalTotalAmbientIso T C X t) ≪≫ α.app _ ≪≫
    (y ≪≫ H.mapIso a).symm = x ≪≫ α.app _ ≪≫ y.symm
  rw [hx]
  exact LocalModel.presentation_naturality (F ⋙ G) H α a x y

/-- The globally canonical model comparison is the full-inclusion image
of the canonical native comparison, with the specified push presentation. -/
theorem globalTotalPushIso_native (X Y : TestSpace) (t : C(C.Orbit, X.top))
    (g : C(X.top, Y.top)) :
    globalTotalPushIso T C X Y t g =
      ((T.underlyingPush X Y g).app (totalForm T C X t).obj).symm ≪≫
        (testInclusion Y.top).mapIso
          ((nativeCompositionIso T (TestSpace.sphere (2 * j + 3)) X Y
            (C.testMap X t) g).app (spherePlane T).obj) := by
  apply Iso.ext
  have h := congrArg Iso.hom (globalTotalPushIso_reduced T C X Y t g)
  refine h.trans ?_
  change _ = (T.underlyingPush X Y g).inv.app (totalForm T C X t).obj ≫
    (testInclusion Y.top).map
      ((nativeCompositionIso T (TestSpace.sphere (2 * j + 3)) X Y (C.testMap X t) g).hom.app
        (spherePlane T).obj)
  rw [nativeCompositionIso_hom T (TestSpace.sphere (2 * j + 3)) X Y
    (C.testMap X t) g (spherePlane T).obj]
  rw [nativeCompositionAmbientIso_hom_formula T (TestSpace.sphere (2 * j + 3)) X Y
    (C.testMap X t) g (spherePlane T).obj]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  rfl

end
end Submission.Obl.hs304_compact_character_class_covariance
