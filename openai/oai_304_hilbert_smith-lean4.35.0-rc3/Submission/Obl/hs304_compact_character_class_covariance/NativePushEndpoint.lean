import Submission.Obl.hs304_compact_character_class_covariance.OpenFactorization
import Submission.Obl.hs304_compact_character_class_covariance.LocalModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance nativePushEndpointDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativePushEndpointTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

def nativePushRestrictionIso {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (V : Opens Y.top) :
    (T.push X Y g).functor ⋙ (testInclusion Y.top ⋙ restrictTo V) ≅
      testInclusion X.top ⋙ (derivedPush (TopCat.ofHom g) ⋙ restrictTo V) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (T.underlyingPush X Y g) (restrictTo V) ≪≫
      Functor.associator _ _ _

theorem nativePushRestrictionIso_hom {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (V : Opens Y.top) (A : TestCategory X.top) :
    (nativePushRestrictionIso T X Y g V).hom.app A =
      (restrictTo V).map ((T.underlyingPush X Y g).hom.app A) := by
  dsimp only [nativePushRestrictionIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Category.id_comp, Category.comp_id]

/-- An ambient pushed roof with the specified endpoint comparison is the
same equation for the literal native pushed arrows after open restriction. -/
theorem nativePush_endpoint_roof {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (V : Opens Y.top)
    {A M : TestCategory X.top} (s t : M ⟶ A) (B : TestCategory Y.top)
    (u : (T.push X Y g).functor.obj A ≅ B)
    (a : End ((restrictTo V).obj B.obj))
    (hs : IsIso ((derivedPush (TopCat.ofHom g) ⋙ restrictTo V).map s.hom))
    (ht : (derivedPush (TopCat.ofHom g) ⋙ restrictTo V).map t.hom ≫
        (restrictTo V).map
          ((((T.underlyingPush X Y g).app A).symm ≪≫ (testInclusion Y.top).mapIso u).hom) =
      ((derivedPush (TopCat.ofHom g) ⋙ restrictTo V).map s.hom ≫
        (restrictTo V).map
          ((((T.underlyingPush X Y g).app A).symm ≪≫ (testInclusion Y.top).mapIso u).hom)) ≫ a) :
    IsIso ((restrictTo V).map (((T.push X Y g).functor.map s ≫ u.hom).hom)) ∧
      (restrictTo V).map (((T.push X Y g).functor.map t ≫ u.hom).hom) =
        (restrictTo V).map (((T.push X Y g).functor.map s ≫ u.hom).hom) ≫ a := by
  let R := restrictTo V
  let F := (T.push X Y g).functor ⋙ (testInclusion Y.top ⋙ R)
  let G := testInclusion X.top ⋙ (derivedPush (TopCat.ofHom g) ⋙ R)
  let e : F ≅ G := nativePushRestrictionIso T X Y g V
  let v := ((T.underlyingPush X Y g).app A).symm ≪≫ (testInclusion Y.top).mapIso u
  let w := R.map ((testInclusion Y.top).map u.hom)
  have he : e.hom.app A ≫ R.map v.hom = w := by
    rw [nativePushRestrictionIso_hom T X Y g V A]
    change R.map ((T.underlyingPush X Y g).app A).hom ≫
      R.map (((T.underlyingPush X Y g).app A).inv ≫ (testInclusion Y.top).map u.hom) =
        R.map ((testInclusion Y.top).map u.hom)
    rw [← R.map_comp]
    apply congrArg R.map
    exact ((T.underlyingPush X Y g).app A).hom_inv_id_assoc _
  haveI : IsIso (F.map s) := (NatIso.isIso_map_iff e s).mpr hs
  have hF := LocalModel.transfer_endpoint_roof F G e s t (R.map v.hom) w a he ht
  constructor
  · change IsIso (R.map (((T.push X Y g).functor.map s).hom ≫ u.hom.hom))
    rw [R.map_comp]
    haveI : IsIso (R.map (((T.push X Y g).functor.map s).hom)) := inferInstanceAs (IsIso (F.map s))
    haveI : IsIso (R.map u.hom.hom) := by
      change IsIso (R.map ((testInclusion Y.top).map u.hom))
      infer_instance
    infer_instance
  · change R.map (((T.push X Y g).functor.map t).hom ≫ u.hom.hom) =
      R.map (((T.push X Y g).functor.map s).hom ≫ u.hom.hom) ≫ a
    rw [R.map_comp, R.map_comp]
    exact hF

end
end Submission.Obl.hs304_compact_character_class_covariance
