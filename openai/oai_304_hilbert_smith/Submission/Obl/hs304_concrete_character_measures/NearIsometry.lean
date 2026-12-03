-- Extends the native germ-isometry proof of this LOT tree, o166/x0614,
-- e93eb20, NativeSystem.lean, using equality only near the closed complement.
import Submission.Obl.hs304_concrete_character_measures.NativeSystem

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance nearIsometryDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance nearIsometryTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance nearIsometryLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) {X : TestSpace} {U : Opens X.top} {b : X.top}

/-- A roof represents every morphism with the same germ near the closed complement. -/
theorem IsGerm.of_agreeNear {A B : TestCategory X.top}
    {f g : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B}
    {q : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B}
    (h : IsGerm T X U b f q) (hfg : AgreeNear T X U b f g) :
    IsGerm T X U b g q := by
  obtain ⟨M, s, t, hs, hq, hf⟩ := h
  exact ⟨M, s, t, hs, hq,
    (AgreeNear.comp_left ((coreRestriction T X b).map s) hfg.symm).trans hf⟩

local instance nearIsometrySupport : (supportIn T X U).IsTriangulated :=
  supportIn_isTriangulated T X U

/-- Local preservation near the closed complement already gives exact
preservation of the quotient pairing. -/
theorem germHom_preserves_of_agreeNear
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T) (hb : b ∈ U)
    (A : (T.duality X).Form)
    (u : (restrictedForm T X b A).obj ⟶ (restrictedForm T X b A).obj)
    (hnear : AgreeNear T X U b
      (u ≫ (restrictedForm T X b A).pairing.hom ≫
        (T.localTheory.duality (puncture X b)).map u)
      (restrictedForm T X b A).pairing.hom) :
    germHom T U hG hb A.obj A.obj u ≫
        ((nativeProjection T X U).toDualityFunctor.mapForm A).pairing.hom ≫
        (nativeDuality T X U).map (germHom T U hG hb A.obj A.obj u) =
      ((nativeProjection T X U).toDualityFunctor.mapForm A).pairing.hom := by
  let c := (punctureFunctor T X b).compare A.obj
  have h0 : AgreeNear T X U b
      (u ≫ ((coreRestriction T X b).map A.pairing.hom ≫ c.hom) ≫
        (T.localTheory.duality (puncture X b)).map u)
      ((coreRestriction T X b).map A.pairing.hom ≫ c.hom) := by
    simpa only [restrictedForm_pairing_hom, c] using hnear
  have he' : AgreeNear T X U b
      (u ≫ (coreRestriction T X b).map A.pairing.hom ≫
        (c.hom ≫ (T.localTheory.duality (puncture X b)).map u ≫ c.inv))
      ((coreRestriction T X b).map A.pairing.hom) := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      h0.comp_right c.inv
  have h1 := (germHom_isGerm hG hb u).comp hb
    ((IsGerm.map (T := T) hb A.pairing.hom).comp hb ((germHom_isGerm hG hb u).dual hb))
  have h2 := IsGerm.of_agreeNear T h1 he'
  have key := IsGerm.unique hG hb h2 (IsGerm.map (T := T) hb A.pairing.hom)
  have key' := congrArg (· ≫ ((nativeProjection T X U).compare A.obj).hom) key
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at key'
  simpa only [DualityFunctor.mapForm, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc] using key'

/-- A native coefficient isomorphism which preserves the pairing only near
`X \ U` induces an actual isometry of the canonical quotient form. -/
def germIsometryOfAgreeNear
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T) (hb : b ∈ U)
    (A : (T.duality X).Form)
    (u : (restrictedForm T X b A).obj ≅ (restrictedForm T X b A).obj)
    (hnear : AgreeNear T X U b
      (u.hom ≫ (restrictedForm T X b A).pairing.hom ≫
        (T.localTheory.duality (puncture X b)).map u.hom)
      (restrictedForm T X b A).pairing.hom) :
    (elementaryForm (nativeDuality T X U)
      ((nativeProjection T X U).toDualityFunctor.mapForm A)).Isometry
      (elementaryForm (nativeDuality T X U)
        ((nativeProjection T X U).toDualityFunctor.mapForm A)) where
  iso :=
    { hom := germHom T U hG hb A.obj A.obj u.hom
      inv := germHom T U hG hb A.obj A.obj u.inv
      hom_inv_id := germHom_comp_eq_id T hG b hb A.obj u.hom u.inv u.hom_inv_id
      inv_hom_id := germHom_comp_eq_id T hG b hb A.obj u.inv u.hom u.inv_hom_id }
  preserves := germHom_preserves_of_agreeNear T hG hb A u.hom hnear

end
end Submission.Obl.hs304_concrete_character_measures
