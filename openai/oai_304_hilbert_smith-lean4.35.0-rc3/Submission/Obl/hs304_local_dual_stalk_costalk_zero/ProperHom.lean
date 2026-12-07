-- Adapted from: here:o181, session x0659, commit e2ea532.
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.DualityHom
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

set_option autoImplicit false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance properHomDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance properHomTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance properHomAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- Local objects have exactly the actual ambient derived morphisms. -/
def localHomAmbientEquiv {X : TestSpace} {L : LocalCategoryData X}
    (A B : LocalCategory L) : (A ⟶ B) ≃ (A.obj ⟶ B.obj) where
  toFun f := f.hom
  invFun f := ObjectProperty.homMk f
  left_inv _ := rfl
  right_inv _ := rfl

/-- The fully faithful local inclusion also identifies the actual real Hom modules. -/
def localHomAmbientLinearEquiv {X : TestSpace} {L : LocalCategoryData X}
    (A B : LocalCategory L) : (A ⟶ B) ≃ₗ[ℝ] (A.obj ⟶ B.obj) where
  toEquiv := localHomAmbientEquiv A B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Proper duality turns a Hom into a proper image into the reversed Hom from its dual. -/
def properDualHomEquiv (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) (B : LocalCategory (L Y)) :
    (((M.duality Y).obj B).obj ⟶ (derivedPush (TopCat.ofHom f)).obj A.obj) ≃
      ((derivedPush (TopCat.ofHom f)).obj ((M.duality X).obj A).obj ⟶ B.obj) := by
  let F := M.proper X Y f hf
  let u := (M.properUnderlying X Y f hf).app A
  let v := (M.properUnderlying X Y f hf).app ((M.duality X).obj A)
  exact (Iso.homCongr (Iso.refl _) u.symm).trans
    ((localHomAmbientEquiv ((M.duality Y).obj B) (F.functor.obj A)).symm.trans
    ((dualHomEquiv (M.duality Y) ((M.duality Y).obj B) (F.functor.obj A)).trans
    ((Iso.homCongr (F.toDualityFunctor.compare A).symm ((M.duality Y).eta B).symm).trans
    ((localHomAmbientEquiv (F.functor.obj ((M.duality X).obj A)) B).trans
      (Iso.homCongr v (Iso.refl _))))))

/-- Proper Hom reversal is an isomorphism of real vector spaces. -/
def properDualHomLinearEquiv (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) (B : LocalCategory (L Y)) :
    (((M.duality Y).obj B).obj ⟶ (derivedPush (TopCat.ofHom f)).obj A.obj) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom f)).obj ((M.duality X).obj A).obj ⟶ B.obj) := by
  let F := M.proper X Y f hf
  let u := (M.properUnderlying X Y f hf).app A
  let v := (M.properUnderlying X Y f hf).app ((M.duality X).obj A)
  exact (Linear.homCongr ℝ (Iso.refl _) u.symm).trans
    ((localHomAmbientLinearEquiv ((M.duality Y).obj B) (F.functor.obj A)).symm.trans
    ((dualHomLinearEquiv ℝ (M.duality Y) (M.linear Y)
      ((M.duality Y).obj B) (F.functor.obj A)).trans
    ((Linear.homCongr ℝ (F.toDualityFunctor.compare A).symm
      ((M.duality Y).eta B).symm).trans
    ((localHomAmbientLinearEquiv (F.functor.obj ((M.duality X).obj A)) B).trans
      (Linear.homCongr ℝ v (Iso.refl _))))))

/-- The comparison with actual inverse image is the bridge to stalks at a closed point. -/
def properPullbackDualHomEquiv (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A : LocalCategory (L X)) (B : LocalCategory (L Y)) :
    ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) (TopCat.ofHom f)).obj
        ((M.duality Y).obj B).obj ⟶ A.obj) ≃
      ((derivedPush (TopCat.ofHom f)).obj ((M.duality X).obj A).obj ⟶ B.obj) :=
  ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (R := ℝ) (TopCat.ofHom f)).homEquiv _ _).trans
      (properDualHomEquiv M X Y f hf A B)

end

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
