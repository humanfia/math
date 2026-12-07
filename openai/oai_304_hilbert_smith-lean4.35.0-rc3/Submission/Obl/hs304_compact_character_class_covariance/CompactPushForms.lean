import Submission.Obl.hs304_compact_character_class_covariance.MappedProjectors
import Submission.Obl.hs304_compact_character_class_covariance.NativeComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance compactPushFormDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance compactPushFormTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- The supplied coherent composition comparison gives an actual isometry
from the iterated native push to the native composite push. -/
def nativePushCompositionFormIsometry {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (v : DualityFunctor.CompositionComparison (T.push X Y f) (T.push Y Z g)
      (T.push X Z (g.comp f))) (A : (T.duality X).Form) :
    (((T.push Y Z g).mapForm ((T.push X Y f).mapForm A))).Isometry
      ((T.push X Z (g.comp f)).mapForm A) := by
  let F := T.push X Y f
  let G := T.push Y Z g
  let H := T.push X Z (g.comp f)
  let a := (categoricalFunctor F).compositionFormIsometry (categoricalFunctor G) (categoricalForm A)
  let b := (categoricalFunctor (F.comp G)).isometryOfNatIso (categoricalFunctor H)
    v.iso v.coherent (categoricalForm A)
  let c := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ a) b
  exact ⟨c.iso, c.preserves⟩

theorem nativePushCompositionFormIsometry_iso {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (v : DualityFunctor.CompositionComparison (T.push X Y f) (T.push Y Z g)
      (T.push X Z (g.comp f))) (A : (T.duality X).Form) :
    (nativePushCompositionFormIsometry T X Y Z f g v A).iso = v.iso.app A.obj := by
  apply Iso.ext
  dsimp only [nativePushCompositionFormIsometry,
    Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans,
    Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.isometryOfNatIso,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.compositionFormIsometry,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.mapForm,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.comp,
    categoricalFunctor, categoricalForm]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv]
  erw [Category.id_comp]

/-- Compose the quotient-push comparison with a specified compatible global
push-composition comparison. This isometry determines the transported family. -/
def compositeQuotientFormIsometry {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (U : TopologicalSpace.Opens Y.top) (V : TopologicalSpace.Opens Z.top)
    (Q : LocalizedTheory T Y U) (R : LocalizedTheory T Z V)
    [hsQ : (supportIn T Y U).IsTriangulated] [hsR : (supportIn T Z V).IsTriangulated]
    (K : Intermediates.QuotientPush T Y Z g U V Q R)
    (v : DualityFunctor.CompositionComparison (T.push X Y f) (T.push Y Z g)
      (T.push X Z (g.comp f))) (A : (T.duality X).Form) :
    (elementaryForm R.duality (K.exactFunctor.toDualityFunctor.mapForm
      (Q.projection.toDualityFunctor.mapForm ((T.push X Y f).mapForm A)))).Isometry
      (elementaryForm R.duality
        (R.projection.toDualityFunctor.mapForm ((T.push X Z (g.comp f)).mapForm A))) := by
  let a := quotientPushFormIsometry T Y Z g U V Q R K ((T.push X Y f).mapForm A)
  let u := nativePushCompositionFormIsometry T X Y Z f g v A
  let u' : (categoricalForm ((T.push Y Z g).mapForm ((T.push X Y f).mapForm A))).Isometry
      (categoricalForm ((T.push X Z (g.comp f)).mapForm A)) := ⟨u.iso, u.preserves⟩
  let b := (categoricalFunctor R.projection.toDualityFunctor).mapIsometry u'
  exact Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ a
    ⟨b.iso, b.preserves⟩

theorem compositeQuotientFormIsometry_hom {j : ℕ} (T : Geometry j) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (U : TopologicalSpace.Opens Y.top) (V : TopologicalSpace.Opens Z.top)
    (Q : LocalizedTheory T Y U) (R : LocalizedTheory T Z V)
    [hsQ : (supportIn T Y U).IsTriangulated] [hsR : (supportIn T Z V).IsTriangulated]
    (K : Intermediates.QuotientPush T Y Z g U V Q R)
    (v : DualityFunctor.CompositionComparison (T.push X Y f) (T.push Y Z g)
      (T.push X Z (g.comp f))) (A : (T.duality X).Form) :
    (compositeQuotientFormIsometry T X Y Z f g U V Q R K v A).iso.hom =
      (K.comparison.iso.app ((T.push X Y f).functor.obj A.obj)).hom ≫
        R.projection.functor.map (v.iso.app A.obj).hom := by
  change (quotientPushFormIsometry T Y Z g U V Q R K ((T.push X Y f).mapForm A)).iso.hom ≫
    R.projection.functor.map (nativePushCompositionFormIsometry T X Y Z f g v A).iso.hom = _
  rw [quotientPushFormIsometry_hom T Y Z g U V Q R K ((T.push X Y f).mapForm A)]
  have hv := congrArg Iso.hom (nativePushCompositionFormIsometry_iso T X Y Z f g v A)
  rw [hv]
  rfl

end
end Submission.Obl.hs304_compact_character_class_covariance
