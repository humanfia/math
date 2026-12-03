import Submission.Obl.hs304_compact_character_class_covariance.SpectralTransport
import Submission.Obl.hs304_compact_character_class_covariance.NativeClassComparison
import Submission.Obl.hs304_compact_character_class_covariance.Intermediates

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B]

/-- The actual mapped Boolean family, transported by one specified pairing
isometry to a form with the desired native target object. -/
def transportedProjectors (D : Duality C) (D' : Duality B)
    (F : DualityFunctor D D') [F.functor.Additive]
    (A : D.Form) (A' : D'.Form)
    (c : (elementaryForm D' (F.mapForm A)).Isometry (elementaryForm D' A'))
    {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ) :
    Submission.Lib.HS304CategoricalForms.SpectralProjectors (elementaryForm D' A') Γ := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  letI : (elementaryDuality D').functor.Additive := D'.additive
  letI : (categoricalFunctor F).functor.Additive := inferInstanceAs F.functor.Additive
  exact SpectralTransport.transport c
    (SpectralTransport.mapProjectors (categoricalFunctor F) (categoricalForm A) P)

/-- Mapping a native projector class gives exactly the class of this
transported family, before any comparison with canonical projectors. -/
theorem nativeProjectorClass_map_transport (D : Duality C) (D' : Duality B)
    (F : DualityFunctor D D') [F.functor.Additive]
    (k : WittGroup D →+ WittGroup D')
    (hk : ∀ A : D.Form, k (wittClass D A) = wittClass D' (F.mapForm A))
    (A : D.Form) (A' : D'.Form)
    (c : (elementaryForm D' (F.mapForm A)).Isometry (elementaryForm D' A'))
    {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ)
    (E : Set Γ) :
    k (nativeProjectorClass D A P E) =
      nativeProjectorClass D' A' (transportedProjectors D D' F A A' c P) E := by
  apply nativeProjectorClass_map_compare D D' F k hk A A' P _ c E
  dsimp only [transportedProjectors, SpectralTransport.transport,
    SpectralTransport.mapProjectors, categoricalFunctor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

local instance mappedProjectionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance mappedProjectionTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- The given quotient-push comparison is an actual isometry between
the mapped quotient form and the quotient of the pushed native form. -/
def quotientPushFormIsometry {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (U : TopologicalSpace.Opens X.top) (V : TopologicalSpace.Opens Y.top)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (K : Intermediates.QuotientPush T X Y g U V Q R) (A : (T.duality X).Form) :
    (elementaryForm R.duality
      (K.exactFunctor.toDualityFunctor.mapForm (Q.projection.toDualityFunctor.mapForm A))).Isometry
        (elementaryForm R.duality
          (R.projection.toDualityFunctor.mapForm ((T.push X Y g).mapForm A))) := by
  let F := Q.projection.toDualityFunctor
  let H := K.exactFunctor.toDualityFunctor
  let G := T.push X Y g
  let P := R.projection.toDualityFunctor
  let c := (categoricalFunctor (F.comp H)).isometryOfNatIso (categoricalFunctor (G.comp P))
    K.comparison.iso K.comparison.coherent (categoricalForm A)
  let a := (categoricalFunctor F).compositionFormIsometry (categoricalFunctor H) (categoricalForm A)
  let b := (categoricalFunctor G).compositionFormIsometry (categoricalFunctor P) (categoricalForm A)
  exact Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
      (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ a) c) b

/-- The form isometry has precisely the underlying quotient-push comparison. -/
theorem quotientPushFormIsometry_hom {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (U : TopologicalSpace.Opens X.top) (V : TopologicalSpace.Opens Y.top)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (K : Intermediates.QuotientPush T X Y g U V Q R) (A : (T.duality X).Form) :
    (quotientPushFormIsometry T X Y g U V Q R K A).iso.hom = K.comparison.iso.hom.app A.obj := by
  dsimp only [quotientPushFormIsometry,
    Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans,
    Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.isometryOfNatIso,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.compositionFormIsometry,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.mapForm,
    Submission.Lib.HS304CategoricalForms.DualityFunctor.comp,
    categoricalFunctor, categoricalForm]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
  erw [Category.id_comp, Category.comp_id]
  rfl

end
end Submission.Obl.hs304_compact_character_class_covariance
