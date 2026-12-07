-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Submission.Lib.HS304CategoricalForms.FullSubcategoryCoproducts
import Submission.Lib.HS304CategoricalForms.CoproductOrthogonality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Apply the actual coproduct-resolvent argument inside the full reflexive
subcategory. The ambient evaluation need not be invertible on other objects. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits
open scoped Submission.Lib.HS304CategoricalForms.Biduality

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Biduality C} [D.functor.Additive]

namespace Biduality.Form

variable (A : D.Form)

/-- The ambient cofan and all its morphisms lift to the actual reflexive
category; the real orthogonality calculation then descends by fullness. -/
theorem selfAdjoint_of_unitary_coproduct {ι : Type w} {F : ι → C}
    (c : Cofan F) (hc : IsColimit c)
    (hF : ∀ a, D.reflexive (F a)) (hpt : D.reflexive c.pt)
    (i : c.pt ⟶ A.obj) (r : A.obj ⟶ c.pt)
    {Y : C} (hY : D.reflexive Y) (j : Y ⟶ A.obj) (s : A.obj ⟶ Y)
    (hcomplement : 𝟙 A.obj - r ≫ i = s ≫ j)
    (T : A.obj ≅ A.obj) (M : ι → (A.obj ≅ A.obj))
    (hT : T.hom ≫ A.pairing.hom ≫ D.map T.hom = A.pairing.hom)
    (hM : ∀ a, (M a).hom ≫ A.pairing.hom ≫ D.map (M a).hom = A.pairing.hom)
    (hi : ∀ a, (c.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0)
    (R : ι → (Y ≅ Y))
    (hj : ∀ a, j ≫ (T.inv - (M a).inv) = (R a).hom ≫ j) :
    (r ≫ i) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (r ≫ i) := by
  have : D.onReflexive.functor.Additive := by
    change D.reflexiveFunctor.Additive
    infer_instance
  let E : ι → D.reflexive.FullSubcategory := fun a => ⟨F a, hF a⟩
  let c' := FullSubcategoryCoproduct.lift D.reflexive E c hpt
  let hc' : IsColimit c' := FullSubcategoryCoproduct.isColimit D.reflexive E c hpt hc
  let i' : c'.pt ⟶ A.toReflexiveForm.obj := ObjectProperty.homMk i
  let r' : A.toReflexiveForm.obj ⟶ c'.pt := ObjectProperty.homMk r
  let Y' : D.reflexive.FullSubcategory := ⟨Y, hY⟩
  let j' : Y' ⟶ A.toReflexiveForm.obj := ObjectProperty.homMk j
  let s' : A.toReflexiveForm.obj ⟶ Y' := ObjectProperty.homMk s
  let T' : A.toReflexiveForm.Isometry A.toReflexiveForm :=
    ⟨ObjectProperty.isoMk D.reflexive T, by
      apply D.reflexive.ι.map_injective
      exact hT⟩
  let M' (a : ι) : A.toReflexiveForm.Isometry A.toReflexiveForm :=
    ⟨ObjectProperty.isoMk D.reflexive (M a), by
      apply D.reflexive.ι.map_injective
      exact hM a⟩
  let R' (a : ι) : Y' ≅ Y' := ObjectProperty.isoMk D.reflexive (R a)
  have hcomp : 𝟙 A.toReflexiveForm.obj - r' ≫ i' = s' ≫ j' := by
    apply D.reflexive.ι.map_injective
    exact hcomplement
  have hi' (a : ι) : (c'.inj a ≫ i') ≫ (T'.iso.hom - (M' a).iso.hom) = 0 := by
    apply D.reflexive.ι.map_injective
    exact hi a
  have hj' (a : ι) : j' ≫ (T'.iso.inv - (M' a).iso.inv) = (R' a).hom ≫ j' := by
    apply D.reflexive.ι.map_injective
    exact hj a
  have h := A.toReflexiveForm.selfAdjoint_of_unitary_coproduct c' hc' i' r' j' s'
    hcomp T' M' hi' R' hj'
  exact congrArg (fun z => z.hom) h

end Biduality.Form
end Submission.Lib.HS304CategoricalForms
