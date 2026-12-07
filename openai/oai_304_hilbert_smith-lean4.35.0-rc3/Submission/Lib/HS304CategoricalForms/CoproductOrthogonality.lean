-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.CategoricalOrthogonality
import Mathlib.CategoryTheory.Limits.Shapes.Products

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Assembling the categorical resolvent argument by an actual coproduct.
The coproduct is part of the hypotheses as an IsColimit witness; no preservation
of infinite coproducts by a derived functor is assumed without proof. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Duality C} [D.functor.Additive]

namespace Duality.Form

variable (A : D.Form)

omit [D.functor.Additive] in
/-- Vanishing on the actual coprojections implies vanishing of the cross pairing. -/
theorem cross_zero_of_coproduct {ι : Type w} {F : ι → C} (c : Cofan F) (hc : IsColimit c)
    (i : c.pt ⟶ A.obj) {Y : C} (j : Y ⟶ A.obj)
    (h : ∀ a : ι, (c.inj a ≫ i) ≫ A.pairing.hom ≫ D.map j = 0) :
    i ≫ A.pairing.hom ≫ D.map j = 0 := by
  apply hc.hom_ext
  rintro ⟨a⟩
  change c.inj a ≫ (i ≫ A.pairing.hom ≫ D.map j) = c.inj a ≫ 0
  rw [comp_zero]
  simpa only [Category.assoc] using h a

/-- Single-character resolvents imply orthogonality of the whole character
subsum when its genuine coproduct comparison is available. -/
theorem cross_zero_of_unitary_coproduct {ι : Type w} {F : ι → C}
    (c : Cofan F) (hc : IsColimit c) (i : c.pt ⟶ A.obj) {Y : C} (j : Y ⟶ A.obj)
    (T : A.Isometry A) (M : ι → A.Isometry A)
    (hi : ∀ a : ι, (c.inj a ≫ i) ≫ (T.iso.hom - (M a).iso.hom) = 0)
    (R : ι → (Y ≅ Y))
    (hj : ∀ a : ι, j ≫ (T.iso.inv - (M a).iso.inv) = (R a).hom ≫ j) :
    i ≫ A.pairing.hom ≫ D.map j = 0 :=
  A.cross_zero_of_coproduct c hc i j (fun a =>
    A.cross_zero_of_unitary_resolvent _ j T (M a) (hi a) (R a) (hj a))

/-- Orthogonal complementary summands give a self-adjoint projector.
The conclusion only uses the resulting endomorphism; it does not choose an
image object in a later quotient category. -/
theorem selfAdjoint_of_split_orthogonal {B E : C}
    (i : B ⟶ A.obj) (r : A.obj ⟶ B) (j : E ⟶ A.obj) (s : A.obj ⟶ E)
    (hcomplement : 𝟙 A.obj - r ≫ i = s ≫ j)
    (hcross : i ≫ A.pairing.hom ≫ D.map j = 0) : A.SelfAdjoint (r ≫ i) := by
  apply A.selfAdjoint_of_cross_zero
  calc
    _ = r ≫ (i ≫ A.pairing.hom ≫ D.map j) ≫ D.map s := by
      rw [hcomplement, D.map_comp]
      simp only [Category.assoc]
    _ = 0 := by rw [hcross]; simp only [zero_comp, comp_zero]

/-- The full categorical assembly of real orthogonality, once the actual
coproduct and geometric isometries have been supplied. -/
theorem selfAdjoint_of_unitary_coproduct {ι : Type w} {F : ι → C}
    (c : Cofan F) (hc : IsColimit c) (i : c.pt ⟶ A.obj) (r : A.obj ⟶ c.pt)
    {Y : C} (j : Y ⟶ A.obj) (s : A.obj ⟶ Y)
    (hcomplement : 𝟙 A.obj - r ≫ i = s ≫ j)
    (T : A.Isometry A) (M : ι → A.Isometry A)
    (hi : ∀ a : ι, (c.inj a ≫ i) ≫ (T.iso.hom - (M a).iso.hom) = 0)
    (R : ι → (Y ≅ Y))
    (hj : ∀ a : ι, j ≫ (T.iso.inv - (M a).iso.inv) = (R a).hom ≫ j) :
    A.SelfAdjoint (r ≫ i) :=
  A.selfAdjoint_of_split_orthogonal i r j s hcomplement
    (A.cross_zero_of_unitary_coproduct c hc i j T M hi R hj)

end Duality.Form
end Submission.Lib.HS304CategoricalForms
