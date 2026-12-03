import Submission.Obl.hs304_regular_ball_global_form_normalization.HyperbolicSplitting
import Submission.Obl.hs304_regular_ball_global_form_normalization.OrthogonalSplitting

/-! The finite graded pairing reduces to one hyperbolic and one middle form. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C} {X Y Z : C}

/-- An orthogonal middle summand and complementary isotropic outside
summands give a hyperbolic-plus-middle normal form with actual pairings. -/
def threePartHyperbolicIsometry (a : (X ⊞ Y) ⊞ Z ≅ D.obj ((X ⊞ Y) ⊞ Z))
    (ha : a.hom = (D.eta ((X ⊞ Y) ⊞ Z)).hom ≫ D.map a.hom)
    (hNZ : biprod.inl ≫ a.hom ≫ D.map biprod.inr = 0)
    (hZN : biprod.inr ≫ a.hom ≫ D.map biprod.inl = 0)
    (hXX : (biprod.inl ≫ biprod.inl : X ⟶ (X ⊞ Y) ⊞ Z) ≫ a.hom ≫
      D.map (biprod.inl ≫ biprod.inl) = 0)
    (hYY : (biprod.inr ≫ biprod.inl : Y ⟶ (X ⊞ Y) ⊞ Z) ≫ a.hom ≫
      D.map (biprod.inr ≫ biprod.inl) = 0) :
    (show D.Form from {obj := (X ⊞ Y) ⊞ Z, pairing := a, symmetric := ha}).Isometry
      (Form.orthSum (Form.hyperbolic D X) (orthogonalSecondForm a ha hNZ hZN)) := by
  let B := orthogonalFirstForm a ha hNZ hZN
  have hXX' : biprod.inl ≫ B.pairing.hom ≫ D.map biprod.inl = 0 := by
    change biprod.inl ≫ (biprod.inl ≫ a.hom ≫ D.map biprod.inl) ≫ D.map biprod.inl = 0
    simpa only [Duality.map_comp, Category.assoc] using hXX
  have hYY' : biprod.inr ≫ B.pairing.hom ≫ D.map biprod.inr = 0 := by
    change biprod.inr ≫ (biprod.inl ≫ a.hom ≫ D.map biprod.inl) ≫ D.map biprod.inr = 0
    simpa only [Duality.map_comp, Category.assoc] using hYY
  exact Form.Isometry.trans (orthogonalBiprodIsometry a ha hNZ hZN)
    (Form.Isometry.sum (offDiagonalHyperbolicIsometry B.pairing B.symmetric hXX' hYY')
      (Form.Isometry.refl _))

/-- The normal form can be used from any specified splitting of the actual
underlying object. Its middle form has exactly the specified middle object. -/
theorem exists_hyperbolic_middle (A : D.Form) (e : (X ⊞ Y) ⊞ Z ≅ A.obj)
    (hNZ : biprod.inl ≫ (Form.transport A e).pairing.hom ≫ D.map biprod.inr = 0)
    (hZN : biprod.inr ≫ (Form.transport A e).pairing.hom ≫ D.map biprod.inl = 0)
    (hXX : (biprod.inl ≫ biprod.inl : X ⟶ (X ⊞ Y) ⊞ Z) ≫
      (Form.transport A e).pairing.hom ≫ D.map (biprod.inl ≫ biprod.inl) = 0)
    (hYY : (biprod.inr ≫ biprod.inl : Y ⟶ (X ⊞ Y) ⊞ Z) ≫
      (Form.transport A e).pairing.hom ≫ D.map (biprod.inr ≫ biprod.inl) = 0) :
    ∃ B : D.Form, B.obj = Z ∧ Nonempty (A.Isometry (Form.orthSum (Form.hyperbolic D X) B)) := by
  let A' := Form.transport A e
  refine ⟨orthogonalSecondForm A'.pairing A'.symmetric hNZ hZN, rfl, ⟨?_⟩⟩
  exact Form.Isometry.trans (Form.Isometry.symm (Form.transportIsometry A e))
    (threePartHyperbolicIsometry A'.pairing A'.symmetric hNZ hZN hXX hYY)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
