-- Adapted from: here:o208
-- Session x0748, commit d72a096; original proof developed in this LOT tree.
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Opposite

set_option autoImplicit false

namespace Submission.Lib.HS304FiniteLineExtension

open CategoryTheory Opposite

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

def oppositeHomAddEquiv (X Y : Cᵒᵖ) : (X ⟶ Y) ≃+ (Y.unop ⟶ X.unop) where
  toFun f := f.unop
  invFun f := f.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Scalars on opposite morphisms are the scalars on their actual underlying maps. -/
@[instance_reducible] def oppositeLinear (R : Type*) [Ring R] [Linear R C] : Linear R Cᵒᵖ where
  homModule X Y := (oppositeHomAddEquiv X Y).module R
  smul_comp X Y Z r f g := by
    apply Quiver.Hom.unop_inj
    exact Linear.comp_smul _ _ _ g.unop r f.unop
  comp_smul X Y Z f r g := by
    apply Quiver.Hom.unop_inj
    exact Linear.smul_comp _ _ _ r g.unop f.unop

end Submission.Lib.HS304FiniteLineExtension
