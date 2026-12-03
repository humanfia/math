-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304FiniteCoefficientForms.ReflectNeutral
import Submission.Lib.HS304FiniteCoefficientForms.ReindexLagrangian

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe v v' u u'

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasShift C' ℤ]
  [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
variable {D : Duality C} {E : Duality C'} (F : ExactDualityFunctor D E)
  [F.functor.Full] [F.functor.Faithful]

/-- A local lagrangian lifts when its object is isomorphic to the image of a
source object. No unstabilized global isometry is required. -/
theorem neutral_of_lagrangian_isomorphic_to_image (A : D.Form)
    (L : (F.mapForm A).Lagrangian) (M : C) (e : F.functor.obj M ≅ L.obj) :
    A.IsNeutral := by
  let L' := reindexLagrangian L e
  exact neutral_of_lagrangian_on_image F A M L'.inclusion L'.connecting
    L'.distinguished L'.selfdual

end
end Submission.Lib.HS304FiniteCoefficientForms
