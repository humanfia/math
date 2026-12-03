-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304FiniteCoefficientForms.ReflectForm
import Submission.Lib.HS304CompactSourceFunctors.PositiveLine
import Submission.Lib.HS304FiniteConstantForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304FiniteConstantForms

noncomputable section

local instance finiteReflectionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteReflectionTriangulated {X : TestSpace} (A : LocalCategoryData X) :
    A.objects.IsTriangulated := A.triangulated

/-- Once finite constants are fully faithful, a local form on a finite
constant object comes from its actual finite symmetric coefficient pairing. -/
theorem finiteConstantForm_reflect {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    [(M.finiteConstants U).Full] [(M.finiteConstants U).Faithful]
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (V : FGModuleCat.{0} ℝ) (e : (M.finiteConstants U).obj V ≅ A.obj) :
    ∃ (b : V ≅ finiteVectorDual.obj (op V))
      (hb : b.hom = (finiteVectorBidual.app V).hom ≫ finiteVectorDual.map b.hom.op),
      Nonempty ((finiteConstantForm M U V b hb).Isometry A) := by
  letI : (localCoefficientFunctor M U).functor.Full := ‹(M.finiteConstants U).Full›
  letI : (localCoefficientFunctor M U).functor.Faithful := ‹(M.finiteConstants U).Faithful›
  let A₀ : (localCoefficientDuality M U).Form :=
    { obj := A.obj, pairing := A.pairing, symmetric := A.symmetric }
  let B := reflectedCoefficientForm (localCoefficientFunctor M U) V
    (pullbackCoefficientForm A₀ e).pairing (pullbackCoefficientForm A₀ e).symmetric
  let f := reflectedCoefficientFormIsometry (localCoefficientFunctor M U) V A₀ e
  refine ⟨B.pairing, B.symmetric, ⟨?_⟩⟩
  exact { iso := f.iso, preserves := f.preserves }

end
end Submission.Lib.HS304FiniteCoefficientForms
