import Submission.Obl.hs304_witt_zero_stably_neutral.Presentation

set_option autoImplicit false

namespace Submission.Obl.hs304_test_witt_localization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]

/-- The accepted native stabilization construction applies already to a
pretriangulated category, so no triangulated structure on the quotient is needed. -/
theorem native_witt_zero_stably_neutral (D : Duality C) (_hD : D.IsExact)
    (A : D.Form) (hA : wittClass D A = 0) :
    ∃ N E : D.Form, N.IsNeutral ∧ E.IsNeutral ∧ A.IsOrthogonalSum N E := by
  exact Submission.Obl.hs304_witt_zero_stably_neutral.Stable.neutral_sum
    (Submission.Obl.hs304_witt_zero_stably_neutral.stable_of_witt_zero hA)

end Submission.Obl.hs304_test_witt_localization
