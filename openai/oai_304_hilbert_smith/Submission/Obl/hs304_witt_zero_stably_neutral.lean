import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_witt_zero_stably_neutral.Presentation
set_option linter.unusedVariables false

/-!
# `Submission.hs304_witt_zero_stably_neutral`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_witt_zero_stably_neutral`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_witt_zero_stably_neutral/`
belong to this obligation.
-/

theorem Submission.hs304_witt_zero_stably_neutral : ∀ (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.IsTriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ A : D.Form, Submission.Lib.HS304SheafWitt.wittClass D A = 0 → ∃ N E : D.Form, N.IsNeutral ∧ E.IsNeutral ∧ A.IsOrthogonalSum N E := by
  intro C _ _ _ _ _ _ _ _ D hD A hA
  exact Submission.Obl.hs304_witt_zero_stably_neutral.Stable.neutral_sum
    (Submission.Obl.hs304_witt_zero_stably_neutral.stable_of_witt_zero hA)
