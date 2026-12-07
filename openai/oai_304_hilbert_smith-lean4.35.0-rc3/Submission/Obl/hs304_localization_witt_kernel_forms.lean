import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_localization_witt_kernel_forms.Localization
set_option linter.unusedVariables false

/-!
# `Submission.hs304_localization_witt_kernel_forms`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_localization_witt_kernel_forms`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_localization_witt_kernel_forms/`
belong to this obligation.
-/

theorem Submission.hs304_localization_witt_kernel_forms : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality X) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ q : Submission.Lib.HS304SheafWitt.WittGroup (T.duality X) →+ Submission.Lib.HS304SheafWitt.WittGroup D, (∀ A : (T.duality X).Form, q (Submission.Lib.HS304SheafWitt.wittClass _ A) = Submission.Lib.HS304SheafWitt.wittClass D (F.toDualityFunctor.mapForm A)) → q.ker ≤ AddSubgroup.closure {x : Submission.Lib.HS304SheafWitt.WittGroup (T.duality X) | ∃ A : (T.duality X).Form, CategoryTheory.Limits.IsZero (F.functor.obj A.obj) ∧ Submission.Lib.HS304SheafWitt.wittClass (T.duality X) A = x} := by
  intro j T hG X U i hi hX C _ _ _ _ _ _ _ D hD F hF q hq
  letI := Submission.Lib.HS304SheafWitt.testLinear X.top
  letI := Submission.Obl.hs304_localization_witt_kernel_forms.rationalLinear
    (Submission.Lib.HS304SheafWitt.TestCategory X.top)
  letI := hF
  exact Submission.Obl.hs304_localization_witt_kernel_forms.kernel_le_of_exact_localization
    (T.exact X) F (Submission.Lib.HS304SphereWittInputs.openSupport X U i) q hq
