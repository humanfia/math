import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_open_support_localization_kernel.Support
import Submission.Obl.hs304_open_support_localization_kernel.Kernel
set_option linter.unusedVariables false

/-!
# `Submission.hs304_open_support_localization_kernel`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_open_support_localization_kernel`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_open_support_localization_kernel/`
belong to this obligation.
-/

theorem Submission.hs304_open_support_localization_kernel : ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] (F : CategoryTheory.Functor (Submission.Lib.HS304SheafWitt.TestCategory X.top) C), F.Additive → F.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ A : Submission.Lib.HS304SheafWitt.TestCategory X.top, CategoryTheory.Limits.IsZero (F.obj A) ↔ Submission.Lib.HS304SphereWittInputs.openSupport X U i A := by
  intro X U i hi hX C hC hCadd hCzero F hFadd hFloc A
  letI := hFadd
  letI := hFloc
  letI := Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated
    X U i hi
  letI := Submission.Obl.hs304_open_support_localization_kernel.openSupport_retracts
    X U i hi
  exact Submission.Obl.hs304_open_support_localization_kernel.isZero_obj_iff
    (Submission.Lib.HS304SphereWittInputs.openSupport X U i) F A
