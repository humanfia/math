import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_open_support_witt_image.GeneratorRight
set_option linter.unusedVariables false

/-!
# `Submission.hs304_open_support_witt_image`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_open_support_witt_image`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_open_support_witt_image/`
belong to this obligation.

The proof: `Image.lean` reduces the equality to descent of compactly
supported test objects (`image_eq_of_object_descent`), `RightCutoff.lean`
reduces descent to right cutoffs of the generators through cones and
retracts (`image_eq_of_generator_cutoff`), and `GeneratorRight.lean` cuts
off every generator by restriction to a finite compact-convex union
(`generators_rightCutoff`). The `GermLocalization` hypothesis is not used.
-/

theorem Submission.hs304_open_support_witt_image : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated], (T.wittPush U X i).range = AddSubgroup.closure {x : Submission.Lib.HS304SheafWitt.WittGroup (T.duality X) | ∃ A : (T.duality X).Form, Submission.Lib.HS304SphereWittInputs.openSupport X U i A.obj ∧ Submission.Lib.HS304SheafWitt.wittClass (T.duality X) A = x} := by
  intro j T _ X U i hi _
  exact Submission.Obl.hs304_open_support_witt_image.image_eq_of_generator_cutoff T X U i hi
    (Submission.Obl.hs304_open_support_witt_image.generators_rightCutoff X)
