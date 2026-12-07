import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_localization_neutral_form_lift.NeutralLift
import Submission.Obl.hs304_open_support_localization_kernel.Support
set_option linter.unusedVariables false

/-!
# `Submission.hs304_localization_neutral_form_lift`

Lift the full self-dual connecting map of a target lagrangian through the
localization, complete its symmetric source representative to a neutral form,
and compare the mapped completion with the prescribed target form by an actual
isometry. The generic construction is in `NeutralLift`.

For this specialization, the real-linear test category supplies rational
linearity and the triangulated open-support property supplies right fractions.
The averaging uses halves of morphisms; the Witt group is unchanged.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

-- Specialization of x0669/2cb23d3 NeutralLiftGeometry to the frozen statement.
theorem Submission.hs304_localization_neutral_form_lift : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality X) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ N : D.Form, N.IsNeutral → ∃ M : (T.duality X).Form, M.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm M).Isometry N) := by
  intro j T _hg X U i hi hX C _ _ _ _ _ _ _ D _hD F hF N hN
  letI := hF
  letI : Linear ℝ (TestCategory X.top) := testLinear X.top
  letI : Linear ℚ (TestCategory X.top) := Linear.ofRingMorphism
    ((Linear.toCatCenter ℝ (TestCategory X.top)).comp (algebraMap ℚ ℝ))
  letI := Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated X U i hi
  exact Submission.Obl.hs304_localization_neutral_form_lift.neutral_form_lift
    F (T.exact X) (openSupport X U i).trW N hN
