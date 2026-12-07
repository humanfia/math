import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_localization_sublagrangian_reduction.Geometry
set_option linter.unusedVariables false

/-!
# `Submission.hs304_localization_sublagrangian_reduction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_localization_sublagrangian_reduction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_localization_sublagrangian_reduction/`
belong to this obligation.
-/

theorem Submission.hs304_localization_sublagrangian_reduction : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality X) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ A : (T.duality X).Form, (F.toDualityFunctor.mapForm A).IsNeutral → ∃ K : (T.duality X).Form, CategoryTheory.Limits.IsZero (F.functor.obj K.obj) ∧ Submission.Lib.HS304SheafWitt.wittClass (T.duality X) K = Submission.Lib.HS304SheafWitt.wittClass (T.duality X) A := by
  intro j T _hg X U i hi hX C _ _ _ _ _ _ _ D _hD F hF A hA
  exact Submission.Obl.hs304_localization_sublagrangian_reduction.geometric_reduction
    T X U i hi F hF A hA
