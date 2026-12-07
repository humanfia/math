import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_connected_constant_endomorphisms.Scalar
set_option linter.unusedVariables false

/-!
# `Submission.hs304_connected_constant_endomorphisms`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_connected_constant_endomorphisms`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_connected_constant_endomorphisms/`
belong to this obligation.
-/

theorem Submission.hs304_connected_constant_endomorphisms : ∀ (X : TopCat.{0}) [ConnectedSpace X], (@id ((CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)) → Prop) (fun [_inst : CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)] => ∀ (f : Submission.Lib.HS304SheafWitt.realConstantComplex X ⟶ Submission.Lib.HS304SheafWitt.realConstantComplex X), ∃ c : ℝ, f = c • CategoryTheory.CategoryStruct.id (Submission.Lib.HS304SheafWitt.realConstantComplex X)) (Submission.Lib.HS304SheafWitt.ambientLinear X)) := by
  intro X hX
  exact Submission.Obl.hs304_connected_constant_endomorphisms.realConstantComplex_endomorphisms X
