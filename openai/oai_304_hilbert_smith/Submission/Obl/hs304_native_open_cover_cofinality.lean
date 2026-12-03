import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_native_open_cover_cofinality.RelativeCover
set_option linter.unusedVariables false

/-!
# `Submission.hs304_native_open_cover_cofinality`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_native_open_cover_cofinality`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_native_open_cover_cofinality/`
belong to this obligation.
-/

theorem Submission.hs304_native_open_cover_cofinality : Submission.Lib.HS304PoleRowInputs.NativeOpenCoverCofinality := by
  intro d s _ U V W hcover _ _
  exact Submission.Obl.hs304_native_open_cover_cofinality.relative_native_cover_cofinal
    d s U V W hcover
