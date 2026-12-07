import Mathlib
import ChallengeDeps
import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_character_class_covariance.FinalCovariance
set_option linter.unusedVariables false

/-!
# `Submission.hs304_compact_character_class_covariance`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_compact_character_class_covariance`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_compact_character_class_covariance/`
belong to this obligation.
-/

theorem Submission.hs304_compact_character_class_covariance : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (L : Submission.Lib.HS304CharacterGeometry.LocalizationSystem T), Submission.Lib.HS304CharacterGeometry.CompactCovariance T L := by
  intro j T L
  exact Submission.Obl.hs304_compact_character_class_covariance.compactCovariance T L
