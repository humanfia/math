import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PoleRowInputs
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_translated_region_contraction.Final
set_option linter.unusedVariables false

/-!
# `Submission.hs304_translated_region_contraction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_translated_region_contraction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_translated_region_contraction/`
belong to this obligation.

The proof is `RegionFinal.regionContraction` (`Final.lean`): in every frozen
neighboring degree (= the adapted integer degree `-m`, `Bridge.lean`), the normalized
cylinder over the whole sphere is pushed along a global homotopy which on the region
contracts to the common center and then moves to `p` (`GlobalHomotopy.lean`); the
pushed `0`-end is inverted by a section normalization and the `1`-end is reflected
through the point push (`Assembly.lean`, `Concrete.lean`). The three geometric
hypotheses of the statement are not used.
-/

theorem Submission.hs304_translated_region_contraction : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T → Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Submission.Lib.HS304PoleRowInputs.RegionContraction T := by
  intro j T _ _ _
  exact Submission.Obl.hs304_translated_region_contraction.RegionFinal.regionContraction T
