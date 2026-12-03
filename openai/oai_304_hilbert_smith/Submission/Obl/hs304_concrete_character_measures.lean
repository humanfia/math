import Mathlib
import ChallengeDeps
import Submission.Lib.HS304CharacterLattice
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_concrete_character_measures.DeckSimilitudeMeasures
import Submission.Obl.hs304_concrete_character_measures.DescentFactorHolds
set_option linter.unusedVariables false

/-!
# `Submission.hs304_concrete_character_measures`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_concrete_character_measures`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_concrete_character_measures/`
belong to this obligation.

Proof: x1309's reduction of the frozen conclusion to a nonnegative full
cohomological similitude factor of the native generator (odd primes by
off-circle resolvents), accepted o248 (native generator = chart deck map),
the o247 glue, and the o254 team's strictly positive deck metric factor.
-/

theorem Submission.hs304_concrete_character_measures : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (ρ : Submission.Lib.HS304SheafWitt.sphereGroup T →+ ℚ), Submission.Lib.HS304SheafWitt.IsSphereCoefficient T ρ → Submission.Lib.HS304CharacterLattice.CharacterMeasures j (Submission.Lib.HS304SheafWitt.sphereGroup T) ρ := by
  intro j T ρ hρ
  exact Submission.Obl.hs304_concrete_character_measures.characterMeasures_of_descentMetricFactor
    T ρ hρ (Submission.Obl.hs304_concrete_character_measures.descentMetricFactor_holds T)
