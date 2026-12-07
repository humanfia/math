import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_compact_source_germ_calculus.GermFinal
set_option linter.unusedVariables false

/-!
# `Submission.hs304_compact_source_germ_calculus`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_compact_source_germ_calculus`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_compact_source_germ_calculus/`
belong to this obligation.

The proof (session x0637, developed on o171 branch x0637) is
`Submission.Obl.hs304_compact_source_germ_calculus.germLocalization`: cutoffs of the
generators (adapted from x0610, o165), their closure under cones, shifts and retracts,
the extension-by-zero lemma, and the identification of the geometry's germ functor with
actual derived open restriction.
-/

theorem Submission.hs304_compact_source_germ_calculus : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T := by
  intro j T
  exact Submission.Obl.hs304_compact_source_germ_calculus.germLocalization j T
