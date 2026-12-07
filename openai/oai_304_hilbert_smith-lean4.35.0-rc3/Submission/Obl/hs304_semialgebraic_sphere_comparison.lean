import Mathlib
import ChallengeDeps
import Submission.Lib.HS304FiniteAlgebra
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_test_witt_localization
import Submission.Obl.hs304_semialgebraic_sphere_duality
import Submission.Obl.hs304_dense_witt_doubling
import Submission.Obl.hs304_geometric_pole_rows
import Submission.Obl.hs304_uniform_sphere_comparison
import Submission.Obl.hs304_semialgebraic_sphere_comparison.Transport
set_option linter.unusedVariables false

/-!
# `Submission.hs304_semialgebraic_sphere_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_semialgebraic_sphere_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_semialgebraic_sphere_comparison/`
belong to this obligation.
-/

theorem Submission.hs304_semialgebraic_sphere_comparison : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (_h : Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T), Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → ∃ e : ℕ, Submission.Lib.HS304FiniteAlgebra.HasExponentBound (Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T) (2 ^ e) := by
  intro j T h germ localization point
  obtain ⟨K, a, b, comm⟩ := Submission.hs304_geometric_pole_rows j T h
    germ localization point Submission.hs304_dense_witt_doubling
  obtain ⟨e, he⟩ := Submission.hs304_uniform_sphere_comparison K (2 * j + 3)
  refine ⟨e, ?_⟩
  exact Submission.Obl.hs304_semialgebraic_sphere_comparison.bound_of_addEquiv
    ((K.entry (2 * j + 3) 0).map)
    (Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T)
    a b comm (2 ^ e) (he 0)
