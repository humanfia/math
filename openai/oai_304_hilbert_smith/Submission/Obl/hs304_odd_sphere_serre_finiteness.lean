import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_odd_sphere_serre_finiteness.AlgebraReduction
import Submission.Obl.hs304_odd_sphere_higher_fg
import Submission.Obl.hs304_odd_sphere_higher_rational_zero
set_option linter.unusedVariables false

/-!
# `Submission.hs304_odd_sphere_serre_finiteness`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_odd_sphere_serre_finiteness`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_odd_sphere_serre_finiteness/`
belong to this obligation.
-/

theorem Submission.hs304_odd_sphere_serre_finiteness : ∀ (j m : ℕ), 2 * j + 3 < m → ∀ x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), Finite (HomotopyGroup.Pi m (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) x) := by
  exact Submission.Obl.hs304_odd_sphere_serre_finiteness.serre_of_fg_and_rationalization_subsingleton
    Submission.hs304_odd_sphere_higher_fg
    Submission.hs304_odd_sphere_higher_rational_zero
