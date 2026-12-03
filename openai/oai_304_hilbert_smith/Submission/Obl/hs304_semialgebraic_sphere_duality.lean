import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_sphere_duality.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.hs304_semialgebraic_sphere_duality`

The thick reduction to generators, the orientation membership, the simplex
transport and the source reduction are by session x0629; the compact-ball
dual normal form (also accepted as o187) and the finite-complex propagation by
session x0636; closed-cover sheaf triangles are adapted from x0610 (o165).
See `Submission.Obl.hs304_semialgebraic_sphere_duality.Assembly`.
-/

theorem Submission.hs304_semialgebraic_sphere_duality : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T := by
  intro j T
  exact Submission.Obl.hs304_semialgebraic_sphere_duality.semialgebraicDuality_assembled T
