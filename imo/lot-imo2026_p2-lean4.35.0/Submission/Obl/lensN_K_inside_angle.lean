import Mathlib
import ChallengeDeps
import Submission.Obl.lensM_ne
set_option linter.unusedVariables false

/-!
# `Submission.lensN_K_inside_angle`

If `K` lies strictly inside the triangle `B M C` and `L` strictly inside `B N C`, with
`M`, `N` the midpoints of `A B`, `A C`, and the ray `B K` lies inside the angle `L B A`
while the ray `C L` lies inside the angle `A C K`, then the ray `A K` lies strictly
inside the angle `B A L`.

This is exactly the auxiliary lemma `Submission.Obl.lensM_ne.insideAngle_BAL` proved as
part of o028 (`Submission.lensM_ne`, in lib); no new argument is needed here.
-/

theorem Submission.lensN_K_inside_angle : ∀ (A B C M N K L : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → InsideAngle B A L K := by
  intro A B C M N K L hABC hM hN hK hL hKa hLa
  exact Submission.Obl.lensM_ne.insideAngle_BAL hABC hM hN hK hL hKa hLa
