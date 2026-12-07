import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

/-!
# `Submission.chi_elim`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chi_elim`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chi_elim/`
belong to this obligation.
-/

theorem Submission.chi_elim : ∀ (x a1 a2 al be ga : ℝ), 2 * Real.sin al * Real.sin x ^ 2 * (Real.sin x * (Real.sin (be - x) * (Real.sin ga * Real.cos x - Real.sin be * Real.sin (x + a1) * Real.sin (al - a1)) - Real.cos (be - x) * (Real.sin ga * Real.sin x - Real.sin be * Real.sin (x + a1) * Real.cos (al - a1))) - Real.sin be * Real.cos be * Real.sin (x + a1) * Real.sin (al - a1)) = (Real.sin ga * Real.sin x - Real.sin be * Real.sin (x + a1) * Real.cos (al - a1)) * (-4 * Real.sin al * Real.sin x ^ 3 * Real.cos (be - x) - 2 * Real.sin be * Real.sin x ^ 2 * Real.sin (al + 2 * x)) + Real.sin be * Real.cos x * (2 * Real.sin al * (Real.sin (ga - x) * Real.sin (x - a1) - Real.cos (ga - x) * (2 * Real.sin a1 * Real.sin x)) * (Real.sin x * Real.sin (x - a1) + Real.cos x * (2 * Real.sin a1 * Real.sin x)) - Real.sin ga * (Real.sin (al + 2 * x) * Real.sin (x - a1) + Real.cos (al + 2 * x) * (2 * Real.sin a1 * Real.sin x)) * (2 * Real.sin a1 * Real.sin x)) → 2 * Real.sin al * Real.sin x ^ 2 * (-Real.sin x * Real.cos (be - x) * (Real.sin ga * Real.cos x - Real.sin be * Real.sin (x + a1) * Real.sin (al - a1)) + Real.sin be * Real.cos be * Real.sin (x + a1) * Real.cos (al - a1)) = (Real.sin ga * Real.sin x - Real.sin be * Real.sin (x + a1) * Real.cos (al - a1)) * (-2 * Real.sin al * Real.sin x * Real.cos x * (Real.sin (be - x) * Real.cos x + 2 * Real.sin x * Real.cos (be - x)) + 2 * Real.sin be * Real.sin x * (Real.sin (al + 2 * x) * Real.cos x - 2 * Real.sin x * Real.cos (al + 2 * x))) - Real.sin be * Real.sin x * (2 * Real.sin al * (Real.sin (ga - x) * Real.sin (x - a1) - Real.cos (ga - x) * (2 * Real.sin a1 * Real.sin x)) * (Real.sin x * Real.sin (x - a1) + Real.cos x * (2 * Real.sin a1 * Real.sin x)) - Real.sin ga * (Real.sin (al + 2 * x) * Real.sin (x - a1) + Real.cos (al + 2 * x) * (2 * Real.sin a1 * Real.sin x)) * (2 * Real.sin a1 * Real.sin x)) → (2 * Real.sin al * (Real.sin (ga - x) * Real.sin (x - a1) - Real.cos (ga - x) * (2 * Real.sin a1 * Real.sin x)) * (Real.sin x * Real.sin (x - a1) + Real.cos x * (2 * Real.sin a1 * Real.sin x)) - Real.sin ga * (Real.sin (al + 2 * x) * Real.sin (x - a1) + Real.cos (al + 2 * x) * (2 * Real.sin a1 * Real.sin x)) * (2 * Real.sin a1 * Real.sin x)) = 0 → (2 * Real.sin al * (Real.sin (be - x) * Real.sin (x - a2) - Real.cos (be - x) * (2 * Real.sin a2 * Real.sin x)) * (Real.sin x * Real.sin (x - a2) + Real.cos x * (2 * Real.sin a2 * Real.sin x)) - Real.sin be * (Real.sin (al + 2 * x) * Real.sin (x - a2) + Real.cos (al + 2 * x) * (2 * Real.sin a2 * Real.sin x)) * (2 * Real.sin a2 * Real.sin x)) = 0 → (2 * Real.sin al * Real.sin x ^ 2) * (Real.sin x * Real.sin (be - x - a2) * (Real.sin ga * Real.sin (x + a2) - Real.sin be * Real.cos (al - a1 - a2) * Real.sin (x + a1)) - Real.sin be * Real.sin (al - a1 - a2) * Real.sin (x + a1) * Real.sin a2 * Real.cos be) = 0 := by
  intro x a1 a2 al be ga h1 h2 h3 h4
  have hs1 : Real.sin (be - x - a2)
      = Real.sin (be - x) * Real.cos a2 - Real.cos (be - x) * Real.sin a2 :=
    Real.sin_sub (be - x) a2
  have hs2 : Real.sin (x + a2)
      = Real.sin x * Real.cos a2 + Real.cos x * Real.sin a2 :=
    Real.sin_add x a2
  have hs3 : Real.cos (al - a1 - a2)
      = Real.cos (al - a1) * Real.cos a2 + Real.sin (al - a1) * Real.sin a2 :=
    Real.cos_sub (al - a1) a2
  have hs4 : Real.sin (al - a1 - a2)
      = Real.sin (al - a1) * Real.cos a2 - Real.cos (al - a1) * Real.sin a2 :=
    Real.sin_sub (al - a1) a2
  have hs5 : Real.sin (x - a2)
      = Real.sin x * Real.cos a2 - Real.cos x * Real.sin a2 :=
    Real.sin_sub x a2
  rw [hs1, hs2, hs3, hs4]
  rw [hs5] at h4
  linear_combination (Real.cos a2 * Real.sin a2) * h1
    + (Real.sin a2 ^ 2) * h2
    + (Real.sin ga * Real.sin x - Real.sin be * Real.sin (x + a1) * Real.cos (al - a1)) * h4
    + (Real.sin be * Real.sin a2 * (Real.cos x * Real.cos a2 - Real.sin x * Real.sin a2)) * h3
