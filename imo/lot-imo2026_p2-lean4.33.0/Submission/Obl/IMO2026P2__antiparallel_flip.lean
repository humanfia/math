import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.antiparallel_flip`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.IMO2026P2__antiparallel_flip`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/IMO2026P2__antiparallel_flip/`
belong to this obligation.

Proof: write `a = cr(u,v)`, `b = cr(w,z)`, `A = a·‖w‖·‖z‖`, `B = b·‖u‖·‖v‖`. The
hypotheses are `a·b < 0` and `A² = B²`. The squared equality factors as
`(A − B)·(A + B) = 0`, so `A = B` or `A = −B`; the second alternative is the goal.
In the first, `A² = A·B ≤ 0`, because `A·B = (a·b)·N` with
`N = ‖u‖·‖v‖·‖w‖·‖z‖ ≥ 0` and `a·b < 0`, while `A² ≥ 0`; hence `A = 0`, so
`B = 0` and `A = −B` holds trivially.
-/

theorem Submission.IMO2026P2.antiparallel_flip : ∀ (u v w z : IMO2026P2.Plane), (u 0 * v 1 - u 1 * v 0) * (w 0 * z 1 - w 1 * z 0) < 0 → ((u 0 * v 1 - u 1 * v 0) * ‖w‖ * ‖z‖) ^ 2 = ((w 0 * z 1 - w 1 * z 0) * ‖u‖ * ‖v‖) ^ 2 → (u 0 * v 1 - u 1 * v 0) * ‖w‖ * ‖z‖ = -((w 0 * z 1 - w 1 * z 0) * ‖u‖ * ‖v‖) := by
  intro u v w z hSign hSq
  let a := u 0 * v 1 - u 1 * v 0
  let b := w 0 * z 1 - w 1 * z 0
  let A := a * ‖w‖ * ‖z‖
  let B := b * ‖u‖ * ‖v‖
  have hSign' : a * b < 0 := by simpa [a, b] using hSign
  have hSq' : A ^ 2 = B ^ 2 := by simpa [a, b, A, B] using hSq
  change A = -B
  -- The squared equality factors: (A - B) * (A + B) = 0.
  have hFac : (A - B) * (A + B) = 0 := by
    calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
       _ = 0 := by rw [hSq', sub_self]
  -- The sign hypothesis makes A * B non-positive: A * B = (a * b) * N with N >= 0.
  have hN : 0 ≤ ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by positivity
  have hAB_le : A * B ≤ 0 := by
    calc A * B = (a * b) * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖) := by ring
         _ ≤ 0 * (‖u‖ * ‖v‖ * ‖w‖ * ‖z‖) := mul_le_mul_of_nonneg_right (le_of_lt hSign') hN
         _ = 0 := by ring
  -- Split: A - B = 0 or A + B = 0.
  cases eq_zero_or_eq_zero_of_mul_eq_zero hFac with
  | inl hABeq =>
    -- A = B: then A^2 = A * B ≤ 0 and A^2 ≥ 0, so A = 0 and the goal is 0 = 0.
    have hAB : A = B := by linarith
    have hA2le : A ^ 2 ≤ 0 := by
      calc A ^ 2 = A * A := by ring
           _ = A * B := by rw [hAB]
           _ ≤ 0 := hAB_le
    have hA0 : A = 0 := by
      rw [← sq_eq_zero_iff]
      exact le_antisymm hA2le (sq_nonneg A)
    have hB0 : B = 0 := by rw [← hAB, hA0]
    rw [hA0, hB0, neg_zero]
  | inr hANegB =>
    -- A + B = 0, i.e. A = -B.
    linarith
