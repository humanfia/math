import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_comparisons

/-- The two decoder blocks and the pointer continuation have a uniform quadratic cost. -/
theorem comparison_cost (c t q : ℕ) (hq : q ≤ c * (20 * (t + 1) + 1)) :
    ((2 * (40 * (t + 1) * q) + 2 * (2 * (2 * t) + 2) + 1 : ℕ) : ℝ) ≤
      ((2000 * (c + 1) : ℕ) : ℝ) * (t + 1 : ℝ) ^ 2 := by
  have hq' : q ≤ 21 * c * (t + 1) := by nlinarith
  have hmul := Nat.mul_le_mul_left (80 * (t + 1)) hq'
  have hsq : t + 1 ≤ (t + 1) ^ 2 := by nlinarith
  have hb : 2 * (40 * (t + 1) * q) + 2 * (2 * (2 * t) + 2) + 1 ≤
      2000 * (c + 1) * (t + 1) ^ 2 := by
    nlinarith [Nat.zero_le (c * (t + 1) ^ 2)]
  exact_mod_cast hb

end Submission.Obl.Quartic__addressed_comparisons
