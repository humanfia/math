/- Adapted from: here:o161

The real retention conversion from accepted o011, `Submission/Obl/br3_rw_regularize/Assembly.lean`.
-/

import Submission.Lib.BR3TwoSided.Tree.Grid

namespace Submission.Lib.BR3TwoSided.Tree

theorem retention_real {a b K : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hK : r * (K : ℝ) ≤ 1) (h : a ≤ K * b) : r * (a : ℝ) ≤ (b : ℝ) := by
  have hab : (a : ℝ) ≤ (K : ℝ) * (b : ℝ) := by exact_mod_cast h
  calc
    r * (a : ℝ) ≤ r * ((K : ℝ) * (b : ℝ)) := mul_le_mul_of_nonneg_left hab hr
    _ = (r * (K : ℝ)) * (b : ℝ) := by ring
    _ ≤ 1 * (b : ℝ) := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg b)
    _ = (b : ℝ) := one_mul _

end Submission.Lib.BR3TwoSided.Tree
