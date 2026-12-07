import Mathlib
import Submission.HypergeometricCM41

open scoped Real

namespace Submission

theorem chudnovsky_formula_for_pi_inv :
    chudnovskySum = π⁻¹ := by
  exact Helpers.chudnovsky_formula_for_pi_inv_via_CM

end Submission
