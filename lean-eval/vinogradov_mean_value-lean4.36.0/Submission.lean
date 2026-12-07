import Submission.VMVT.Interpolation

open LeanEval.NumberTheory.VinogradovMeanValue

namespace Submission

theorem vinogradov_mean_value (s k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    J s k =O[Filter.atTop]
      fun X ↦ (X ^ (s + ε) + X ^ ((2 * s : ℝ) - k * (k + 1) / 2 + ε) : ℝ) := by
  change J s k =O[Filter.atTop] Helpers.comparison s k ε
  apply Helpers.isBigO_of_pointwise_vmvt
  exact VMVT.quantitative_vmvt s k ε hε

end Submission
