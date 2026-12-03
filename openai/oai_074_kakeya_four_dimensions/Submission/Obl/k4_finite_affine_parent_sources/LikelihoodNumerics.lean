-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.PaletteNumerics
import Mathlib.Analysis.Real.Sqrt

namespace Submission.Obl.k4_finite_affine_parent_sources

/-- Rescale the free base of the balanced likelihood window. A fixed
retained fraction then costs only linearly many windows in the reciprocal
output exponent. -/
theorem likelihood_window_rescale {N a J A I : ℝ} (hN : 1 < N) (ha : 0 < a)
    (hJ : 0 < J) (hI : I ≤ A * Real.log N) (hAJ : 8 * A ≤ a * J)
    (hlarge : 8 ≤ a * Real.log N) :
    Real.sqrt ((I / J + 1) / Real.log (N ^ a)) ≤ 1 / 2 ∧
      (N ^ a) ^ Real.sqrt ((I / J + 1) / Real.log (N ^ a)) ≤ N ^ (a / 2) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlog : Real.log (N ^ a) = a * Real.log N := Real.log_rpow hN0 a
  have hIdiv : I / J ≤ a * Real.log N / 8 := by
    apply (div_le_iff₀ hJ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hAJ hlogN.le]
  have hroot : Real.sqrt ((I / J + 1) / Real.log (N ^ a)) ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    rw [hlog]
    apply (div_le_iff₀ (mul_pos ha hlogN)).mpr
    nlinarith
  refine ⟨hroot, ?_⟩
  have hbase : 1 < N ^ a := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hN ha
  calc
    _ ≤ (N ^ a) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase.le hroot
    _ = N ^ (a / 2) := by
      rw [← Real.rpow_mul hN0.le]
      congr 1
      ring

end Submission.Obl.k4_finite_affine_parent_sources
