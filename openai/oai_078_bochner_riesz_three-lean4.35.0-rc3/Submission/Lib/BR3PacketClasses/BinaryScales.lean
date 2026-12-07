/-
Adapted from: here:o016

Binary count/depth identities developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/BinaryScales.lean.
-/

import Mathlib

namespace Submission.Lib.BR3PacketClasses

/-- A binary count is exactly its exponent in packet depth units. -/
theorem binary_rpow_depth {e : ℝ} (he : 0 < e) (he1 : e < 1) (b : ℕ) :
    e^(-((b : ℝ)*(Real.log 2/Real.log (1/e))))=(2 : ℝ)^b := by
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hloge : Real.log e = -Real.log (1/e) := by simp [one_div]
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos he _) (pow_pos (by norm_num : (0 : ℝ) < 2) b)
  rw [Real.log_rpow he,Real.log_pow,hloge]
  field_simp [hell.ne']

theorem binary_credit_ratio_eq {e : ℝ} (he : 0 < e) (he1 : e < 1) (b : ℕ) :
    (2 : ℝ)/(2 : ℝ)^b=
      e^((b : ℝ)*(Real.log 2/Real.log (1/e))-(Real.log 2/Real.log (1/e))) := by
  have hp1 : e^(-(Real.log 2/Real.log (1/e)))=2 := by
    simpa using binary_rpow_depth he he1 1
  calc
    _ = e^(-(Real.log 2/Real.log (1/e)))/e^(-((b : ℝ)*(Real.log 2/Real.log (1/e)))) := by
      rw [hp1,binary_rpow_depth he he1 b]
    _ = _ := by rw [← Real.rpow_sub he];congr 1 <;> ring

theorem binary_step_le {e xi : ℝ} (he : 0 < e) (he1 : e < 1) (hsmall : 2 ≤ e^(-xi)) :
    Real.log 2/Real.log (1/e) ≤ xi := by
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hsmall
  have hloge : Real.log e = -Real.log (1/e) := by simp [one_div]
  rw [Real.log_rpow he,hloge] at hlog
  apply (div_le_iff₀ hell).mpr
  linarith

end Submission.Lib.BR3PacketClasses
