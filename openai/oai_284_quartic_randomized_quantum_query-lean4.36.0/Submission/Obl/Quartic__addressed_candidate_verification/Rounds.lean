import Mathlib

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_candidate_verification

/-- The actual repetition count from the frozen statement. -/
noncomputable def rounds (t : ℕ) : ℕ :=
  Nat.ceil (Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2)

theorem rounds_pos (t : ℕ) : 1 ≤ rounds t := by
  have hm : 1 ≤ ((4 ^ t : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (4 : ℕ)) : 1 ≤ 4 ^ t)
  have harg : 1 < 1000 * ((4 ^ t : ℕ) : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 < Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2 :=
    div_pos (Real.log_pos harg) hlog2
  exact Nat.ceil_pos.mpr hratio

theorem rounds_le (t : ℕ) : rounds t ≤ 2 * t + 10 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1000 : Real.log 1000 ≤ 10 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1000)
      (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)
    simpa [Real.log_pow] using h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hlog2).mpr
  rw [Real.log_mul (by norm_num) (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_mul]
  rw [h4]
  nlinarith

end Submission.Obl.Quartic__addressed_candidate_verification
