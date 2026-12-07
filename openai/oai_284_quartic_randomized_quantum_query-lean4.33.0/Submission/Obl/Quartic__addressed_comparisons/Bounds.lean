import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_comparisons

/-- Number of rounds in the addressed comparison specification. -/
noncomputable def rounds (t : ℕ) : ℕ :=
  Nat.ceil (Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2)

theorem rounds_pos (t : ℕ) : 1 ≤ rounds t := by
  apply Nat.one_le_ceil_iff.mpr
  apply div_pos _ (Real.log_pos (by norm_num))
  apply Real.log_pos
  have hpow : (1 : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow t 4 (by norm_num)
  nlinarith

theorem rounds_le (t : ℕ) : rounds t ≤ 2 * t + 10 := by
  apply Nat.ceil_le.mpr
  have hlog : Real.log (1000 : ℝ) ≤ 10 * Real.log 2 := by
    calc
      Real.log (1000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 10) :=
        Real.log_le_log (by norm_num) (by norm_num)
      _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hp : (0 : ℝ) < ((4 ^ t : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  rw [Real.log_mul (by norm_num) (ne_of_gt hp)]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  push_cast
  rw [Real.log_pow, h4]
  nlinarith

theorem square_le_four_pow (t : ℕ) : (t + 1) ^ 2 ≤ 4 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ 4 t]
    calc
      (t + 1 + 1) ^ 2 ≤ (2 * (t + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (t + 1) ^ 2 := by ring
      _ ≤ 4 * 4 ^ t := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ t * 4 := by omega

theorem precision_denominator (t : ℕ) :
    1000 * (40 * (t + 1)) * rounds t ≤ 4 ^ (20 * (t + 1)) := by
  calc
    1000 * (40 * (t + 1)) * rounds t ≤
        1000 * (40 * (t + 1)) * (2 * t + 10) :=
      Nat.mul_le_mul_left _ (rounds_le t)
    _ ≤ 400000 * (t + 1) ^ 2 := by nlinarith
    _ ≤ 400000 * 4 ^ t := Nat.mul_le_mul_left _ (square_le_four_pow t)
    _ ≤ 4 ^ 10 * 4 ^ t := Nat.mul_le_mul_right _ (by norm_num)
    _ = 4 ^ (10 + t) := (pow_add _ _ _).symm
    _ ≤ 4 ^ (20 * (t + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem precision_error_le (t : ℕ) :
    (40 * (t + 1) : ℝ) * (1 / 4 : ℝ) ^ (20 * (t + 1)) ≤
      1 / (1000 * (rounds t : ℝ)) := by
  have hr : (0 : ℝ) < (rounds t : ℝ) := by exact_mod_cast rounds_pos t
  have hd : (0 : ℝ) < (4 : ℝ) ^ (20 * (t + 1)) := by positivity
  have hb : (1000 : ℝ) * (40 * (t + 1)) * (rounds t : ℝ) ≤
      (4 : ℝ) ^ (20 * (t + 1)) := by exact_mod_cast precision_denominator t
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ hd (by positivity)]
  nlinarith

end Submission.Obl.Quartic__addressed_comparisons
