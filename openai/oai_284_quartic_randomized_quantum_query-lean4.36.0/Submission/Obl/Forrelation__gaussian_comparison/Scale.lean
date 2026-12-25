import Submission.Obl.Forrelation__gaussian_comparison.Interfaces

namespace Submission.Obl.Forrelation__gaussian_comparison

/-- The Fourier normalization cancels exactly one Walsh factor per link. -/
theorem comparison_growth_scale (k t : ℕ) :
    ((4 : ℝ) ^ t) ^ ((1 - 1 / (k + 2 : ℝ)) * (k + 2 : ℝ) / 2) =
      ((2 : ℝ) ^ t) ^ (k + 1) := by
  have hbase : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by
    calc
      (4 : ℝ) ^ t = ((2 : ℝ) ^ 2) ^ t := by norm_num
      _ = ((2 : ℝ) ^ t) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hexp : (1 - 1 / (k + 2 : ℝ)) * (k + 2 : ℝ) / 2 =
      ((k + 1 : ℕ) : ℝ) / 2 := by
    have hk : (k + 2 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    <;> ring
  rw [hbase, hexp, ← Real.rpow_natCast_mul (by positivity) 2]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (((k + 1 : ℕ) : ℝ) / 2) = ((k + 1 : ℕ) : ℝ) by ring]
  exact Real.rpow_natCast _ _

/-- The remaining scale in the comparison is independent of the dimension. -/
theorem comparison_constant (k t : ℕ) :
    (1 / (2 : ℝ) ^ (t + 1)) ^ (k + 1) *
      ((2 : ℝ) ^ (k + 2) * ((1 / 20 : ℝ) * ((2 : ℝ) ^ t) ^ (k + 1))) =
        (1 / 10 : ℝ) := by
  rw [pow_succ (2 : ℝ) t, one_div_pow, mul_pow]
  have ht : (2 : ℝ) ^ t ≠ 0 := by positivity
  have hk : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (2 : ℝ) (k + 1)]
  field_simp
  <;> ring

end Submission.Obl.Forrelation__gaussian_comparison
