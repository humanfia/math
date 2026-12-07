import ChallengeDeps

namespace Submission.Power

/-- A cubic incidence estimate implies the required `4 / 3`-power estimate.
The deliberately nonoptimal coefficient avoids introducing cube roots. -/
lemma le_mul_rpow_four_thirds_of_cube_le
    {x n K : ℝ} (_hx : 0 ≤ x) (hn : 0 ≤ n) (hK : 1 ≤ K)
    (hcube : x ^ 3 ≤ K * n ^ 4) :
    x ≤ K * n ^ ((4 : ℝ) / 3) := by
  have hrpow_cube : (n ^ ((4 : ℝ) / 3)) ^ 3 = n ^ 4 := by
    rw [← Real.rpow_mul_natCast hn]
    norm_num
  have hK_cube : K ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have htarget_cube :
      x ^ 3 ≤ (K * n ^ ((4 : ℝ) / 3)) ^ 3 := by
    rw [mul_pow, hrpow_cube]
    exact hcube.trans (mul_le_mul_of_nonneg_right hK_cube (pow_nonneg hn 4))
  exact (by norm_num : Odd (3 : ℕ)).pow_le_pow.mp htarget_cube

end Submission.Power
