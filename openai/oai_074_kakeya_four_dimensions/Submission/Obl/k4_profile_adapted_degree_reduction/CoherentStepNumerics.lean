import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentSource

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- The rounded global template strip fits the coherent upgrade radius
at any beta increment no larger than the chosen small geometric step. -/
theorem coherent_strip_radius_budget {N α g Δ : ℝ}
    (hN : 1 ≤ N) (hα : 0 ≤ α) (hstep : Δ ≤ g)
    (hmargin : 6 ≤ N^(g-9*α)) :
    (1+2*N^α)/N^(2*g) ≤ N^(-Δ)/(2*N^(8*α)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have h1 : 1 ≤ N^α := Real.one_le_rpow hN hα
  have hαpow : N^α*N^(8*α) = N^(9*α) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hprod : N^(g-9*α)*N^(9*α) = N^g := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hsix := mul_le_mul_of_nonneg_right hmargin (Real.rpow_nonneg hN0.le (9*α))
  rw [hprod] at hsix
  have hleft : (1+2*N^α)*(2*N^(8*α)) ≤ 6*N^(9*α) := by
    rw [← hαpow]
    nlinarith [mul_le_mul_of_nonneg_right (show 1+2*N^α ≤ 3*N^α by linarith)
      (show 0 ≤ 2*N^(8*α) by positivity)]
  have hcancel : N^(-g)*N^(2*g) = N^g := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  calc
    _ ≤ N^(-g)/(2*N^(8*α)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < N^(2*g)) (by positivity : 0 < 2*N^(8*α))).mpr
      rw [hcancel]
      exact hleft.trans hsix
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity)

end Submission.Obl.k4_profile_adapted_degree_reduction
