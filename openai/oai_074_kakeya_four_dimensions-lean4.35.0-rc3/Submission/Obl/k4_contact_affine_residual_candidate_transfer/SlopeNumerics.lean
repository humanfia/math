import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open scoped BigOperators

/-- A slope increment on a depth grid costs only the gap to the previous
depth, times the final horizontal or transverse slope scale. -/
theorem slope_increment_bound {N r t s A gap : ℝ} (hN : 1 ≤ N)
    (ht : 0 ≤ t) (hts : t ≤ s) (hgap : t - r ≤ gap) :
    N ^ (-r + A * t) ≤ N ^ gap * (1 + N ^ ((A - 1) * s)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  by_cases hA : A ≤ 1
  · have hexp : -r + A * t ≤ gap := by nlinarith
    calc
      _ ≤ N ^ gap := Real.rpow_le_rpow_of_exponent_le hN hexp
      _ ≤ N ^ gap * (1 + N ^ ((A - 1) * s)) := by
        have hp : 0 ≤ N ^ ((A - 1) * s) := Real.rpow_nonneg hN0.le _
        nlinarith [Real.rpow_nonneg hN0.le gap]
  · have hA' : 0 ≤ A - 1 := by linarith
    have hexp : -r + A * t ≤ gap + (A - 1) * s := by
      nlinarith [mul_nonneg hA' (sub_nonneg.mpr hts)]
    calc
      _ ≤ N ^ (gap + (A - 1) * s) := Real.rpow_le_rpow_of_exponent_le hN hexp
      _ = N ^ gap * N ^ ((A - 1) * s) := Real.rpow_add hN0 _ _
      _ ≤ N ^ gap * (1 + N ^ ((A - 1) * s)) := by
        nlinarith [Real.rpow_nonneg hN0.le gap]

/-- Summing the grid increments depends on the length of the grid, not on
an uncontrolled affine part at its endpoint. -/
theorem sum_slope_increment_bound {n : ℕ} {N s A gap H : ℝ}
    (hN : 1 ≤ N) (hH : 0 ≤ H) (r t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hts : ∀ i, t i ≤ s)
    (hgap : ∀ i, t i - r i ≤ gap) :
    (∑ i, H * N ^ (-r i + A * t i)) ≤
      (n : ℝ) * H * N ^ gap * (1 + N ^ ((A - 1) * s)) := by
  calc
    _ ≤ ∑ _i : Fin n, H * (N ^ gap * (1 + N ^ ((A - 1) * s))) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (slope_increment_bound hN (ht i) (hts i) (hgap i)) hH
    _ = _ := by simp [mul_assoc]

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
