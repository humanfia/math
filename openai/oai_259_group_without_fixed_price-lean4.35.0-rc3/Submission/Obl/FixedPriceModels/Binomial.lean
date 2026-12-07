import Submission.Obl.FixedPriceModels.ExpansionBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Binomial estimates for the random expansion union bound -/

set_option maxRecDepth 2048

namespace Submission.Obl.FixedPriceModels

/-- Replace the denominator in the binomial estimate by a smaller positive size. -/
theorem choose_le_exp_pow_of_le (n r s : ℕ) (hs : 0 < s) (hsr : s ≤ r) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ r := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  apply (choose_le_exp_pow n r hr).trans
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hs)
  exact_mod_cast hsr

/-- A constant sufficient for summing the expansion failure probabilities. -/
noncomputable def expansionConstant : ℝ := Real.exp 1 ^ 96 * 96 ^ 99

/-- Combine the two binomial estimates and the 99 independent column constraints. -/
theorem expansion_coefficient_bound (n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    (n.choose s : ℝ) * (n.choose (95 * s) : ℝ) *
      ((96 : ℝ) * s / n) ^ (99 * s) ≤
        (expansionConstant * ((s : ℝ) / n) ^ 3) ^ s := by
  have hs95 : s ≤ 95 * s := by omega
  have ha := choose_le_exp_pow n s hs
  have hb := choose_le_exp_pow_of_le n (95 * s) s hs hs95
  have hprod := mul_le_mul ha hb (by positivity) (by positivity)
  have hbound := mul_le_mul_of_nonneg_right hprod
    (by positivity : (0 : ℝ) ≤ ((96 : ℝ) * s / n) ^ (99 * s))
  calc
    _ ≤ (Real.exp 1 * (n : ℝ) / s) ^ s *
        (Real.exp 1 * (n : ℝ) / s) ^ (95 * s) *
        ((96 : ℝ) * s / n) ^ (99 * s) := hbound
    _ = ((Real.exp 1 * (n : ℝ) / s) ^ 96 *
        ((96 : ℝ) * s / n) ^ 99) ^ s := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
      congr 2
      omega
    _ = (expansionConstant * ((s : ℝ) / n) ^ 3) ^ s := by
      congr 1
      have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hsreal : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      dsimp [expansionConstant]
      field_simp

end Submission.Obl.FixedPriceModels
