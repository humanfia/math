import Submission.Obl.FixedPriceModels.PermutationCounts
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Numerical bounds in the expansion union bound. -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators

lemma descFactorial_ratio_le_pow (n c s : ℕ) (hc : c ≤ n) :
    (c.descFactorial s : ℝ) / n.descFactorial s ≤ ((c : ℝ) / n) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      by_cases hs : s + 1 ≤ c
      · have hsc : s ≤ c := by omega
        have hsn : s < n := by omega
        have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hns : (0 : ℝ) < n - s := sub_pos.mpr (by exact_mod_cast hsn)
        have hr : ((c : ℝ) - s) / (n - s) ≤ (c : ℝ) / n := by
          rw [div_le_div_iff₀ hns hn]
          have hc' : (c : ℝ) ≤ n := by exact_mod_cast hc
          have hmul := mul_le_mul_of_nonneg_right hc' (show (0 : ℝ) ≤ s by positivity)
          nlinarith
        simp only [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hsc,
          Nat.cast_sub hsn.le]
        rw [mul_div_mul_comm]
        calc
          _ ≤ ((c : ℝ) / n) * ((c : ℝ) / n) ^ s :=
            mul_le_mul hr ih (by positivity) (by positivity)
          _ = ((c : ℝ) / n) ^ (s + 1) := by rw [pow_succ']
      · rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero, zero_div]
        positivity

/-- The standard exponential upper bound on binomial coefficients. -/
lemma choose_le_exp_pow (n s : ℕ) (hs : 0 < s) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * n / s) ^ s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc
    (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := Nat.choose_le_pow_div s n
    _ = ((n : ℝ) / s) ^ s * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((n : ℝ) / s) ^ s * Real.exp s :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s) (by positivity)
    _ = (Real.exp 1 * n / s) ^ s := by
      have he : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
        simpa using Real.exp_nat_mul 1 s
      rw [he, ← mul_pow]
      congr 1
      ring

/-- Sampling without replacement is bounded by sampling with replacement. -/
lemma probability_mapsTo_le {S V : Type*} [Fintype S] [Fintype V]
    [DecidableEq S] [DecidableEq V] (a : S ↪ V) (C : Finset V) :
    probability (fun σ : Equiv.Perm V => ∀ x, σ (a x) ∈ C) ≤
      ((C.card : ℝ) / Fintype.card V) ^ Fintype.card S := by
  rw [probability_mapsTo a C]
  exact descFactorial_ratio_le_pow _ _ _ (Finset.card_le_univ C)

end Submission.Obl.FixedPriceModels
