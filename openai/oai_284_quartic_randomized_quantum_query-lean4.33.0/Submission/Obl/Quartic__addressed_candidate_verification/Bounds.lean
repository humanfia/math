import Mathlib

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_candidate_verification

/-- The number of exact tests is one exponential factor times a polynomial. -/
theorem test_count_bound (c t S : ℕ) (hc : 1 ≤ c)
    (hS : S ≤ c * 4 ^ t * (t + 1) ^ 2) :
    2 * 4 ^ t + 40 * (t + 1) * (S + 2) ≤
      122 * c * 4 ^ t * (t + 1) ^ 3 := by
  have hm : 1 ≤ 4 ^ t := one_le_pow₀ (by decide : 1 ≤ (4 : ℕ))
  have hu : 1 ≤ t + 1 := by omega
  have hu2 : 1 ≤ (t + 1) ^ 2 := one_le_pow₀ hu
  have hum : 1 ≤ c * 4 ^ t * (t + 1) ^ 2 := by
    calc
      1 = 1 * 1 * 1 := by norm_num
      _ ≤ c * 4 ^ t * (t + 1) ^ 2 := by gcongr
  have hleft : 2 * 4 ^ t ≤ 2 * c * 4 ^ t * (t + 1) ^ 3 := by
    have hone : 1 ≤ (t + 1) ^ 3 := one_le_pow₀ hu
    calc
      2 * 4 ^ t = 2 * 1 * 4 ^ t * 1 := by ring
      _ ≤ 2 * c * 4 ^ t * (t + 1) ^ 3 := by gcongr
  have hright : 80 * (t + 1) ≤ 80 * c * 4 ^ t * (t + 1) ^ 3 := by
    have hunit : t + 1 ≤ c * 4 ^ t * (t + 1) ^ 3 := by
      calc
        t + 1 = 1 * (t + 1) := by omega
        _ ≤ (c * 4 ^ t * (t + 1) ^ 2) * (t + 1) :=
          Nat.mul_le_mul_right (t + 1) hum
        _ = c * 4 ^ t * (t + 1) ^ 3 := by ring
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 80 hunit
  calc
    _ ≤ 2 * 4 ^ t + 40 * (t + 1) * (c * 4 ^ t * (t + 1) ^ 2 + 2) := by
      gcongr
    _ = 2 * 4 ^ t + 40 * c * 4 ^ t * (t + 1) ^ 3 + 80 * (t + 1) := by ring
    _ ≤ 2 * c * 4 ^ t * (t + 1) ^ 3 +
        40 * c * 4 ^ t * (t + 1) ^ 3 + 80 * c * 4 ^ t * (t + 1) ^ 3 :=
      Nat.add_le_add (Nat.add_le_add_right hleft _) hright
    _ = _ := by ring

/-- A convenient polynomial upper bound on the square root in conjunction search. -/
theorem sqrt_test_count_bound (c t S : ℕ) (hc : 1 ≤ c)
    (hS : S ≤ c * 4 ^ t * (t + 1) ^ 2) :
    Real.sqrt ((2 * 4 ^ t + 40 * (t + 1) * (S + 2) : ℕ) : ℝ) ≤
      (122 * c : ℝ) * 2 ^ t * (t + 1 : ℝ) ^ 2 := by
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  have hu : 1 ≤ (t + 1 : ℝ) := by exact_mod_cast (show 1 ≤ t + 1 by omega)
  have hm : 0 ≤ (2 : ℝ) ^ t := by positivity
  have hk : ((2 * 4 ^ t + 40 * (t + 1) * (S + 2) : ℕ) : ℝ) ≤
      122 * (c : ℝ) * (4 : ℝ) ^ t * (t + 1 : ℝ) ^ 3 := by
    exact_mod_cast test_count_bound c t S hc hS
  have hsquare : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num, pow_two] using (mul_pow (2 : ℝ) 2 t)
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      _ ≤ 122 * (c : ℝ) * 4 ^ t * (t + 1 : ℝ) ^ 3 := hk
      _ ≤ (122 * (c : ℝ)) ^ 2 * 4 ^ t * (t + 1 : ℝ) ^ 4 := by
        have hc2 : 122 * (c : ℝ) ≤ (122 * (c : ℝ)) ^ 2 := by nlinarith
        have hu4 : (t + 1 : ℝ) ^ 3 ≤ (t + 1 : ℝ) ^ 4 := by
          exact pow_le_pow_right₀ hu (by decide)
        gcongr
      _ = _ := by rw [hsquare]; ring

/-- The fixed precision dominates the logarithmic number of verification rounds. -/
theorem precision_power_bound (t T : ℕ) (hT : T ≤ 2000 * (t + 1)) :
    1000 * T * (40 * (t + 1)) ≤ 4 ^ (20 * (t + 1)) := by
  have hu : (t + 1) ^ 2 ≤ 4 ^ (t + 1) := by
    clear hT T
    induction t with
    | zero => norm_num
    | succ t ih =>
      calc
        (t + 1 + 1) ^ 2 ≤ 4 * (t + 1) ^ 2 := by ring_nf; omega
        _ ≤ 4 * 4 ^ (t + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (t + 1 + 1) := by ring
  calc
    _ ≤ 80000000 * (t + 1) ^ 2 := by nlinarith
    _ ≤ 4 ^ 14 * 4 ^ (t + 1) := by nlinarith
    _ = 4 ^ (t + 1 + 14) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)

/-- Decoding all answer bits at this precision loses at most the target error. -/
theorem address_error_bound (t T : ℕ) (hTpos : 1 ≤ T)
    (hT : T ≤ 2000 * (t + 1)) :
    (40 * (t + 1) : ℝ) * (1 / 4 : ℝ) ^ (20 * (t + 1)) ≤
      1 / (1000 * (T : ℝ)) := by
  have hpow : 0 < (4 : ℝ) ^ (20 * (t + 1)) := by positivity
  have hden : 0 < 1000 * (T : ℝ) := by exact_mod_cast (show 0 < 1000 * T by omega)
  have hp : (1000 * (T : ℝ)) * (40 * (t + 1) : ℝ) ≤
      (4 : ℝ) ^ (20 * (t + 1)) := by
    exact_mod_cast precision_power_bound t T hT
  have hdiv : (40 * (t + 1) : ℝ) / 4 ^ (20 * (t + 1)) ≤ 1 / (1000 * (T : ℝ)) :=
    (div_le_div_iff₀ hpow hden).mpr (by nlinarith [hp])
  simpa only [one_div_pow, div_eq_mul_inv, one_mul, inv_pow] using hdiv

end Submission.Obl.Quartic__addressed_candidate_verification
