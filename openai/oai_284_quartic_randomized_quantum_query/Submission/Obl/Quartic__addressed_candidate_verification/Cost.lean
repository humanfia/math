import Submission.Obl.Quartic__addressed_candidate_verification.Bounds

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_candidate_verification

/-- A coarse polynomial bound for the conjunction algorithm at the chosen precision. -/
theorem view_query_bound (c K t S q : ℕ) (hc : 1 ≤ c)
    (hS : S ≤ c * 4 ^ t * (t + 1) ^ 2)
    (hq : (q : ℝ) ≤ (K : ℝ) * (2 * t + 4 : ℝ) *
      Real.sqrt ((2 * 4 ^ t + 40 * (t + 1) * (S + 2) : ℕ) : ℝ) *
        (20 * (t + 1) + 1 : ℝ)) :
    (q : ℝ) ≤ (10248 * c * K : ℝ) * 2 ^ t * (t + 1 : ℝ) ^ 4 := by
  have hu : 1 ≤ (t + 1 : ℝ) := by exact_mod_cast (show 1 ≤ t + 1 by omega)
  have hl : (2 * t + 4 : ℝ) ≤ 4 * (t + 1 : ℝ) := by nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
  have ha : (20 * (t + 1) + 1 : ℝ) ≤ 21 * (t + 1 : ℝ) := by linarith
  calc
    _ ≤ (K : ℝ) * (2 * t + 4 : ℝ) *
        Real.sqrt ((2 * 4 ^ t + 40 * (t + 1) * (S + 2) : ℕ) : ℝ) *
          (20 * (t + 1) + 1 : ℝ) := hq
    _ ≤ (K : ℝ) * (4 * (t + 1 : ℝ)) *
        ((122 * c : ℝ) * 2 ^ t * (t + 1 : ℝ) ^ 2) *
          (21 * (t + 1 : ℝ)) := by
      gcongr
      exact sqrt_test_count_bound c t S hc hS
    _ = _ := by ring

/-- The bit-oracle compiler's constant overhead preserves the required form. -/
theorem compiled_query_bound (c K t S qa qb Q : ℕ) (hc : 1 ≤ c)
    (hS : S ≤ c * 4 ^ t * (t + 1) ^ 2)
    (ha : qa ≤ c * (20 * (t + 1) + 1))
    (hb : (qb : ℝ) ≤ (K : ℝ) * (2 * t + 4 : ℝ) *
      Real.sqrt ((2 * 4 ^ t + 40 * (t + 1) * (S + 2) : ℕ) : ℝ) *
        (20 * (t + 1) + 1 : ℝ))
    (hQ : Q ≤ 2 * (40 * (t + 1) * qa + qb)) :
    (Q : ℝ) ≤ (2 * (840 * c + 10248 * c * K) : ℝ) *
      2 ^ t * (t + 1 : ℝ) ^ 4 := by
  have hu : 1 ≤ (t + 1 : ℝ) := by exact_mod_cast (show 1 ≤ t + 1 by omega)
  have hm : 1 ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  have hqa : (qa : ℝ) ≤ (c : ℝ) * (20 * (t + 1 : ℝ) + 1) := by exact_mod_cast ha
  have hqb := view_query_bound c K t S qb hc hS hb
  have ha' : (40 * (t + 1) : ℝ) * qa ≤
      (840 * c : ℝ) * 2 ^ t * (t + 1 : ℝ) ^ 4 := by
    calc
      _ ≤ (40 * (t + 1) : ℝ) * ((c : ℝ) * (20 * (t + 1 : ℝ) + 1)) := by gcongr
      _ ≤ (40 * (t + 1) : ℝ) * ((c : ℝ) * (21 * (t + 1 : ℝ))) := by
        gcongr
        linarith
      _ = (840 * c : ℝ) * (t + 1 : ℝ) ^ 2 := by ring
      _ ≤ (840 * c : ℝ) * 2 ^ t * (t + 1 : ℝ) ^ 4 := by
        calc
          _ = (840 * c : ℝ) * 1 * (t + 1 : ℝ) ^ 2 := by ring
          _ ≤ (840 * c : ℝ) * 2 ^ t * (t + 1 : ℝ) ^ 4 := by
            have hu4 : (t + 1 : ℝ) ^ 2 ≤ (t + 1 : ℝ) ^ 4 :=
              pow_le_pow_right₀ hu (by decide)
            gcongr
  have hQ' : (Q : ℝ) ≤ 2 * ((40 * (t + 1) : ℝ) * qa + qb) := by exact_mod_cast hQ
  nlinarith

end Submission.Obl.Quartic__addressed_candidate_verification
