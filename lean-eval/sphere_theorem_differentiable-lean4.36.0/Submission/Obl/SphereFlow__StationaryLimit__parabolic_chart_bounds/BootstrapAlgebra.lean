import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.HessianDamping

/-! Algebra for the Bernstein quantity `(A + lowerJet) * nextJet`. -/

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

/-- A cubic term can be absorbed by a positive quartic with a constant loss. -/
theorem absorb_cubic {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → C * (1 + x ^ 3) ≤ B + ε * x ^ 4 := by
  let R := max 1 (C / ε)
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  refine ⟨C * (1 + R ^ 3), by positivity, ?_⟩
  intro x hx
  by_cases hxr : x ≤ R
  · have hp := pow_le_pow_left₀ hx hxr 3
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hp 1) hC
    have ht : 0 ≤ ε * x ^ 4 := by positivity
    linarith
  · have hRx : C / ε ≤ x := (le_max_right _ _).trans (le_of_not_ge hxr)
    have hCx : C ≤ ε * x := by
      have h := (div_le_iff₀ hε).mp hRx
      linarith
    have hm := mul_le_mul_of_nonneg_right hCx (show 0 ≤ x ^ 3 by positivity)
    have hconst : C ≤ C * (1 + R ^ 3) := by nlinarith [mul_nonneg hC (pow_nonneg hR 3)]
    nlinarith

/-- The negative next-jet term in the lower evolution supplies quadratic
damping for the product, absorbing the cross term and the cubic source. -/
theorem bernstein_product_damping {C M c : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ A B d : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < d ∧
      ∀ p q r P Q G : ℝ, 0 ≤ p → p ≤ M → 0 ≤ q → 0 ≤ r →
      P ≤ C - c * q → Q ≤ C * (1 + q * Real.sqrt q) - c * r →
      G ≤ C * q * Real.sqrt r →
      (A + p) * Q + q * P + G ≤ B - d * ((A + p) * q) ^ 2 := by
  let A := 1 + C ^ 2 / (2 * c * c)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAc : c * A = c + C ^ 2 / (2 * c) := by
    dsimp [A]
    field_simp
    <;> ring
  let H := (A + M) * C + C
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨B, hB, hb⟩ := absorb_cubic hH (show 0 < c / 4 by positivity)
  let d := c / (4 * (A + M) ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨A, B, d, hA, hB, hd, ?_⟩
  intro p q r P Q G hp hpM hq hr hP hQ hG
  have hAp : 0 ≤ A + p := by positivity
  have hCQ : 0 ≤ C * (1 + q * Real.sqrt q) := by positivity
  have hQmul := mul_le_mul_of_nonneg_left hQ hAp
  have hPmul := mul_le_mul_of_nonneg_left hP hq
  have hQsrc := mul_le_mul_of_nonneg_right (add_le_add_left hpM A) hCQ
  have hcross := young_product C (Real.sqrt r) q (show 0 < c / 2 by positivity)
  rw [Real.sq_sqrt hr] at hcross
  have hden : C ^ 2 / (4 * (c / 2)) = C ^ 2 / (2 * c) := by congr 1; ring
  rw [hden] at hcross
  have hAr := mul_le_mul_of_nonneg_right (show C ^ 2 / (2 * c) ≤ c * A by linarith) hr
  have hpr : 0 ≤ c * p * r := by positivity
  have hpre : (A + p) * Q + q * P + G ≤
      (A + M) * C * (1 + q * Real.sqrt q) + C * q - c / 2 * q ^ 2 := by
    nlinarith only [hQmul, hPmul, hQsrc, hcross, hAr, hpr, hG]
  have hsqrt := Real.sqrt_nonneg q
  have hsqrt2 := Real.sq_sqrt hq
  have hqcube : q ≤ 1 + q * Real.sqrt q := by
    have h := (powers_le_one_add_cube hsqrt).2
    have he : Real.sqrt q ^ 3 = q * Real.sqrt q := by rw [pow_succ, hsqrt2]
    rw [he] at h
    linarith
  have hql := mul_le_mul_of_nonneg_left hqcube hC
  have hHbound := hb (Real.sqrt q) hsqrt
  have hcube : Real.sqrt q ^ 3 = q * Real.sqrt q := by rw [pow_succ, hsqrt2]
  have hfour : Real.sqrt q ^ 4 = q ^ 2 := by
    calc _ = (Real.sqrt q ^ 2) ^ 2 := by ring
         _ = q ^ 2 := by rw [hsqrt2]
  rw [hcube, hfour] at hHbound
  have hraw : (A + p) * Q + q * P + G ≤ B - c / 4 * q ^ 2 := by
    dsimp [H] at hHbound
    nlinarith only [hpre, hql, hHbound]
  have hprod : ((A + p) * q) ^ 2 ≤ (A + M) ^ 2 * q ^ 2 := by
    have h := pow_le_pow_left₀ hAp (by linarith : A + p ≤ A + M) 2
    have hm := mul_le_mul_of_nonneg_right h (sq_nonneg q)
    simpa [mul_pow] using hm
  have hprod' := mul_le_mul_of_nonneg_left hprod hd.le
  have he : d * ((A + M) ^ 2 * q ^ 2) = c / 4 * q ^ 2 := by
    dsimp [d]
    field_simp
  rw [he] at hprod'
  linarith only [hraw, hprod']

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
