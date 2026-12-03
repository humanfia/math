import Mathlib

open Polynomial

private lemma putnam_1967_a3_eval_eq
    {P : Polynomial ℤ} (hdeg : P.degree = 2) (x : ℝ) :
    aeval x P = (P.coeff 0 : ℝ) + (P.coeff 1 : ℝ) * x + (P.coeff 2 : ℝ) * x ^ 2 := by
  have hnat : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hlt : P.natDegree < 3 := by omega
  rw [Polynomial.aeval_eq_sum_range' (p := P) hlt x]
  norm_num [Finset.sum_range_succ, pow_succ]

private lemma putnam_1967_a3_no_small
    (a c b : ℤ) (ha0 : 0 < a) (ha4 : a < 5) (hc0 : 0 < c) (hca : c < a)
    (hb0 : 0 < b) (hpos1 : 0 < a - b + c) (hdisc : 4 * a * c < b ^ 2) : False := by
  have hb_le : b ≤ a + c - 1 := by omega
  have ha_le4 : a ≤ 4 := by omega
  have hb_pos_upper : 0 ≤ a + c - 1 := by omega
  have hb_nonneg : 0 ≤ b := by omega
  have hsq_le : b ^ 2 ≤ (a + c - 1) ^ 2 := by nlinarith
  have hquad : (a + c - 1) ^ 2 ≤ 4 * a * c := by
    nlinarith [sq_nonneg (a - c - 1), sq_nonneg (a - c + 1)]
  nlinarith

private lemma putnam_1967_a3_ge_five
    {a : ℤ} {P : Polynomial ℤ} {r s : ℝ}
    (hdeg : P.degree = 2)
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hrs : r ≠ s)
    (hrootr : aeval r P = 0) (hroots : aeval s P = 0)
    (hcoeff : P.coeff 2 = a) (ha : a > 0) :
    5 ≤ a := by
  by_contra hnot
  have ha_lt5 : a < 5 := by omega
  let A : ℝ := (a : ℝ)
  let B : ℝ := (P.coeff 1 : ℝ)
  let Cc : ℝ := (P.coeff 0 : ℝ)
  let b : ℤ := -P.coeff 1
  let c : ℤ := P.coeff 0
  have hApos : 0 < A := by
    dsimp [A]
    exact_mod_cast ha
  have hr_eval : Cc + B * r + A * r ^ 2 = 0 := by
    rw [putnam_1967_a3_eval_eq hdeg r] at hrootr
    simpa [A, B, Cc, hcoeff] using hrootr
  have hs_eval : Cc + B * s + A * s ^ 2 = 0 := by
    rw [putnam_1967_a3_eval_eq hdeg s] at hroots
    simpa [A, B, Cc, hcoeff] using hroots
  have hsum_zero : A * (r + s) + B = 0 := by
    have hprod : (r - s) * (A * (r + s) + B) = 0 := by
      nlinarith [hr_eval, hs_eval]
    have hrs_sub : r - s ≠ 0 := sub_ne_zero.mpr hrs
    rcases mul_eq_zero.mp hprod with hleft | hright
    · exact (hrs_sub hleft).elim
    · exact hright
  have hB : B = -A * (r + s) := by linarith
  have hC : Cc = A * r * s := by nlinarith [hr_eval, hB]
  have hb_cast : (b : ℝ) = A * (r + s) := by
    dsimp [b]
    rw [Int.cast_neg]
    change -((P.coeff 1 : ℝ)) = A * (r + s)
    rw [show (P.coeff 1 : ℝ) = B by rfl, hB]
    ring
  have hc_cast : (c : ℝ) = A * r * s := by
    dsimp [c, Cc] at hC ⊢
    exact hC
  have hb0 : 0 < b := by
    have hb0r : (0 : ℝ) < (b : ℝ) := by
      rw [hb_cast]
      exact mul_pos hApos (add_pos hr0 hs0)
    exact_mod_cast hb0r
  have hc0 : 0 < c := by
    have hc0r : (0 : ℝ) < (c : ℝ) := by
      rw [hc_cast]
      exact mul_pos (mul_pos hApos hr0) hs0
    exact_mod_cast hc0r
  have hc_lt_a : c < a := by
    have hrs_lt_one : r * s < 1 := by
      nlinarith [mul_lt_mul_of_pos_left hs1 hr0]
    have hcr : (c : ℝ) < (a : ℝ) := by
      rw [hc_cast]
      dsimp [A]
      nlinarith [hApos, hrs_lt_one]
    exact_mod_cast hcr
  have hpos1 : 0 < a - b + c := by
    have hpos1r : (0 : ℝ) < ((a - b + c : ℤ) : ℝ) := by
      have hone : ((a - b + c : ℤ) : ℝ) = A * (1 - r) * (1 - s) := by
        dsimp [A]
        rw [show ((a - b + c : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) + (c : ℝ) by norm_num]
        rw [hb_cast, hc_cast]
        ring
      rw [hone]
      exact mul_pos (mul_pos hApos (sub_pos.mpr hr1)) (sub_pos.mpr hs1)
    exact_mod_cast hpos1r
  have hdisc : 4 * a * c < b ^ 2 := by
    have hdiscr : ((4 * a * c : ℤ) : ℝ) < ((b ^ 2 : ℤ) : ℝ) := by
      rw [show ((4 * a * c : ℤ) : ℝ) = 4 * (a : ℝ) * (c : ℝ) by norm_num]
      rw [show ((b ^ 2 : ℤ) : ℝ) = (b : ℝ) ^ 2 by norm_num]
      rw [hb_cast, hc_cast]
      dsimp [A]
      have hdelta : 0 < ((a : ℝ) * (r + s)) ^ 2 - 4 * (a : ℝ) * ((a : ℝ) * r * s) := by
        rw [show ((a : ℝ) * (r + s)) ^ 2 - 4 * (a : ℝ) * ((a : ℝ) * r * s) =
            (a : ℝ) ^ 2 * (r - s) ^ 2 by ring]
        exact mul_pos (sq_pos_of_ne_zero (ne_of_gt hApos))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hrs))
      nlinarith
    exact_mod_cast hdiscr
  exact putnam_1967_a3_no_small a c b ha ha_lt5 hc0 hc_lt_a hb0 hpos1 hdisc

private lemma putnam_1967_a3_five_mem :
    ((5 : ℕ) : ℤ) ∈
      {a | ∃ P : Polynomial ℤ,
        P.degree = 2 ∧
        (∃ z1 z2 : Set.Ioo (0 : ℝ) 1, z1 ≠ z2 ∧ aeval (z1 : ℝ) P = 0 ∧ aeval (z2 : ℝ) P = 0) ∧
        P.coeff 2 = a ∧ a > 0} := by
  refine ⟨C (5 : ℤ) * X ^ 2 + C (-5 : ℤ) * X + C (1 : ℤ), ?_, ?_, ?_, by norm_num⟩
  · exact Polynomial.degree_quadratic (by norm_num : (5 : ℤ) ≠ 0)
  · let r1 : ℝ := (5 - Real.sqrt 5) / 10
    let r2 : ℝ := (5 + Real.sqrt 5) / 10
    have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt_lt_five : Real.sqrt 5 < 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hsqrt_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    refine ⟨⟨r1, ?_⟩, ⟨r2, ?_⟩, ?_, ?_, ?_⟩
    · constructor <;> dsimp [r1] <;> nlinarith
    · constructor <;> dsimp [r2] <;> nlinarith
    · intro h
      have : r1 = r2 := Subtype.ext_iff.mp h
      dsimp [r1, r2] at this
      nlinarith [hsqrt_pos]
    · dsimp [r1]
      norm_num [aeval_def]
      nlinarith [hsqrt_sq]
    · dsimp [r2]
      norm_num [aeval_def]
      nlinarith [hsqrt_sq]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]
    rw [Polynomial.coeff_C_ne_zero (a := (1 : ℤ)) (n := 2) (by norm_num)]
    norm_num

abbrev putnam_1967_a3_solution : ℕ := 5
-- 5
/--
Consider polynomial forms $ax^2-bx+c$ with integer coefficients which have two distinct zeros in the open interval $0< x<1$. Exhibit with a proof the least positive integer value of $a$ for which such a polynomial exists.
-/
theorem putnam_1967_a3 :
    IsLeast
      {a | ∃ P : Polynomial ℤ,
        P.degree = 2 ∧
        (∃ z1 z2 : Set.Ioo (0 : ℝ) 1, z1 ≠ z2 ∧ aeval (z1 : ℝ) P = 0 ∧ aeval (z2 : ℝ) P = 0) ∧
        P.coeff 2 = a ∧ a > 0}
      putnam_1967_a3_solution :=
by
  constructor
  · simpa [putnam_1967_a3_solution] using putnam_1967_a3_five_mem
  · rintro a ⟨P, hdeg, ⟨z1, z2, hz_ne, hz1, hz2⟩, hcoeff, ha⟩
    have hz_ne' : (z1 : ℝ) ≠ (z2 : ℝ) := by
      intro h
      exact hz_ne (Subtype.ext h)
    simpa [putnam_1967_a3_solution] using
      putnam_1967_a3_ge_five hdeg z1.property.1 z1.property.2 z2.property.1 z2.property.2
        hz_ne' hz1 hz2 hcoeff ha
