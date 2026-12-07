import Mathlib

namespace Submission.Obl.Forrelation__tree_fourier_decay

open scoped BigOperators

/-- Group an even-length sum into consecutive pairs. -/
theorem sum_range_pairs (q : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (2 * q), f j) =
      ∑ j ∈ Finset.range q, (f (2 * j) + f (2 * j + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- The odd terms cancel when the two signs are averaged. -/
theorem even_binomial (q : ℕ) (x y : ℝ) :
    ((x + y) ^ (2 * q) + (x - y) ^ (2 * q)) / 2 =
      ∑ j ∈ Finset.range (q + 1),
        x ^ (2 * j) * y ^ (2 * (q - j)) * ((2 * q).choose (2 * j) : ℝ) := by
  rw [add_pow, sub_pow, ← Finset.sum_add_distrib, Finset.sum_div]
  rw [Finset.sum_range_succ, sum_range_pairs, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjq : j ≤ q := (Finset.mem_range.mp hj).le
    have hsub : 2 * q - 2 * j = 2 * (q - j) := by omega
    have he : (-1 : ℝ) ^ (2 * j + 2 * q) = 1 := by
      rw [show 2 * j + 2 * q = 2 * (j + q) by omega, pow_mul]
      norm_num
    have ho : (-1 : ℝ) ^ (2 * j + 1 + 2 * q) = -1 := by
      rw [show 2 * j + 1 + 2 * q = 2 * (j + q) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [he, ho, hsub]
    ring
  · simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [show 2 * q + 2 * q = 2 * (q + q) by omega, pow_mul]
    norm_num

/-- A deliberately loose, polynomial-in-the-moment smoothness bound. -/
theorem even_moment_le (q : ℕ) (x y : ℝ) :
    ((x + y) ^ (2 * q) + (x - y) ^ (2 * q)) / 2 ≤
      (x ^ 2 + (2 * q : ℝ) ^ 2 * y ^ 2) ^ q := by
  rw [even_binomial, add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : ((2 * q).choose (2 * j) : ℝ) ≤
      (q.choose j : ℝ) * (2 * q : ℝ) ^ (2 * (q - j)) := by
    -- Use symmetry so the small exponent is on the second binomial factor.
    rw [← Nat.choose_symm (Nat.mul_le_mul_left 2 hjq)]
    rw [show 2 * q - 2 * j = 2 * (q - j) by omega]
    have h₁ : ((2 * q).choose (2 * (q - j)) : ℝ) ≤
        (2 * q : ℝ) ^ (2 * (q - j)) := by exact_mod_cast Nat.choose_le_pow (2 * q) (2 * (q - j))
    have h₂ : (1 : ℝ) ≤ q.choose j := by exact_mod_cast Nat.choose_pos hjq
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * q) (2 * (q - j))]
  have hx : 0 ≤ x ^ (2 * j) * y ^ (2 * (q - j)) := by
    rw [pow_mul, pow_mul]
    positivity
  have h := mul_le_mul_of_nonneg_left hchoose hx
  convert h using 1
  simp only [mul_pow, ← pow_mul]
  ring

/-- Weighted convexity with the weights tailored to a depth budget. -/
theorem weighted_add_pow (q : ℕ) {D a b : ℝ} (hD : 0 < D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (q + 1) ≤ (1 + 1 / D) ^ q * a ^ (q + 1) +
      (D + 1) ^ q * b ^ (q + 1) := by
  have hD1 : 0 < D + 1 := by positivity
  have hc := (convexOn_pow (𝕜 := ℝ) (q + 1)).2
    (show 0 ≤ a * (D + 1) / D by positivity)
    (show 0 ≤ b * (D + 1) by positivity)
    (show 0 ≤ D / (D + 1) by positivity)
    (show 0 ≤ 1 / (D + 1) by positivity)
    (show D / (D + 1) + 1 / (D + 1) = 1 by field_simp)
  simp only [smul_eq_mul] at hc
  have hleft : D / (D + 1) * (a * (D + 1) / D) +
      1 / (D + 1) * (b * (D + 1)) = a + b := by field_simp
  rw [hleft] at hc
  have hr : D / (D + 1) * (a * (D + 1) / D) ^ (q + 1) +
      1 / (D + 1) * (b * (D + 1)) ^ (q + 1) =
      (1 + 1 / D) ^ q * a ^ (q + 1) + (D + 1) ^ q * b ^ (q + 1) := by
    rw [show 1 + 1 / D = (D + 1) / D by field_simp]
    simp only [mul_pow, div_pow, pow_succ]
    field_simp
  rw [hr] at hc
  exact hc

/-- The scalar estimate in the form used by the coefficient potential. -/
theorem even_moment_weighted {q : ℕ} (hq : 0 < q) {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    ((x + y) ^ (2 * q) + (x - y) ^ (2 * q)) / 2 ≤
      (1 + 1 / D) ^ (q - 1) * x ^ (2 * q) +
      ((D + 1) ^ (q - 1) * (2 * q : ℝ) ^ (2 * q)) * y ^ (2 * q) := by
  have h := weighted_add_pow (q - 1) hD (sq_nonneg x)
    (mul_nonneg (sq_nonneg (2 * q : ℝ)) (sq_nonneg y))
  rw [Nat.sub_add_cancel hq] at h
  refine (even_moment_le q x y).trans ?_
  simpa only [mul_pow, ← pow_mul, mul_assoc] using h

/-- Concavity of the nonnegative q-th root, for two equal weights. -/
theorem root_average_le {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (q : ℝ)⁻¹ + b ^ (q : ℝ)⁻¹) / 2 ≤ ((a + b) / 2) ^ (q : ℝ)⁻¹ := by
  have h := (convexOn_pow (𝕜 := ℝ) q).2
    (Real.rpow_nonneg ha ((q : ℝ)⁻¹)) (Real.rpow_nonneg hb ((q : ℝ)⁻¹))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, Real.rpow_inv_natCast_pow ha (Nat.ne_of_gt hq),
    Real.rpow_inv_natCast_pow hb (Nat.ne_of_gt hq)] at h
  have hp : 0 ≤ (a ^ (q : ℝ)⁻¹ + b ^ (q : ℝ)⁻¹) / 2 := by positivity
  rw [show 1 / 2 * a ^ (q : ℝ)⁻¹ + 1 / 2 * b ^ (q : ℝ)⁻¹ =
    (a ^ (q : ℝ)⁻¹ + b ^ (q : ℝ)⁻¹) / 2 by ring] at h
  have hm := Real.rpow_le_rpow (pow_nonneg hp q) h (by positivity : 0 ≤ (q : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hp (Nat.ne_of_gt hq)] at hm
  convert hm using 1
  congr 1
  ring

end Submission.Obl.Forrelation__tree_fourier_decay
