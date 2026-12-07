import Mathlib

open Filter Topology

noncomputable abbrev putnam_1991_a5_solution : ℝ := 1 / 3
-- 1 / 3

private lemma putnam_1991_a5_subtype_integral_eq_real
    (y : Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) :
    (∫ x in Set.Ioo (0 : Set.Icc (0 : ℝ) 1) y, g (x : ℝ)) =
      ∫ x in Set.Ioo (0 : ℝ) (y : ℝ), g x := by
  rw [← unitInterval.measurePreserving_coe.setIntegral_image_emb unitInterval.measurableEmbedding_coe g
    (Set.Ioo (0 : Set.Icc (0 : ℝ) 1) y)]
  rw [Set.image_subtype_val_Ioo]
  simp [Set.Icc.coe_zero]
  have hsub : Set.Ioo (0 : ℝ) (y : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) y.property.2⟩
  rw [Set.inter_eq_left.mpr hsub]

private lemma putnam_1991_a5_sqrt_quartic_add_sq_le (x c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (x ^ 4 + c ^ 2) ≤ x ^ 2 + c := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - c)]

private lemma putnam_1991_a5_c_nonneg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ y - y ^ 2 := by
  nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]

private lemma putnam_1991_a5_poly_integral (y c : ℝ) :
    (∫ x in (0 : ℝ)..y, x ^ 2 + c) = y ^ 3 / 3 + y * c := by
  rw [intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_pow 2)
    intervalIntegral.intervalIntegrable_const]
  rw [integral_pow, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring_nf

private lemma putnam_1991_a5_integral_upper_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∫ x in Set.Ioo (0 : ℝ) y, Real.sqrt (x ^ 4 + (y - y ^ 2) ^ 2)) ≤
      (1 / 3 : ℝ) := by
  have hc : 0 ≤ y - y ^ 2 := putnam_1991_a5_c_nonneg y hy0 hy1
  have hset :
      (∫ x in Set.Ioo (0 : ℝ) y, Real.sqrt (x ^ 4 + (y - y ^ 2) ^ 2)) =
        ∫ x in (0 : ℝ)..y, Real.sqrt (x ^ 4 + (y - y ^ 2) ^ 2) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy0]
  rw [hset]
  have hmono :
      (∫ x in (0 : ℝ)..y, Real.sqrt (x ^ 4 + (y - y ^ 2) ^ 2)) ≤
        ∫ x in (0 : ℝ)..y, x ^ 2 + (y - y ^ 2) := by
    refine intervalIntegral.integral_mono_on hy0 ?_ ?_ ?_
    · exact Continuous.intervalIntegrable (by fun_prop) 0 y
    · exact (intervalIntegral.intervalIntegrable_pow 2).add intervalIntegral.intervalIntegrable_const
    · intro x _
      exact putnam_1991_a5_sqrt_quartic_add_sq_le x (y - y ^ 2) hc
  calc
    (∫ x in (0 : ℝ)..y, Real.sqrt (x ^ 4 + (y - y ^ 2) ^ 2))
        ≤ ∫ x in (0 : ℝ)..y, x ^ 2 + (y - y ^ 2) := hmono
    _ = y ^ 3 / 3 + y * (y - y ^ 2) := putnam_1991_a5_poly_integral y (y - y ^ 2)
    _ ≤ (1 / 3 : ℝ) := by
      nlinarith [sq_nonneg (1 - y), hy0, hy1]

private lemma putnam_1991_a5_integrand_one (x : ℝ) :
    Real.sqrt (x ^ 4 + ((1 : ℝ) - 1 ^ 2) ^ 2) = x ^ 2 := by
  rw [show ((1 : ℝ) - 1 ^ 2) = 0 by norm_num]
  rw [show x ^ 4 + 0 ^ 2 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x)]

private lemma putnam_1991_a5_integral_at_one :
    (∫ x in Set.Ioo (0 : ℝ) 1, Real.sqrt (x ^ 4 + ((1 : ℝ) - 1 ^ 2) ^ 2)) =
      (1 / 3 : ℝ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  conv_lhs =>
    congr
    intro x
    rw [putnam_1991_a5_integrand_one x]
  rw [integral_pow]
  norm_num

/--
Find the maximum value of $\int_0^y \sqrt{x^4+(y-y^2)^2}\,dx$ for $0 \leq y \leq 1$.
-/
theorem putnam_1991_a5
  (f : Set.Icc (0 : ℝ) 1 → ℝ)
  (hf : ∀ y : Set.Icc 0 1, f y = ∫ x in Set.Ioo 0 y, Real.sqrt (x ^ 4 + (y - y ^ 2) ^ 2)) :
  IsGreatest (f '' (Set.Icc 0 1)) putnam_1991_a5_solution :=
by
  rw [putnam_1991_a5_solution]
  constructor
  · let one : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    refine ⟨one, ?_, ?_⟩
    · simp [one]
    · rw [hf one]
      rw [putnam_1991_a5_subtype_integral_eq_real one
        (fun x : ℝ => Real.sqrt (x ^ 4 + ((one : ℝ) - (one : ℝ) ^ 2) ^ 2))]
      exact putnam_1991_a5_integral_at_one
  · intro z hz
    rcases hz with ⟨y, _, rfl⟩
    rw [hf y]
    rw [putnam_1991_a5_subtype_integral_eq_real y
      (fun x : ℝ => Real.sqrt (x ^ 4 + ((y : ℝ) - (y : ℝ) ^ 2) ^ 2))]
    exact putnam_1991_a5_integral_upper_bound (y : ℝ) y.property.1 y.property.2
