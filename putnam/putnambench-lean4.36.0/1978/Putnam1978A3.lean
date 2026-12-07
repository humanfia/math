import Mathlib

open Set Polynomial MeasureTheory

private lemma putnam_1978_a3_eval
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    (x : ℝ) :
    p.eval x = 2 * x ^ 6 + 4 * x ^ 5 + 3 * x ^ 4 + 5 * x ^ 3 + 3 * x ^ 2 + 4 * x + 2 := by
  rw [hp]
  simp
  ring

private lemma putnam_1978_a3_eval_pos_of_nonneg
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < p.eval x := by
  rw [putnam_1978_a3_eval p hp x]
  positivity

private lemma putnam_1978_a3_eval_inv
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    {x : ℝ} (hx : x ≠ 0) :
    p.eval x⁻¹ = p.eval x / x ^ 6 := by
  rw [putnam_1978_a3_eval p hp x⁻¹, putnam_1978_a3_eval p hp x]
  field_simp [hx]
  ring

private lemma putnam_1978_a3_eval_ge_leading
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    {x : ℝ} (hx : 0 ≤ x) :
    2 * x ^ 6 ≤ p.eval x := by
  rw [putnam_1978_a3_eval p hp x]
  have h5 : 0 ≤ 4 * x ^ 5 := by positivity
  have h4 : 0 ≤ 3 * x ^ 4 := by positivity
  have h3 : 0 ≤ 5 * x ^ 3 := by positivity
  have h2 : 0 ≤ 3 * x ^ 2 := by positivity
  have h1 : 0 ≤ 4 * x := by positivity
  nlinarith

private lemma putnam_1978_a3_integrand_bound
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    {x : ℝ} (hx1 : 1 < x) {n : ℕ} (hn : n ≤ 4) :
    ‖x ^ n / p.eval x‖ ≤ (1 / 2 : ℝ) * x ^ (-2 : ℝ) := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx1.le
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1.le
  have hp_pos : 0 < p.eval x := putnam_1978_a3_eval_pos_of_nonneg p hp hx0
  have hden : 2 * x ^ 6 ≤ p.eval x := putnam_1978_a3_eval_ge_leading p hp hx0
  have hnum : x ^ n ≤ x ^ 4 := pow_le_pow_right₀ hx1.le hn
  have hnonneg : 0 ≤ x ^ n / p.eval x := div_nonneg (pow_nonneg hx0 n) hp_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc
    x ^ n / p.eval x ≤ x ^ 4 / (2 * x ^ 6) := by
      exact div_le_div₀ (pow_nonneg hx0 4) hnum (by positivity) hden
    _ = (1 / 2 : ℝ) * x ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hx0, Real.rpow_two]
      field_simp [(ne_of_gt hxpos)]

private lemma putnam_1978_a3_continuousOn_Icc
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    (n : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ n / p.eval x) (Icc 0 1) := by
  intro x hx
  have hp0 : p.eval x ≠ 0 := (putnam_1978_a3_eval_pos_of_nonneg p hp hx.1).ne'
  fun_prop (disch := exact hp0)

private lemma putnam_1978_a3_continuousOn_Ioi_one
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    (n : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ n / p.eval x) (Ioi 1) := by
  intro x hx
  have hp0 : p.eval x ≠ 0 :=
    (putnam_1978_a3_eval_pos_of_nonneg p hp (le_trans zero_le_one hx.le)).ne'
  fun_prop (disch := exact hp0)

private lemma putnam_1978_a3_integrable
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    (n : ℕ) (hn : n ≤ 4) :
    IntegrableOn (fun x : ℝ => x ^ n / p.eval x) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · exact (putnam_1978_a3_continuousOn_Icc p hp n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * x ^ (-2 : ℝ)) (Ioi 1) := by
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 1)).const_mul _
    refine Integrable.mono' hdom ?_ ?_
    · exact (putnam_1978_a3_continuousOn_Ioi_one p hp n).aestronglyMeasurable
        (μ := volume) measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact putnam_1978_a3_integrand_bound p hp hx hn

private lemma putnam_1978_a3_integral_three_eq_one
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3) :
    (∫ x in Ioi (0 : ℝ), x ^ 3 / p.eval x) =
      ∫ y in Ioi (0 : ℝ), y ^ 1 / p.eval y := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => y ^ 1 / p.eval y)
    (by norm_num : ((-1 : ℝ) ≠ 0))
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxne : x ≠ 0 := ne_of_gt hx
  simp only [smul_eq_mul]
  rw [show ((-1 : ℝ) - 1) = -2 by norm_num]
  rw [show x ^ (-2 : ℝ) = (x ^ 2)⁻¹ by
    rw [Real.rpow_neg (le_of_lt hx), Real.rpow_two]]
  rw [show x ^ (-1 : ℝ) = x⁻¹ by
    rw [Real.rpow_neg (le_of_lt hx), Real.rpow_one]]
  rw [putnam_1978_a3_eval_inv p hp hxne]
  field_simp [hxne]
  ring

private lemma putnam_1978_a3_integral_four_eq_zero
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3) :
    (∫ x in Ioi (0 : ℝ), x ^ 4 / p.eval x) =
      ∫ y in Ioi (0 : ℝ), y ^ 0 / p.eval y := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => y ^ 0 / p.eval y)
    (by norm_num : ((-1 : ℝ) ≠ 0))
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxne : x ≠ 0 := ne_of_gt hx
  simp only [smul_eq_mul]
  rw [show ((-1 : ℝ) - 1) = -2 by norm_num]
  rw [show x ^ (-2 : ℝ) = (x ^ 2)⁻¹ by
    rw [Real.rpow_neg (le_of_lt hx), Real.rpow_two]]
  rw [show x ^ (-1 : ℝ) = x⁻¹ by
    rw [Real.rpow_neg (le_of_lt hx), Real.rpow_one]]
  rw [putnam_1978_a3_eval_inv p hp hxne]
  field_simp [hxne]
  ring

private lemma putnam_1978_a3_two_le_one
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 / p.eval x) ≤
      ∫ x in Ioi (0 : ℝ), x ^ 1 / p.eval x := by
  have h1 := putnam_1978_a3_integrable p hp 1 (by norm_num)
  have h2 := putnam_1978_a3_integrable p hp 2 (by norm_num)
  have h3 := putnam_1978_a3_integrable p hp 3 (by norm_num)
  have hnonneg : 0 ≤
      ∫ x in Ioi (0 : ℝ), ((x ^ 1 / p.eval x + x ^ 3 / p.eval x) / 2 - x ^ 2 / p.eval x) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hp_pos : 0 < p.eval x := putnam_1978_a3_eval_pos_of_nonneg p hp hx0
    field_simp [hp_pos.ne']
    have hs : 0 ≤ x * (x - 1) ^ 2 := mul_nonneg hx0 (sq_nonneg _)
    nlinarith
  have hlin :
      (∫ x in Ioi (0 : ℝ), ((x ^ 1 / p.eval x + x ^ 3 / p.eval x) / 2 - x ^ 2 / p.eval x)) =
        ((∫ x in Ioi (0 : ℝ), x ^ 1 / p.eval x) +
            (∫ x in Ioi (0 : ℝ), x ^ 3 / p.eval x)) / 2 -
          (∫ x in Ioi (0 : ℝ), x ^ 2 / p.eval x) := by
    rw [integral_sub]
    · rw [integral_div]
      rw [integral_add (by simpa using! h1) (by simpa using! h3)]
    · exact ((by
          simpa using! h1 :
          Integrable (fun x : ℝ => x ^ 1 / p.eval x) (volume.restrict (Ioi 0))).add
          (by simpa using! h3)).div_const 2
    · exact h2
  rw [hlin, putnam_1978_a3_integral_three_eq_one p hp] at hnonneg
  linarith

private lemma putnam_1978_a3_two_le_four
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3) :
    (∫ x in Ioi (0 : ℝ), x ^ 2 / p.eval x) ≤
      ∫ x in Ioi (0 : ℝ), x ^ 4 / p.eval x := by
  have h0 := putnam_1978_a3_integrable p hp 0 (by norm_num)
  have h2 := putnam_1978_a3_integrable p hp 2 (by norm_num)
  have h4 := putnam_1978_a3_integrable p hp 4 (by norm_num)
  have hnonneg : 0 ≤
      ∫ x in Ioi (0 : ℝ), ((1 / p.eval x + x ^ 4 / p.eval x) / 2 - x ^ 2 / p.eval x) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hp_pos : 0 < p.eval x := putnam_1978_a3_eval_pos_of_nonneg p hp hx0
    field_simp [hp_pos.ne']
    have hs : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hlin :
      (∫ x in Ioi (0 : ℝ), ((1 / p.eval x + x ^ 4 / p.eval x) / 2 - x ^ 2 / p.eval x)) =
        ((∫ x in Ioi (0 : ℝ), x ^ 0 / p.eval x) +
            (∫ x in Ioi (0 : ℝ), x ^ 4 / p.eval x)) / 2 -
          (∫ x in Ioi (0 : ℝ), x ^ 2 / p.eval x) := by
    rw [integral_sub]
    · rw [integral_div]
      rw [integral_add (by simpa using! h0) (by simpa using! h4)]
      simp
    · exact ((by
          simpa using! h0 :
          Integrable (fun x : ℝ => x ^ 0 / p.eval x) (volume.restrict (Ioi 0))).add
          (by simpa using! h4)).div_const 2
    · exact h2
  rw [hlin, ← putnam_1978_a3_integral_four_eq_zero p hp] at hnonneg
  linarith

abbrev putnam_1978_a3_solution : ℕ := 2
-- 2
/--
Let $p(x) = 2(x^6 + 1) + 4(x^5 + x) + 3(x^4 + x^2) + 5x^3$. For $k$ with $0 < k < 5$, let
\[
I_k = \int_0^{\infty} \frac{x^k}{p(x)} \, dx.
\]
For which $k$ is $I_k$ smallest?
-/
theorem putnam_1978_a3
    (p : Polynomial ℝ)
    (hp : p = 2 * (X ^ 6 + 1) + 4 * (X ^ 5 + X) + 3 * (X ^ 4 + X ^ 2) + 5 * X ^ 3)
    (I : ℕ → ℝ)
    (hI : I = fun k ↦ ∫ x in Ioi 0, x ^ k / p.eval x) :
    IsLeast {y | ∃ k ∈ Ioo 0 5, I k = y} (I putnam_1978_a3_solution) :=
  by
  subst I
  constructor
  · exact ⟨2, by norm_num, rfl⟩
  · rintro y ⟨k, hk, rfl⟩
    rw [putnam_1978_a3_solution]
    rcases hk with ⟨hk0, hk5⟩
    interval_cases k
    · simpa using putnam_1978_a3_two_le_one p hp
    · rfl
    · simpa [putnam_1978_a3_integral_three_eq_one p hp] using
        putnam_1978_a3_two_le_one p hp
    · simpa using putnam_1978_a3_two_le_four p hp
