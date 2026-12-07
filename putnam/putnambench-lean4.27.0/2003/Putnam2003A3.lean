import Mathlib

private lemma putnam_2003_a3_frac_sum (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a ^ 2 + b ^ 2 = 1) :
    a / b + 1 / (a / b) + 1 / b + 1 / a = (1 + (a + b)) / (a * b) := by
  field_simp [ha, hb]
  ring_nf at h ⊢
  nlinarith

private lemma putnam_2003_a3_sum_div (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * b = ((a + b) ^ 2 - 1) / 2) (hu_ne : a + b - 1 ≠ 0) :
    (1 + (a + b)) / (a * b) = 2 / ((a + b) - 1) := by
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha hb
  have hup_ne : a + b + 1 ≠ 0 := by
    intro hp
    have hprod0 : a * b = 0 := by
      rw [h]
      have : a + b = -1 := by linarith
      rw [this]
      norm_num
    exact hab_ne hprod0
  calc
    (1 + (a + b)) / (a * b) = (1 + (a + b)) / (((a + b) ^ 2 - 1) / 2) := by
      rw [h]
    _ = 2 / ((a + b) - 1) := by
      have hu_sq_ne : (a + b) ^ 2 - 1 ≠ 0 := by
        have hfac : (a + b) ^ 2 - 1 = (a + b - 1) * (a + b + 1) := by ring
        rw [hfac]
        exact mul_ne_zero hu_ne hup_ne
      field_simp [hu_ne, hu_sq_ne]
      ring

private lemma putnam_2003_a3_rat_identity (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a ^ 2 + b ^ 2 = 1) :
    a + b + a / b + 1 / (a / b) + 1 / b + 1 / a =
      (a + b) + 2 / ((a + b) - 1) := by
  have hab : a * b = ((a + b) ^ 2 - 1) / 2 := by
    ring_nf at h ⊢
    linarith
  have hu_ne : a + b - 1 ≠ 0 := by
    intro hzero
    have hu : a + b = 1 := by linarith
    have hprod0 : a * b = 0 := by
      rw [hab, hu]
      norm_num
    exact mul_ne_zero ha hb hprod0
  calc
    a + b + a / b + 1 / (a / b) + 1 / b + 1 / a
        = a + b + (a / b + 1 / (a / b) + 1 / b + 1 / a) := by ring
    _ = a + b + (1 + (a + b)) / (a * b) := by
      rw [putnam_2003_a3_frac_sum a b ha hb h]
    _ = a + b + 2 / ((a + b) - 1) := by
      rw [putnam_2003_a3_sum_div a b ha hb hab hu_ne]

private lemma putnam_2003_a3_two_sqrt_le (t : ℝ) (ht : 0 < t) :
    2 * Real.sqrt 2 ≤ t + 2 / t := by
  have hsq : 0 ≤ (t - Real.sqrt 2) ^ 2 := sq_nonneg (t - Real.sqrt 2)
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : (2 * Real.sqrt 2) * t ≤ t ^ 2 + 2 := by
    nlinarith
  have hmul' : (2 * Real.sqrt 2) * t ≤ (t + 2 / t) * t := by
    calc
      (2 * Real.sqrt 2) * t ≤ t ^ 2 + 2 := hmul
      _ = (t + 2 / t) * t := by
        field_simp [ht.ne']
  exact le_of_mul_le_mul_right hmul' ht

private lemma putnam_2003_a3_rat_lower (u : ℝ) (hu : u ≠ 1) :
    2 * Real.sqrt 2 - 1 ≤ |u + 2 / (u - 1)| := by
  by_cases hlt : u < 1
  · let t : ℝ := 1 - u
    have htpos : 0 < t := by
      dsimp [t]
      linarith
    have hamgm : 2 * Real.sqrt 2 ≤ t + 2 / t :=
      putnam_2003_a3_two_sqrt_le t htpos
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hone_le : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by nlinarith
    have hnonneg : 0 ≤ t + 2 / t - 1 := by linarith
    have hu_eq : u = 1 - t := by
      dsimp [t]
      ring
    have harg : u + 2 / (u - 1) = -(t + 2 / t - 1) := by
      rw [hu_eq]
      field_simp [htpos.ne']
      ring
    rw [harg, abs_neg, abs_of_nonneg hnonneg]
    linarith
  · have hle : 1 ≤ u := le_of_not_gt hlt
    have hgt : 1 < u := lt_of_le_of_ne hle (by exact fun h => hu h.symm)
    let t : ℝ := u - 1
    have htpos : 0 < t := by
      dsimp [t]
      linarith
    have hamgm : 2 * Real.sqrt 2 ≤ t + 2 / t :=
      putnam_2003_a3_two_sqrt_le t htpos
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ t + 2 / t + 1 := by nlinarith
    have hu_eq : u = t + 1 := by
      dsimp [t]
      ring
    have harg : u + 2 / (u - 1) = t + 2 / t + 1 := by
      rw [hu_eq]
      field_simp [htpos.ne']
      ring
    rw [harg, abs_of_nonneg hnonneg]
    linarith

private lemma putnam_2003_a3_sin_zero_lower (x : ℝ) (hsin : Real.sin x = 0) :
    2 * Real.sqrt 2 - 1 ≤
      |Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x +
        1 / Real.cos x + 1 / Real.sin x| := by
  have hcos_sq : Real.cos x ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq x
    nlinarith [hsin]
  rcases (sq_eq_one_iff.mp hcos_sq) with hcos | hcos
  · simp [Real.tan_eq_sin_div_cos, hsin, hcos]
    norm_num
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  · simp [Real.tan_eq_sin_div_cos, hsin, hcos]
    norm_num
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith

private lemma putnam_2003_a3_cos_zero_lower (x : ℝ) (hcos : Real.cos x = 0) :
    2 * Real.sqrt 2 - 1 ≤
      |Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x +
        1 / Real.cos x + 1 / Real.sin x| := by
  have hsin_sq : Real.sin x ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq x
    nlinarith [hcos]
  rcases (sq_eq_one_iff.mp hsin_sq) with hsin | hsin
  · simp [Real.tan_eq_sin_div_cos, hsin, hcos]
    norm_num
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  · simp [Real.tan_eq_sin_div_cos, hsin, hcos]
    norm_num
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith

private lemma putnam_2003_a3_lower (x : ℝ) :
    2 * Real.sqrt 2 - 1 ≤
      |Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x +
        1 / Real.cos x + 1 / Real.sin x| := by
  by_cases hsin0 : Real.sin x = 0
  · exact putnam_2003_a3_sin_zero_lower x hsin0
  by_cases hcos0 : Real.cos x = 0
  · exact putnam_2003_a3_cos_zero_lower x hcos0
  have hsq : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hExpr :
      Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x +
          1 / Real.cos x + 1 / Real.sin x =
        (Real.sin x + Real.cos x) + 2 / ((Real.sin x + Real.cos x) - 1) := by
    rw [Real.tan_eq_sin_div_cos]
    exact putnam_2003_a3_rat_identity (Real.sin x) (Real.cos x) hsin0 hcos0 hsq
  have hu_ne : Real.sin x + Real.cos x ≠ 1 := by
    intro hu
    have hab : Real.sin x * Real.cos x =
        ((Real.sin x + Real.cos x) ^ 2 - 1) / 2 := by
      ring_nf at hsq ⊢
      linarith
    have hprod0 : Real.sin x * Real.cos x = 0 := by
      rw [hab, hu]
      norm_num
    exact mul_ne_zero hsin0 hcos0 hprod0
  rw [hExpr]
  exact putnam_2003_a3_rat_lower (Real.sin x + Real.cos x) hu_ne

private lemma putnam_2003_a3_exists_sum :
    ∃ x : ℝ, Real.sin x + Real.cos x = 1 - Real.sqrt 2 := by
  let u0 : ℝ := 1 - Real.sqrt 2
  let z : ℝ := u0 / Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hz_low : -1 ≤ z := by
    dsimp [z, u0]
    rw [le_div_iff₀ hsqrt_pos]
    nlinarith
  have hz_high : z ≤ 1 := by
    dsimp [z, u0]
    rw [div_le_iff₀ hsqrt_pos]
    nlinarith
  have hz_range : z ∈ Set.range Real.sin := by
    rw [Real.range_sin]
    exact ⟨hz_low, hz_high⟩
  rcases hz_range with ⟨y, hy⟩
  refine ⟨y - Real.pi / 4, ?_⟩
  have hsin_add : Real.sin ((y - Real.pi / 4) + Real.pi / 4) =
      (Real.sin (y - Real.pi / 4) + Real.cos (y - Real.pi / 4)) *
        Real.sqrt 2 / 2 := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hyarg : (y - Real.pi / 4) + Real.pi / 4 = y := by ring
  rw [hyarg, hy] at hsin_add
  dsimp [z, u0] at hsin_add ⊢
  field_simp [hsqrt_ne] at hsin_add
  ring_nf at hsin_add ⊢
  nlinarith

private lemma putnam_2003_a3_sin_ne_of_sum (x : ℝ)
    (hsum : Real.sin x + Real.cos x = 1 - Real.sqrt 2) :
    Real.sin x ≠ 0 := by
  intro hsin0
  have hcos_sq : Real.cos x ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq x
    nlinarith [hsin0]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases (sq_eq_one_iff.mp hcos_sq) with hcos | hcos
  · nlinarith
  · have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith

private lemma putnam_2003_a3_cos_ne_of_sum (x : ℝ)
    (hsum : Real.sin x + Real.cos x = 1 - Real.sqrt 2) :
    Real.cos x ≠ 0 := by
  intro hcos0
  have hsin_sq : Real.sin x ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq x
    nlinarith [hcos0]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases (sq_eq_one_iff.mp hsin_sq) with hsin | hsin
  · nlinarith
  · have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith

private lemma putnam_2003_a3_value_of_sum {x : ℝ}
    (hsum : Real.sin x + Real.cos x = 1 - Real.sqrt 2) :
    |Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x +
        1 / Real.cos x + 1 / Real.sin x| = 2 * Real.sqrt 2 - 1 := by
  have hsin : Real.sin x ≠ 0 := putnam_2003_a3_sin_ne_of_sum x hsum
  have hcos : Real.cos x ≠ 0 := putnam_2003_a3_cos_ne_of_sum x hsum
  have hsq : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hExpr :
      Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x +
          1 / Real.cos x + 1 / Real.sin x =
        (Real.sin x + Real.cos x) + 2 / ((Real.sin x + Real.cos x) - 1) := by
    rw [Real.tan_eq_sin_div_cos]
    exact putnam_2003_a3_rat_identity (Real.sin x) (Real.cos x) hsin hcos hsq
  rw [hExpr, hsum]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcalc : 1 - Real.sqrt 2 + 2 / (1 - Real.sqrt 2 - 1) =
      1 - 2 * Real.sqrt 2 := by
    field_simp [hsqrt_ne]
    nlinarith
  rw [hcalc]
  have hnonpos : 1 - 2 * Real.sqrt 2 ≤ 0 := by nlinarith
  rw [abs_of_nonpos hnonpos]
  ring

noncomputable abbrev putnam_2003_a3_solution : ℝ := 2 * Real.sqrt 2 - 1
-- 2 * Real.sqrt 2 - 1
/--
Find the minimum value of $|\sin x+\cos x+\tan x+\cot x+\sec x+\csc x|$ for real numbers $x$.
-/
theorem putnam_2003_a3
    (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, f x = |Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x + 1 / Real.cos x + 1 / Real.sin x|) :
    IsLeast (Set.range f) putnam_2003_a3_solution :=
by
  constructor
  · rcases putnam_2003_a3_exists_sum with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [hf x, putnam_2003_a3_value_of_sum hx]
  · rintro y ⟨x, rfl⟩
    rw [hf x, putnam_2003_a3_solution]
    exact putnam_2003_a3_lower x
