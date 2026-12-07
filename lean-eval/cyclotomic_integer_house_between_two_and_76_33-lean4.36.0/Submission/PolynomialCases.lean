import Submission.Reductions

open NumberField

namespace Submission.PolynomialCases

lemma sqrt_seven_mul_sqrt_three : Real.sqrt 7 * Real.sqrt 3 = Real.sqrt 21 := by
  have hseven : (Real.sqrt 7) ^ 2 = 7 := by norm_num
  have hthree : (Real.sqrt 3) ^ 2 = 3 := by norm_num
  have htwentyone : (Real.sqrt 21) ^ 2 = 21 := by norm_num
  have hsq : (Real.sqrt 7 * Real.sqrt 3) ^ 2 = (Real.sqrt 21) ^ 2 := by
    nlinarith
  nlinarith [Real.sqrt_nonneg 7, Real.sqrt_nonneg 3, Real.sqrt_nonneg 21,
    mul_nonneg (Real.sqrt_nonneg 7) (Real.sqrt_nonneg 3)]

lemma first_target_sq : ((Real.sqrt 7 + Real.sqrt 3) / 2) ^ 2 =
    (5 + Real.sqrt 21) / 2 := by
  have hseven : (Real.sqrt 7) ^ 2 = 7 := by norm_num
  have hthree : (Real.sqrt 3) ^ 2 = 3 := by norm_num
  calc
    ((Real.sqrt 7 + Real.sqrt 3) / 2) ^ 2 =
        (7 + 3 + 2 * (Real.sqrt 7 * Real.sqrt 3)) / 4 := by nlinarith
    _ = (5 + Real.sqrt 21) / 2 := by rw [sqrt_seven_mul_sqrt_three]; ring

lemma first_target_gt_two : 2 < (Real.sqrt 7 + Real.sqrt 3) / 2 := by
  have hseven : (Real.sqrt 7) ^ 2 = 7 := by norm_num
  have hthree : (Real.sqrt 3) ^ 2 = 3 := by norm_num
  have hseven_gt : (5 : ℝ) / 2 < Real.sqrt 7 := by
    nlinarith [Real.sqrt_nonneg 7]
  have hthree_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  linarith

lemma house_eq_first_candidate_of_quartic_eq_zero
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 4 - 5 * β ^ 2 + 1 = 0)
    (hβ_gt : 2 < house β) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ β‖₊)
  have hhouse : house β = ‖σ β‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hmap : (σ β) ^ 4 - 5 * (σ β) ^ 2 + 1 = (0 : ℂ) := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] using
      congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 4 - 5 * (σ β).re ^ 2 + 1 = 0 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  have hsqrt_sq : (Real.sqrt 21) ^ 2 = 21 := by norm_num
  have hsquare : (2 * (σ β).re ^ 2 - 5) ^ 2 = (Real.sqrt 21) ^ 2 := by
    nlinarith
  rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_gt ⊢
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hlarge | hsmall
  · have hx_sq : (σ β).re ^ 2 = (5 + Real.sqrt 21) / 2 := by linarith
    have htarget_sq := first_target_sq
    have htarget_nonneg : 0 ≤ (Real.sqrt 7 + Real.sqrt 3) / 2 := by positivity
    nlinarith [sq_abs ((σ β).re), abs_nonneg ((σ β).re)]
  · have hx_sq : (σ β).re ^ 2 = (5 - Real.sqrt 21) / 2 := by linarith
    have hsqrt_pos : 0 < Real.sqrt 21 := by positivity
    exfalso
    nlinarith [sq_abs ((σ β).re), abs_nonneg ((σ β).re)]

lemma two_sin_mul_cos (a b : ℝ) :
    2 * Real.sin a * Real.cos b = Real.sin (a + b) + Real.sin (a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

lemma cosine_seventh_sum :
    1 + 2 * Real.cos (2 * Real.pi / 7) +
        2 * Real.cos (2 * (2 * Real.pi / 7)) +
        2 * Real.cos (3 * (2 * Real.pi / 7)) = 0 := by
  let θ : ℝ := 2 * Real.pi / 7
  let a : ℝ := θ / 2
  have ha_pos : 0 < a := by
    dsimp [a, θ]
    positivity
  have ha_lt_pi : a < Real.pi := by
    dsimp [a, θ]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin a ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt_pi)
  have htel : Real.sin a *
      (1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ)) =
      Real.sin (7 * a) := by
    calc
      Real.sin a *
          (1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) + 2 * Real.cos (3 * θ)) =
          Real.sin a + 2 * Real.sin a * Real.cos θ +
            2 * Real.sin a * Real.cos (2 * θ) +
            2 * Real.sin a * Real.cos (3 * θ) := by ring
      _ = Real.sin a + (Real.sin (a + θ) + Real.sin (a - θ)) +
            (Real.sin (a + 2 * θ) + Real.sin (a - 2 * θ)) +
            (Real.sin (a + 3 * θ) + Real.sin (a - 3 * θ)) := by
          rw [two_sin_mul_cos, two_sin_mul_cos, two_sin_mul_cos]
      _ = Real.sin (7 * a) := by
          have hθ : θ = 2 * a := by dsimp [a]; ring
          rw [hθ]
          ring_nf
          simp only [Real.sin_neg]
          ring
  have hseven : Real.sin (7 * a) = 0 := by
    have harg : 7 * a = Real.pi := by
      dsimp [a, θ]
      ring
    rw [harg, Real.sin_pi]
  have hsum : 1 + 2 * Real.cos θ + 2 * Real.cos (2 * θ) +
      2 * Real.cos (3 * θ) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hsin_ne
    rw [htel, hseven]
  simpa [θ] using hsum

lemma cosine_target_polynomial :
    let t := 1 + 2 * Real.cos (2 * Real.pi / 7)
    t ^ 3 - 2 * t ^ 2 - t + 1 = 0 := by
  dsimp
  have hsum := cosine_seventh_sum
  rw [Real.cos_two_mul, Real.cos_three_mul] at hsum
  nlinarith

lemma cosine_target_gt_two : 2 < 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  have hangle_pos : 0 ≤ 2 * Real.pi / 7 := by positivity
  have hangle_lt : 2 * Real.pi / 7 < Real.pi / 3 := by
    nlinarith [Real.pi_pos]
  have hthird_le : Real.pi / 3 ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos
    (show 2 * Real.pi / 7 ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨hangle_pos, hangle_lt.le.trans hthird_le⟩)
    (show Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨by positivity, hthird_le⟩) hangle_lt
  rw [Real.cos_pi_div_three] at hcos
  linarith

lemma house_eq_cosine_candidate_of_cubic_eq_zero
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 3 - 2 * β ^ 2 - β + 1 = 0)
    (hβ_gt : 2 < house β) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ β‖₊)
  have hhouse : house β = ‖σ β‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hmap : (σ β) ^ 3 - 2 * (σ β) ^ 2 - σ β + 1 = (0 : ℂ) := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] using
      congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 3 - 2 * (σ β).re ^ 2 - (σ β).re + 1 = 0 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_gt ⊢
  have hx_gt : 2 < (σ β).re := by
    by_cases hxnonneg : 0 ≤ (σ β).re
    · rw [abs_of_nonneg hxnonneg] at hβ_gt
      exact hβ_gt
    · have hxneg : (σ β).re < 0 := lt_of_not_ge hxnonneg
      rw [abs_of_neg hxneg] at hβ_gt
      have hx_lt : (σ β).re < -2 := by linarith
      have hpos : 0 < (σ β).re ^ 2 - 1 := by nlinarith
      have hmul : (σ β).re * ((σ β).re ^ 2 - 1) <
          -2 * ((σ β).re ^ 2 - 1) :=
        mul_lt_mul_of_pos_right hx_lt hpos
      exfalso
      nlinarith
  let t : ℝ := 1 + 2 * Real.cos (2 * Real.pi / 7)
  have htpoly : t ^ 3 - 2 * t ^ 2 - t + 1 = 0 := by
    simpa [t] using cosine_target_polynomial
  have ht_gt : 2 < t := by
    simpa [t] using cosine_target_gt_two
  have hfactor : ((σ β).re - t) *
      ((σ β).re ^ 2 + (σ β).re * t + t ^ 2 -
        2 * ((σ β).re + t) - 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfactor with heq | hother
  · have hxt : (σ β).re = t := sub_eq_zero.mp heq
    rw [hxt, abs_of_pos (lt_trans (by norm_num) ht_gt)]
  · have hcross : 0 < ((σ β).re - 2) * (t - 2) :=
      mul_pos (sub_pos.mpr hx_gt) (sub_pos.mpr ht_gt)
    have hxsq : 0 ≤ ((σ β).re - 2) ^ 2 := sq_nonneg _
    have htsq : 0 ≤ (t - 2) ^ 2 := sq_nonneg _
    exfalso
    nlinarith

lemma conclusion_of_polynomial_cases
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_gt : 2 < house β)
    (hcases :
      β ^ 4 - 5 * β ^ 2 + 1 = 0 ∨
      β ^ 2 - 5 = 0 ∨
      β ^ 3 - 2 * β ^ 2 - β + 1 = 0 ∨
      β ^ 4 - 6 * β ^ 2 + 4 = 0 ∨
      β ^ 2 - β - 3 = 0) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  rcases hcases with hfirst | hsqrtFive | hcosine | hfourth | hthirteen
  · exact Or.inl (house_eq_first_candidate_of_quartic_eq_zero hβ_real hfirst hβ_gt)
  · right
    left
    apply Reductions.house_eq_sqrt_five_of_sq_eq_five
    linear_combination hsqrtFive
  · right
    right
    left
    exact house_eq_cosine_candidate_of_cubic_eq_zero hβ_real hcosine hβ_gt
  · right
    right
    right
    left
    apply Reductions.house_eq_fourth_candidate_of_quartic_eq_two hβ_real
    · linear_combination hfourth
    · exact hβ_gt
  · right
    right
    right
    right
    apply Reductions.house_eq_quadratic_thirteen_of_sq_sub_self_eq_three hβ_real
    · linear_combination hthirteen
    · exact hβ_gt

end Submission.PolynomialCases
