import Submission.Helpers

open NumberField

namespace Submission.Reductions

lemma house_eq_of_forall_embedding_norm_eq
    {K : Type*} [Field K] [NumberField K] {β : K} {r : ℝ}
    (h : ∀ σ : K →+* ℂ, ‖σ β‖ = r) : house β = r := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ β‖₊)
  calc
    house β = ‖σ β‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    _ = r := h σ

lemma house_eq_sqrt_five_of_sq_eq_five
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_sq : β ^ 2 = 5) : house β = Real.sqrt 5 := by
  apply house_eq_of_forall_embedding_norm_eq
  intro σ
  have hmap : (σ β) ^ 2 = (5 : ℂ) := by
    simpa only [map_pow, map_ofNat] using congrArg σ hβ_sq
  have hnorm : ‖σ β‖ ^ 2 = 5 := by
    rw [← norm_pow, hmap]
    norm_num
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := by
    norm_num
  nlinarith [norm_nonneg (σ β), Real.sqrt_nonneg 5]

lemma house_eq_one_of_sq_eq_one
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_sq : β ^ 2 = 1) : house β = 1 := by
  apply house_eq_of_forall_embedding_norm_eq
  intro σ
  have hmap : (σ β) ^ 2 = (1 : ℂ) := by
    simpa only [map_pow, map_one] using congrArg σ hβ_sq
  have hnorm : ‖σ β‖ ^ 2 = 1 := by
    rw [← norm_pow, hmap]
    norm_num
  nlinarith [norm_nonneg (σ β)]

lemma house_eq_sqrt_five_of_quadratic_shift_house_eq_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β ^ 2 - 3) = 2) : house β = Real.sqrt 5 := by
  have hshift_real : β ^ 2 - 3 ∈ NumberField.maximalRealSubfield K := by
    apply sub_mem
    · exact pow_mem hβ_real 2
    · exact natCast_mem _ 3
  rcases Helpers.eq_two_or_neg_two_of_mem_maximalRealSubfield_of_house_eq_two
      hshift_real hshift with hpos | hneg
  · apply house_eq_sqrt_five_of_sq_eq_five
    linear_combination hpos
  · have hβ_sq : β ^ 2 = 1 := by
      linear_combination hneg
    have hβ_house : house β = 1 := house_eq_one_of_sq_eq_one hβ_sq
    linarith

lemma house_eq_quadratic_thirteen_of_sq_sub_self_eq_three
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 2 - β = 3) (hβ_gt : 2 < house β) :
    house β = (1 + Real.sqrt 13) / 2 := by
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
  have hmap : (σ β) ^ 2 - σ β = (3 : ℂ) := by
    simpa only [map_sub, map_pow, map_ofNat] using congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 2 - (σ β).re = 3 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  have hsqrt_sq : (Real.sqrt 13) ^ 2 = 13 := by
    norm_num
  have hsquare : (2 * (σ β).re - 1) ^ 2 = (Real.sqrt 13) ^ 2 := by
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hpos | hneg
  · have hre : (σ β).re = (1 + Real.sqrt 13) / 2 := by
      linarith
    rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs, hre]
    rw [abs_of_nonneg]
    positivity
  · have hre : (σ β).re = (1 - Real.sqrt 13) / 2 := by
      linarith
    have hsqrt_lt_five : Real.sqrt 13 < 5 := by
      nlinarith [Real.sqrt_nonneg 13]
    rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs, hre] at hβ_gt
    have hroot_nonpos : (1 - Real.sqrt 13) / 2 ≤ 0 := by
      have hsqrt_ge_one : 1 ≤ Real.sqrt 13 := by
        nlinarith [Real.sqrt_nonneg 13]
      linarith
    rw [abs_of_nonpos hroot_nonpos] at hβ_gt
    linarith

lemma no_totally_real_root_sq_sub_self_eq_neg_one
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 2 - β = -1) : False := by
  obtain ⟨σ, -⟩ :=
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hmap : (σ β) ^ 2 - σ β = (-1 : ℂ) := by
    simpa only [map_sub, map_pow, map_neg, map_one] using congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 2 - (σ β).re = -1 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  nlinarith [sq_nonneg ((σ β).re - (1 : ℝ) / 2)]

lemma house_eq_quadratic_thirteen_of_transform_house_eq_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β ^ 2 - β - 1) = 2) :
    house β = (1 + Real.sqrt 13) / 2 := by
  have hshift_real : β ^ 2 - β - 1 ∈ NumberField.maximalRealSubfield K := by
    apply sub_mem
    · exact sub_mem (pow_mem hβ_real 2) hβ_real
    · exact one_mem _
  rcases Helpers.eq_two_or_neg_two_of_mem_maximalRealSubfield_of_house_eq_two
      hshift_real hshift with hpos | hneg
  · apply house_eq_quadratic_thirteen_of_sq_sub_self_eq_three hβ_real
    · linear_combination hpos
    · exact hβ_bounds.1
  · exfalso
    apply no_totally_real_root_sq_sub_self_eq_neg_one hβ_real
    linear_combination hneg

lemma house_eq_fourth_candidate_of_quartic_eq_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 4 - 6 * β ^ 2 + 6 = 2)
    (hβ_gt : 2 < house β) :
    house β = (1 + Real.sqrt 5) / Real.sqrt 2 := by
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
  have hmap : (σ β) ^ 4 - 6 * (σ β) ^ 2 + 6 = (2 : ℂ) := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 4 - 6 * (σ β).re ^ 2 + 6 = 2 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  have hsqrt_five_sq : (Real.sqrt 5) ^ 2 = 5 := by norm_num
  have hsquare : ((σ β).re ^ 2 - 3) ^ 2 = (Real.sqrt 5) ^ 2 := by
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hlarge | hsmall
  · have hx_sq : (σ β).re ^ 2 = 3 + Real.sqrt 5 := by linarith
    have htarget_sq : ((1 + Real.sqrt 5) / Real.sqrt 2) ^ 2 =
        3 + Real.sqrt 5 := by
      have hsqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
      have hsqrt_two_ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      nlinarith
    rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs]
    have habs_sq : |(σ β).re| ^ 2 = ((1 + Real.sqrt 5) / Real.sqrt 2) ^ 2 := by
      rw [sq_abs]
      nlinarith
    have htarget_nonneg : 0 ≤ (1 + Real.sqrt 5) / Real.sqrt 2 := by positivity
    nlinarith [abs_nonneg ((σ β).re)]
  · have hx_sq : (σ β).re ^ 2 = 3 - Real.sqrt 5 := by linarith
    have hsqrt_five_gt : 0 < Real.sqrt 5 := by positivity
    rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_gt
    exfalso
    nlinarith [sq_abs ((σ β).re), abs_nonneg ((σ β).re)]

lemma no_totally_real_quartic_root_of_negative_branch
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 4 - 6 * β ^ 2 + 6 = -2)
    (hβ_gt : 2 < house β) : False := by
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
  have hmap : (σ β) ^ 4 - 6 * (σ β) ^ 2 + 6 = (-2 : ℂ) := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using
      congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 4 - 6 * (σ β).re ^ 2 + 6 = -2 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  have hfactor : ((σ β).re ^ 2 - 2) * ((σ β).re ^ 2 - 4) = 0 := by
    nlinarith
  rw [mul_eq_zero] at hfactor
  rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_gt
  rcases hfactor with htwo | hfour
  · nlinarith [sq_abs ((σ β).re), abs_nonneg ((σ β).re)]
  · nlinarith [sq_abs ((σ β).re), abs_nonneg ((σ β).re)]

lemma house_eq_fourth_candidate_of_quartic_transform_house_eq_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β ^ 4 - 6 * β ^ 2 + 6) = 2) :
    house β = (1 + Real.sqrt 5) / Real.sqrt 2 := by
  have hshift_real : β ^ 4 - 6 * β ^ 2 + 6 ∈
      NumberField.maximalRealSubfield K := by
    apply add_mem
    · apply sub_mem
      · exact pow_mem hβ_real 4
      · exact mul_mem (natCast_mem _ 6) (pow_mem hβ_real 2)
    · exact natCast_mem _ 6
  rcases Helpers.eq_two_or_neg_two_of_mem_maximalRealSubfield_of_house_eq_two
      hshift_real hshift with hpos | hneg
  · exact house_eq_fourth_candidate_of_quartic_eq_two hβ_real hpos hβ_bounds.1
  · exact (no_totally_real_quartic_root_of_negative_branch
      hβ_real hneg hβ_bounds.1).elim

end Submission.Reductions
