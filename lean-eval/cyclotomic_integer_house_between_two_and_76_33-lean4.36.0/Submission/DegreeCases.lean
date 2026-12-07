import Submission.ShiftedSmallHouse

open NumberField

namespace Submission.DegreeCases

set_option maxHeartbeats 2000000 in
lemma quadratic_coefficients_of_root_bounds
    (a b : ℤ) (ha_lower : -4 ≤ a) (ha_upper : a ≤ 4)
    (hb_lower : -5 ≤ b) (hb_upper : b ≤ 5) (x : ℝ)
    (hx_lower : 2 < |x|) (hx_upper : |x| < (76 : ℝ) / 33)
    (hpoly : x ^ 2 - (a : ℝ) * x + b = 0) :
    (a = -1 ∧ b = -3) ∨ (a = 0 ∧ b = -5) ∨ (a = 1 ∧ b = -3) := by
  interval_cases a <;> interval_cases b <;> norm_num at hpoly ⊢
  all_goals
    rcases lt_or_ge x 0 with hx | hx
    · rw [abs_of_neg hx] at hx_lower hx_upper
      norm_num at hx_lower hx_upper
      nlinarith
    · rw [abs_of_nonneg hx] at hx_lower hx_upper
      norm_num at hx_lower hx_upper
      nlinarith

lemma house_eq_fifth_candidate_of_sq_add_self_eq_three
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_eq : β ^ 2 + β = 3) (hβ_gt : 2 < house β) :
    house β = (1 + Real.sqrt 13) / 2 := by
  have hneg_real : -β ∈ NumberField.maximalRealSubfield K := neg_mem hβ_real
  have hneg_eq : (-β) ^ 2 - (-β) = 3 := by
    linear_combination hβ_eq
  have hhouse_neg : house (-β) = house β := ShiftedSmallHouse.house_neg β
  rw [← hhouse_neg]
  exact Reductions.house_eq_quadratic_thirteen_of_sq_sub_self_eq_three
    hneg_real hneg_eq (by rwa [hhouse_neg])

theorem conclusion_of_bounded_quadratic_relation
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (a b : ℤ) (ha_lower : -4 ≤ a) (ha_upper : a ≤ 4)
    (hb_lower : -5 ≤ b) (hb_upper : b ≤ 5)
    (hβ_eq : β ^ 2 - (a : K) * β + b = 0) :
    house β = Real.sqrt 5 ∨ house β = (1 + Real.sqrt 13) / 2 := by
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
  have hpoly_complex : (σ β) ^ 2 - (a : ℂ) * σ β + b = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] using
      congrArg σ hβ_eq
  have hpoly : (σ β).re ^ 2 - (a : ℝ) * (σ β).re + b = 0 := by
    rw [hreal] at hpoly_complex
    exact_mod_cast hpoly_complex
  have habs_lower : 2 < |(σ β).re| := by
    rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_bounds
    exact hβ_bounds.1
  have habs_upper : |(σ β).re| < (76 : ℝ) / 33 := by
    rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_bounds
    exact hβ_bounds.2
  rcases quadratic_coefficients_of_root_bounds a b ha_lower ha_upper hb_lower hb_upper
      (σ β).re habs_lower habs_upper hpoly with hab | hab | hab
  · rcases hab with ⟨rfl, rfl⟩
    right
    apply house_eq_fifth_candidate_of_sq_add_self_eq_three hβ_real
    · linear_combination hβ_eq
    · exact hβ_bounds.1
  · rcases hab with ⟨rfl, rfl⟩
    left
    apply Reductions.house_eq_sqrt_five_of_sq_eq_five
    linear_combination hβ_eq
  · rcases hab with ⟨rfl, rfl⟩
    right
    apply Reductions.house_eq_quadratic_thirteen_of_sq_sub_self_eq_three hβ_real
    · linear_combination hβ_eq
    · exact hβ_bounds.1

end Submission.DegreeCases
