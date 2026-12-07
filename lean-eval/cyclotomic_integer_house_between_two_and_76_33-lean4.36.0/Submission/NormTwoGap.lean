import Submission.SquarefreeLargeOrbit

namespace Submission.NormTwoGap

open NumberField

lemma house_eq_of_embedding_norm_eq
    {K : Type*} [Field K] [NumberField K] {x y : K}
    (hxy : ∀ σ : K →+* ℂ, ‖σ x‖ = ‖σ y‖) :
    house x = house y := by
  rw [NumberField.house_eq_sup', NumberField.house_eq_sup']
  norm_cast
  apply Finset.sup'_congr Finset.univ_nonempty rfl
  intro σ _
  apply NNReal.eq
  exact hxy σ

lemma house_mul_eq_house_sq_of_star_pair
    {K : Type*} [Field K] [NumberField K] {x y : K}
    (hstar : ∀ σ : K →+* ℂ, σ y = star (σ x)) :
    house (x * y) = house x ^ 2 := by
  have hyx : house y = house x := by
    apply house_eq_of_embedding_norm_eq
    intro σ
    rw [hstar σ, norm_star]
  apply le_antisymm
  · calc
      house (x * y) ≤ house x * house y := NumberField.house_mul_le x y
      _ = house x ^ 2 := by rw [hyx]; ring
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ x‖₊)
    have hxhouse : house x = ‖σ x‖ := by
      rw [NumberField.house_eq_sup', hσ]
      rfl
    calc
      house x ^ 2 = ‖σ (x * y)‖ := by
        rw [map_mul, hstar σ, norm_mul, norm_star, hxhouse]
        ring
      _ ≤ house (x * y) := NumberField.norm_embedding_le_house (x * y) σ

lemma mul_mem_maximalRealSubfield_of_star_pair
    {K : Type*} [Field K] [NumberField K] {x y : K}
    (hstar : ∀ σ : K →+* ℂ, σ y = star (σ x)) :
    x * y ∈ NumberField.maximalRealSubfield K := by
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro σ
  rw [map_mul, hstar σ, star_mul]
  simp only [star_star]

lemma embedding_mul_eq_norm_sq_of_star_pair
    {K : Type*} [Field K] [NumberField K] {x y : K}
    (hstar : ∀ σ : K →+* ℂ, σ y = star (σ x))
    (σ : K →+* ℂ) :
    σ (x * y) = ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, hstar σ]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · rw [Complex.star_def]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

lemma house_sub_one_sq_lt_three_halves_of_star_pair
    {K : Type*} [Field K] [NumberField K] {x y : K}
    (hstar : ∀ σ : K →+* ℂ, σ y = star (σ x))
    (hx : house x ^ 2 < (9025 : ℝ) / 4356) :
    house (x * y - 1) ^ 2 < (3 : ℝ) / 2 := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (x * y - 1)‖₊)
  have hhouse : house (x * y - 1) = ‖σ (x * y - 1)‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  let t : ℝ := ‖σ x‖ ^ 2
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_le : t ≤ house x ^ 2 := by
    have hnorm := NumberField.norm_embedding_le_house x σ
    dsimp [t]
    nlinarith [NumberField.house_nonneg x, norm_nonneg (σ x)]
  have ht_upper : t < (9025 : ℝ) / 4356 := ht_le.trans_lt hx
  have hmap : σ (x * y - 1) = (((t - 1 : ℝ)) : ℂ) := by
    rw [map_sub, map_one, embedding_mul_eq_norm_sq_of_star_pair hstar σ]
    dsimp [t]
    push_cast
    ring
  have habs_sq : |t - 1| ^ 2 < (3 : ℝ) / 2 := by
    by_cases ht : t ≤ 1
    · rw [abs_of_nonpos (sub_nonpos.mpr ht)]
      nlinarith
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge ht))]
      nlinarith
  rw [hhouse, hmap, Complex.norm_real, Real.norm_eq_abs]
  exact habs_sq

theorem mul_eq_one_or_two_of_star_pair_of_house_sq_lt_9025_div_4356
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x y : K} (hx_int : IsIntegral ℤ x) (hy_int : IsIntegral ℤ y)
    (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hstar : ∀ σ : K →+* ℂ, σ y = star (σ x))
    (hx : house x ^ 2 < (9025 : ℝ) / 4356) :
    x * y = 1 ∨ x * y = 2 := by
  let δ : K := x * y - 1
  have hδ_int : IsIntegral ℤ δ :=
    (hx_int.mul hy_int).sub (isIntegral_one : IsIntegral ℤ (1 : K))
  have hδ_real : δ ∈ NumberField.maximalRealSubfield K := by
    exact sub_mem (mul_mem_maximalRealSubfield_of_star_pair hstar) (one_mem _)
  have hδ_house : house δ ^ 2 < (3 : ℝ) / 2 := by
    simpa only [δ] using
      house_sub_one_sq_lt_three_halves_of_star_pair hstar hx
  by_cases hδ_zero : δ = 0
  · left
    dsimp [δ] at hδ_zero
    linear_combination hδ_zero
  have hδ_order :=
    Cassels.isOfFinOrder_of_house_sq_lt_three_halves n
      hδ_int hδ_zero hδ_house
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      hδ_real hδ_order ι with hδ | hδ
  · right
    dsimp [δ] at hδ
    linear_combination hδ
  · exfalso
    have hxy_zero : x * y = 0 := by
      dsimp [δ] at hδ
      linear_combination hδ
    exact (mul_ne_zero hx_ne hy_ne) hxy_zero

theorem house_sq_eq_one_or_two_of_star_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x y : K} (hx_int : IsIntegral ℤ x) (hy_int : IsIntegral ℤ y)
    (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hstar : ∀ σ : K →+* ℂ, σ y = star (σ x))
    (hx : house x ^ 2 < (9025 : ℝ) / 4356) :
    house x ^ 2 = 1 ∨ house x ^ 2 = 2 := by
  have hhouse := house_mul_eq_house_sq_of_star_pair hstar
  rcases mul_eq_one_or_two_of_star_pair_of_house_sq_lt_9025_div_4356
      n hx_int hy_int hx_ne hy_ne hstar hx with hxy | hxy
  · left
    rw [← hhouse, hxy]
    simpa using NumberField.house_intCast (K := K) (1 : ℤ)
  · right
    rw [← hhouse, hxy]
    simpa using NumberField.house_intCast (K := K) (2 : ℤ)

end Submission.NormTwoGap
