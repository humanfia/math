import Mathlib

namespace Submission.RootGeometry

set_option maxHeartbeats 800000

lemma ne_zero_of_isOfFinOrder
    {K : Type*} [Field K] {x : K} (hx : IsOfFinOrder x) :
    x ≠ 0 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  intro hzero
  rw [hzero, zero_pow hk.ne'] at hxk
  exact zero_ne_one hxk

lemma embedding_norm_eq_one_of_isOfFinOrder
    {K : Type*} [Field K] {x : K} (ι : K →+* ℂ)
    (hx : IsOfFinOrder x) :
    ‖ι x‖ = 1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
  rw [← map_pow, hxk, map_one]

lemma inv_isOfFinOrder
    {K : Type*} [Field K] {x : K} (hx : IsOfFinOrder x) :
    IsOfFinOrder x⁻¹ := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨k, hk, by rw [inv_pow, hxk, inv_one]⟩

/-- Four points in characteristic zero cannot have all six pairwise
differences roots of unity. -/
theorem no_four_pairwise_root_differences
    {K : Type*} [Field K] [NumberField K]
    (x₀ x₁ x₂ x₃ : K)
    (h₁₀ : IsOfFinOrder (x₁ - x₀))
    (h₂₀ : IsOfFinOrder (x₂ - x₀))
    (h₃₀ : IsOfFinOrder (x₃ - x₀))
    (h₁₂ : IsOfFinOrder (x₁ - x₂))
    (h₁₃ : IsOfFinOrder (x₁ - x₃))
    (h₂₃ : IsOfFinOrder (x₂ - x₃)) :
    False := by
  let u : K := x₁ - x₀
  let A : K := u⁻¹ * (x₂ - x₀)
  let B : K := u⁻¹ * (x₃ - x₀)
  have hu : IsOfFinOrder u := by simpa only [u] using h₁₀
  have hu_ne : u ≠ 0 := ne_zero_of_isOfFinOrder hu
  have hu_inv : IsOfFinOrder u⁻¹ := inv_isOfFinOrder hu
  have hA : IsOfFinOrder A := by
    simpa only [A] using hu_inv.mul h₂₀
  have hB : IsOfFinOrder B := by
    simpa only [B] using hu_inv.mul h₃₀
  have honeA_eq : 1 - A = u⁻¹ * (x₁ - x₂) := by
    dsimp only [A]
    field_simp [hu_ne]
    ring
  have honeB_eq : 1 - B = u⁻¹ * (x₁ - x₃) := by
    dsimp only [B]
    field_simp [hu_ne]
    ring
  have hAB_eq : A - B = u⁻¹ * (x₂ - x₃) := by
    dsimp only [A, B]
    ring
  have honeA : IsOfFinOrder (1 - A) := by
    rw [honeA_eq]
    exact hu_inv.mul h₁₂
  have honeB : IsOfFinOrder (1 - B) := by
    rw [honeB_eq]
    exact hu_inv.mul h₁₃
  have hAB : IsOfFinOrder (A - B) := by
    rw [hAB_eq]
    exact hu_inv.mul h₂₃
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let a : ℂ := ι A
  let b : ℂ := ι B
  have ha_norm : ‖a‖ = 1 := by
    simpa only [a] using embedding_norm_eq_one_of_isOfFinOrder ι hA
  have hb_norm : ‖b‖ = 1 := by
    simpa only [b] using embedding_norm_eq_one_of_isOfFinOrder ι hB
  have honea_norm : ‖1 - a‖ = 1 := by
    have h := embedding_norm_eq_one_of_isOfFinOrder ι honeA
    simpa only [map_sub, map_one, a] using h
  have honeb_norm : ‖1 - b‖ = 1 := by
    have h := embedding_norm_eq_one_of_isOfFinOrder ι honeB
    simpa only [map_sub, map_one, b] using h
  have hab_norm : ‖a - b‖ = 1 := by
    have h := embedding_norm_eq_one_of_isOfFinOrder ι hAB
    simpa only [map_sub, a, b] using h
  have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by
    have h : Complex.normSq a = 1 := by
      rw [Complex.normSq_eq_norm_sq, ha_norm]
      norm_num
    rw [Complex.normSq_apply] at h
    nlinarith
  have hb_sq : b.re ^ 2 + b.im ^ 2 = 1 := by
    have h : Complex.normSq b = 1 := by
      rw [Complex.normSq_eq_norm_sq, hb_norm]
      norm_num
    rw [Complex.normSq_apply] at h
    nlinarith
  have honea_sq : (1 - a.re) ^ 2 + a.im ^ 2 = 1 := by
    have h : Complex.normSq (1 - a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, honea_norm]
      norm_num
    rw [Complex.normSq_apply] at h
    simpa [pow_two] using h
  have honeb_sq : (1 - b.re) ^ 2 + b.im ^ 2 = 1 := by
    have h : Complex.normSq (1 - b) = 1 := by
      rw [Complex.normSq_eq_norm_sq, honeb_norm]
      norm_num
    rw [Complex.normSq_apply] at h
    simpa [pow_two] using h
  have hab_sq : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = 1 := by
    have h : Complex.normSq (a - b) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hab_norm]
      norm_num
    rw [Complex.normSq_apply] at h
    simpa [pow_two] using h
  have hare : a.re = (1 : ℝ) / 2 := by
    nlinarith [ha_sq, honea_sq]
  have hbre : b.re = (1 : ℝ) / 2 := by
    nlinarith [hb_sq, honeb_sq]
  have him_sq : a.im ^ 2 = b.im ^ 2 := by
    nlinarith [ha_sq, hb_sq, hare, hbre]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · nlinarith [hab_sq, hare, hbre]
  · nlinarith [ha_sq, hab_sq, hare, hbre]

end Submission.RootGeometry
