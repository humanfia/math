import Submission.RealSparse

namespace Submission.ShortSums

open NumberField

lemma norm_sq_one_add_primitiveRoot_exp_ge_two
    {d : ℕ} (hd : 4 ≤ d) :
    2 ≤ ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I / d)‖ ^ 2 := by
  let θ : ℝ := 2 * Real.pi / d
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_le_iff₀ hd_pos]
    have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
  have hexp : Complex.exp (2 * Real.pi * Complex.I / d) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    congr 1
    push_cast
    field_simp [ne_of_gt hd_pos]
  rw [hexp, Complex.sq_norm, Complex.normSq_add]
  simp [Complex.exp_ofReal_mul_I, Complex.normSq_apply,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem isOfFinOrder_of_isSumOfTwoRootsOfUnity_of_house_sq_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_ne : x ≠ 0)
    (hx : Cassels.IsSumOfTwoRootsOfUnity x)
    (hhouse : house x ^ 2 < 2) : IsOfFinOrder x := by
  obtain ⟨u, v, hu, hv, hsum⟩ := hx
  have hu_ne : u ≠ 0 := by
    obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
    intro hzero
    rw [hzero, zero_pow hk.ne'] at huk
    exact zero_ne_one huk
  let w : K := u⁻¹ * v
  have hw : IsOfFinOrder w := by
    have hu_inv : IsOfFinOrder u⁻¹ := by
      rw [isOfFinOrder_iff_pow_eq_one] at hu ⊢
      obtain ⟨k, hk, huk⟩ := hu
      exact ⟨k, hk, by rw [inv_pow, huk, inv_one]⟩
    exact hu_inv.mul hv
  have hw_primitive : IsPrimitiveRoot w (orderOf w) := IsPrimitiveRoot.orderOf w
  have hfactor : x = u * (1 + w) := by
    rw [hsum]
    dsimp [w]
    field_simp [hu_ne]
  have hhouse_factor : house x = house (1 + w) := by
    rw [hfactor, Cassels.house_mul_eq_of_isOfFinOrder hu]
  by_cases hd_small : orderOf w < 4
  · have hd_pos := hw.orderOf_pos
    interval_cases hd : orderOf w
    · have hw_one : w = 1 := orderOf_eq_one_iff.mp hd
      have htwo : 1 + w = ((2 : ℤ) : K) := by rw [hw_one]; norm_num
      rw [hhouse_factor, htwo, NumberField.house_intCast] at hhouse
      norm_num at hhouse
    · have hw_neg : w = -1 := by
        exact IsPrimitiveRoot.eq_neg_one_of_two_right (by simpa [hd] using hw_primitive)
      apply (hx_ne ?_).elim
      rw [hfactor, hw_neg]
      ring
    · have hw_three : IsPrimitiveRoot w 3 := by simpa [hd] using hw_primitive
      rw [hfactor]
      have honew : 1 + w = -w ^ 2 := by
        have hgeom : 1 + w + w ^ 2 = 0 := by
          simpa [Finset.sum_range_succ] using
            hw_three.geom_sum_eq_zero (by norm_num : 1 < 3)
        linear_combination hgeom
      rw [honew]
      have hw_two : IsOfFinOrder (w ^ 2) := hw.pow
      have hneg : IsOfFinOrder (-w ^ 2) := by
        simpa only [neg_mul, one_mul] using Cassels.finOrder_neg_one.mul hw_two
      exact hu.mul hneg
  · push Not at hd_small
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / orderOf w)
    have hz : IsPrimitiveRoot z (orderOf w) := by
      dsimp [z]
      exact Complex.isPrimitiveRoot_exp _ hw.orderOf_pos.ne'
    obtain ⟨φ, hφ⟩ := SmallHouse.exists_rat_embedding_of_primitive_root
      (L := K) hw.orderOf_pos hw_primitive hz
    have hu_norm : ‖φ u‖ = 1 := by
      obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
      apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
      rw [← map_pow, huk, map_one]
    have hx_map : φ x = φ u * (1 + z) := by
      rw [hfactor, map_mul, map_add, map_one, hφ]
    have hlower : 2 ≤ ‖φ x‖ ^ 2 := by
      rw [hx_map, norm_mul, hu_norm, one_mul]
      exact norm_sq_one_add_primitiveRoot_exp_ge_two hd_small
    have hle := NumberField.norm_embedding_le_house x φ
    have hle_sq : ‖φ x‖ ^ 2 ≤ house x ^ 2 := by
      nlinarith [norm_nonneg (φ x), NumberField.house_nonneg x]
    linarith

lemma eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
    {K : Type*} [Field K] {x : K} (ι : K →+* ℂ)
    (hx : IsOfFinOrder x) (hstar : star (ι x) = ι x) :
    x = 1 ∨ x = -1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hpow : (ι x) ^ k = 1 := by rw [← map_pow, hxk, map_one]
  have hnorm : ‖ι x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
  have him : (ι x).im = 0 := by
    have h := congrArg Complex.im hstar
    change -(ι x).im = (ι x).im at h
    linarith
  have hreal : ι x = (((ι x).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hfactor : ((ι x).re - 1) * ((ι x).re + 1) = 0 := by
    nlinarith [sq_abs (ι x).re]
  rcases mul_eq_zero.mp hfactor with hone | hneg
  · left
    apply ι.injective
    calc
      ι x = (((ι x).re : ℝ) : ℂ) := hreal
      _ = 1 := by exact_mod_cast (sub_eq_zero.mp hone)
      _ = ι 1 := by simp
  · right
    apply ι.injective
    calc
      ι x = (((ι x).re : ℝ) : ℂ) := hreal
      _ = -1 := by
        have : (ι x).re = -1 := by linarith
        exact_mod_cast this
      _ = ι (-1) := by simp

end Submission.ShortSums
