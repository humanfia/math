import Submission.PolynomialCases
import Submission.SmallHouse

open NumberField Polynomial IntermediateField

namespace Submission.ShiftedSmallHouse

lemma primitive_three_add_inv {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 3) : y + y⁻¹ = -1 := by
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hsum : 1 + y + y ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hy.geom_sum_eq_zero (by norm_num : 1 < 3)
  field_simp [hy_ne]
  linear_combination hsum

lemma primitive_five_shift_poly {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 5) :
    (1 + y + y⁻¹) ^ 2 - (1 + y + y⁻¹) - 1 = 0 := by
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  field_simp [hy_ne]
  linear_combination hsum

lemma primitive_seven_shift_poly {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 7) :
    (1 + y + y⁻¹) ^ 3 - 2 * (1 + y + y⁻¹) ^ 2 -
        (1 + y + y⁻¹) + 1 = 0 := by
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 = 0 := by
    simpa [Finset.sum_range_succ] using hy.geom_sum_eq_zero (by norm_num : 1 < 7)
  field_simp [hy_ne]
  linear_combination hsum

lemma primitive_four_add_inv {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 4) : y + y⁻¹ = 0 := by
  have hy2 : IsPrimitiveRoot (y ^ 2) 2 := hy.pow (by norm_num) (by norm_num)
  have hy_sq : y ^ 2 = -1 := hy2.eq_neg_one_of_two_right
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  field_simp [hy_ne]
  linear_combination hy_sq

lemma primitive_six_add_inv {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 6) : y + y⁻¹ = 1 := by
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hy3 : IsPrimitiveRoot (y ^ 3) 2 := hy.pow (by norm_num) (by norm_num)
  have hy_cube : y ^ 3 = -1 := hy3.eq_neg_one_of_two_right
  field_simp [hy_ne]
  have hfac : (y ^ 2 - y + 1) * (y + 1) = 0 := by
    linear_combination hy_cube
  rcases mul_eq_zero.mp hfac with hquad | hneg
  · linear_combination hquad
  · have hy_neg : y = -1 := by linear_combination hneg
    have hy_sq_ne : y ^ 2 ≠ 1 :=
      hy.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    exfalso
    apply hy_sq_ne
    rw [hy_neg]
    norm_num

lemma complex_one_add_exp_add_inv_norm_eq_abs (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) +
        (Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ =
      |1 + 2 * Real.cos θ| := by
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring_nf
  have hsum : (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        ((1 + 2 * Real.cos θ : ℝ) : ℂ) := by
    rw [hinv, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    apply Complex.ext
    · simp [Real.cos_neg, two_mul]
      ring
    · simp [Real.sin_neg]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]

lemma house_neg {K : Type*} [Field K] [NumberField K] (x : K) :
    house (-x) = house x := by
  unfold house
  simp

lemma house_lt_two_of_golden_polynomial
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_poly : β ^ 2 - β - 1 = 0) : house β < 2 := by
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
  have hmap : (σ β) ^ 2 - σ β - 1 = (0 : ℂ) := by
    simpa only [map_sub, map_pow, map_one, map_zero] using congrArg σ hβ_poly
  have hpoly : (σ β).re ^ 2 - (σ β).re - 1 = 0 := by
    rw [hreal] at hmap
    exact_mod_cast hmap
  rw [hhouse, hreal, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : 0 ≤ (σ β).re
  · rw [abs_of_nonneg hx]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hx)]
    nlinarith

theorem shifted_strict_house_cosine_candidate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β - 1) < 2) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  have hshift_int : IsIntegral ℤ (β - 1) := hβ_int.sub isIntegral_one
  have hshift_real : β - 1 ∈ NumberField.maximalRealSubfield K :=
    sub_mem hβ_real (one_mem _)
  obtain ⟨z, -, -, hz_intZ, d, hdpos, hyd, hshift_eq, hhouse_pack⟩ :=
    SmallHouse.exists_primitiveRoot_lift hshift_int hshift_real hshift
  let L := K⟮z⟯
  let y : L := ⟨z, mem_adjoin_simple_self K z⟩
  change IsPrimitiveRoot y d at hyd
  have hz_intK : IsIntegral K z := hz_intZ.tower_top
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hz_intK
  haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  obtain ⟨hNF, -⟩ := hhouse_pack
  letI : NumberField L := hNF
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hβ_eq : algebraMap K L β = 1 + y + y⁻¹ := by
    rw [map_sub, map_one] at hshift_eq
    linear_combination hshift_eq
  have htrace_le : ∀ u : ℂ, IsPrimitiveRoot u d →
      ‖(1 : ℂ) + u + u⁻¹‖ ≤ house β := by
    intro u hu
    obtain ⟨ψ, hψ⟩ :=
      SmallHouse.exists_rat_embedding_of_primitive_root (L := L) hdpos hyd hu
    change ψ y = u at hψ
    have hu_map : ψ (algebraMap K L β) = (1 : ℂ) + u + u⁻¹ := by
      rw [hβ_eq]
      simp only [map_add, map_one, map_inv₀, hψ]
    calc
      ‖(1 : ℂ) + u + u⁻¹‖ = ‖ψ (algebraMap K L β)‖ := by rw [hu_map]
      _ ≤ @house L _ hNF (algebraMap K L β) :=
        NumberField.norm_embedding_le_house (algebraMap K L β) ψ
      _ = house β := SmallHouse.house_algebraMap_eq (K := K) (L := L) β
  have hdle : d ≤ 8 := by
    by_contra hdnot
    have hd9 : 9 ≤ d := by omega
    let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hu : IsPrimitiveRoot u d := by
      dsimp [u]
      exact Complex.isPrimitiveRoot_exp d hdpos.ne'
    have hle := htrace_le u hu
    let θ : ℝ := 2 * Real.pi / d
    have hdRpos : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have hexp : u = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [u, θ]
      congr 1
      push_cast
      field_simp [hdRpos.ne']
    rw [hexp, complex_one_add_exp_add_inv_norm_eq_abs θ] at hle
    have hθpos : 0 < θ := by
      dsimp [θ]
      positivity
    have hθlt : θ < Real.pi / 4 := by
      dsimp [θ]
      rw [div_lt_iff₀ hdRpos]
      have hdR : (9 : ℝ) ≤ d := by exact_mod_cast hd9
      nlinarith [Real.pi_pos]
    have hquarter_le_pi : Real.pi / 4 ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hcosgt := Real.strictAntiOn_cos
      (show θ ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨hθpos.le, hθlt.le.trans hquarter_le_pi⟩)
      (show Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi from
        ⟨by positivity, hquarter_le_pi⟩) hθlt
    rw [Real.cos_pi_div_four] at hcosgt
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    have hsqrt_gt : (43 : ℝ) / 33 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have hval : (76 : ℝ) / 33 < 1 + 2 * Real.cos θ := by
      nlinarith
    have hval_pos : 0 < 1 + 2 * Real.cos θ := lt_trans (by norm_num) hval
    rw [abs_of_pos hval_pos] at hle
    linarith
  have hmap_inj := (algebraMap K L).injective
  interval_cases d
  · have hy_one : y = 1 := IsPrimitiveRoot.one_right_iff.mp hyd
    have hβ_three : β = 3 := by
      apply hmap_inj
      rw [hβ_eq, hy_one, map_ofNat]
      norm_num
    subst β
    have hhouse : house (3 : K) = 3 := by
      calc
        house (3 : K) = house ((3 : ℤ) : K) := congrArg house (by norm_num)
        _ = 3 := by
          rw [NumberField.house_intCast]
          norm_num
    linarith [hβ_bounds.2]
  · have hy_neg : y = -1 := hyd.eq_neg_one_of_two_right
    have hβ_neg_one : β = -1 := by
      apply hmap_inj
      simp [hβ_eq, hy_neg]
    subst β
    have hhouse : house (-1 : K) = 1 := by
      simpa using NumberField.house_intCast (K := K) (-1)
    linarith [hβ_bounds.1]
  · have htrace : y + y⁻¹ = -1 := primitive_three_add_inv hyd
    have hβ_zero : β = 0 := by
      apply hmap_inj
      rw [hβ_eq, map_zero]
      linear_combination htrace
    subst β
    have hhouse : house (0 : K) = 0 := by
      simpa using NumberField.house_intCast (K := K) 0
    linarith [hβ_bounds.1]
  · have htrace : y + y⁻¹ = 0 := primitive_four_add_inv hyd
    have hβ_one : β = 1 := by
      apply hmap_inj
      rw [hβ_eq, map_one]
      linear_combination htrace
    subst β
    have hhouse : house (1 : K) = 1 := by
      calc
        house (1 : K) = house ((1 : ℤ) : K) := congrArg house (by norm_num)
        _ = 1 := by
          rw [NumberField.house_intCast]
          norm_num
    linarith [hβ_bounds.1]
  · have hmap_poly :
        (algebraMap K L β) ^ 2 - algebraMap K L β - 1 = 0 := by
      rw [hβ_eq]
      exact primitive_five_shift_poly hyd
    have hβ_poly : β ^ 2 - β - 1 = 0 := by
      apply hmap_inj
      simpa only [map_sub, map_pow, map_one, map_zero] using hmap_poly
    have hsmall := house_lt_two_of_golden_polynomial hβ_real hβ_poly
    linarith
  · have htrace : y + y⁻¹ = 1 := primitive_six_add_inv hyd
    have hβ_two : β = 2 := by
      apply hmap_inj
      rw [hβ_eq, map_ofNat]
      linear_combination htrace
    subst β
    have hhouse : house (2 : K) = 2 := by
      calc
        house (2 : K) = house ((2 : ℤ) : K) := congrArg house (by norm_num)
        _ = 2 := by
          rw [NumberField.house_intCast]
          norm_num
    linarith [hβ_bounds.1]
  · have hmap_poly :
        (algebraMap K L β) ^ 3 - 2 * (algebraMap K L β) ^ 2 -
            algebraMap K L β + 1 = 0 := by
      rw [hβ_eq]
      exact primitive_seven_shift_poly hyd
    have hβ_poly : β ^ 3 - 2 * β ^ 2 - β + 1 = 0 := by
      apply hmap_inj
      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat]
        using hmap_poly
    exact PolynomialCases.house_eq_cosine_candidate_of_cubic_eq_zero
      hβ_real hβ_poly hβ_bounds.1
  · let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
    have hu : IsPrimitiveRoot u 8 := by
      dsimp [u]
      exact Complex.isPrimitiveRoot_exp 8 (by norm_num)
    have hle := htrace_le u hu
    have hexp : u = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      dsimp [u]
      congr 1
      push_cast
      ring
    rw [hexp, complex_one_add_exp_add_inv_norm_eq_abs, Real.cos_pi_div_four] at hle
    have hpos : 0 < 1 + 2 * (Real.sqrt 2 / 2) := by positivity
    rw [abs_of_pos hpos] at hle
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    have hsqrt_gt : (43 : ℝ) / 33 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith [hβ_bounds.2]

theorem shifted_house_le_two_cosine_candidate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β - 1) ≤ 2) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  rcases hshift.lt_or_eq with hlt | heq
  · exact shifted_strict_house_cosine_candidate hβ_int hβ_real hβ_bounds hlt
  · have hshift_real : β - 1 ∈ NumberField.maximalRealSubfield K :=
      sub_mem hβ_real (one_mem _)
    rcases Helpers.eq_two_or_neg_two_of_mem_maximalRealSubfield_of_house_eq_two
        hshift_real heq with hpos | hneg
    · have hβ_three : β = 3 := by linear_combination hpos
      subst β
      have hhouse : house (3 : K) = 3 := by
        calc
          house (3 : K) = house ((3 : ℤ) : K) := congrArg house (by norm_num)
          _ = 3 := by
            rw [NumberField.house_intCast]
            norm_num
      linarith [hβ_bounds.2]
    · have hβ_neg_one : β = -1 := by linear_combination hneg
      subst β
      have hhouse : house (-1 : K) = 1 := by
        simpa using NumberField.house_intCast (K := K) (-1)
      linarith [hβ_bounds.1]

theorem either_shift_house_le_two_cosine_candidate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β - 1) ≤ 2 ∨ house (β + 1) ≤ 2) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  rcases hshift with hminus | hplus
  · exact shifted_house_le_two_cosine_candidate hβ_int hβ_real hβ_bounds hminus
  · have hneg_int : IsIntegral ℤ (-β) := hβ_int.neg
    have hneg_real : -β ∈ NumberField.maximalRealSubfield K := neg_mem hβ_real
    have hneg_bounds : 2 < house (-β) ∧ house (-β) < (76 : ℝ) / 33 := by
      simpa [house_neg] using hβ_bounds
    have hneg_shift : house (-β - 1) ≤ 2 := by
      rw [show -β - 1 = -(β + 1) by ring, house_neg]
      exact hplus
    have hresult := shifted_house_le_two_cosine_candidate
      hneg_int hneg_real hneg_bounds hneg_shift
    simpa [house_neg] using hresult

end Submission.ShiftedSmallHouse
