import Submission.LowMoment
import Submission.ShiftedSmallHouse

open NumberField IntermediateField

namespace Submission.LargeOrbit

lemma house_sq_eq_nat_of_sq_eq_nat
    {K : Type*} [Field K] [NumberField K] {x : K} (m : ℕ)
    (hx : x ^ 2 = (m : K)) : house x ^ 2 = m := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ x‖₊)
  have hhouse : house x = ‖σ x‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have hmap := congrArg σ hx
  have hnorm := congrArg norm hmap
  simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast] at hnorm
  rw [hhouse]
  exact_mod_cast hnorm

theorem eq_neg_two_or_neg_one_or_zero_of_house_le_two_of_embeddings_lt_one_third
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {γ : K} (hγ_int : IsIntegral ℤ γ)
    (hγ_real : γ ∈ NumberField.maximalRealSubfield K)
    (hγ_house : house γ ≤ 2)
    (hγ_upper : ∀ σ : K →+* ℂ, (σ γ).re < (1 : ℝ) / 3) :
    γ = -2 ∨ γ = -1 ∨ γ = 0 := by
  rcases hγ_house.lt_or_eq with hlt | heq
  · obtain ⟨z, -, -, hz_intZ, d, hdpos, hyd, hγ_eq, -⟩ :=
      SmallHouse.exists_primitiveRoot_lift hγ_int hγ_real hlt
    let L := K⟮z⟯
    let y : L := ⟨z, mem_adjoin_simple_self K z⟩
    change IsPrimitiveRoot y d at hyd
    change algebraMap K L γ = y + y⁻¹ at hγ_eq
    have hz_intK : IsIntegral K z := hz_intZ.tower_top
    haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hz_intK
    haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
    have htrace_upper (u : ℂ) (hu : IsPrimitiveRoot u d) :
        (u + u⁻¹).re < (1 : ℝ) / 3 := by
      obtain ⟨ψ, hψ⟩ :=
        SmallHouse.exists_rat_embedding_of_primitive_root hdpos hyd hu
      have hmap := congrArg ψ hγ_eq
      have hu_map : ψ (algebraMap K L γ) = u + u⁻¹ := by
        simpa only [map_add, map_inv₀, hψ] using hmap
      have hupper := hγ_upper (ψ.comp (algebraMap K L))
      change (ψ (algebraMap K L γ)).re < (1 : ℝ) / 3 at hupper
      rwa [hu_map] at hupper
    have hdle : d ≤ 4 := by
      by_contra hdnot
      have hd5 : 5 ≤ d := by omega
      let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
      have hu : IsPrimitiveRoot u d := by
        dsimp [u]
        exact Complex.isPrimitiveRoot_exp d hdpos.ne'
      have hupper := htrace_upper u hu
      let θ : ℝ := 2 * Real.pi / d
      have hdRpos : 0 < (d : ℝ) := by exact_mod_cast hdpos
      have hexp : u = Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp [u, θ]
        congr 1
        push_cast
        field_simp [hdRpos.ne']
      have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
          Complex.exp ((-θ : ℝ) * Complex.I) := by
        rw [← Complex.exp_neg]
        congr 1
        push_cast
        ring_nf
      have htrace : (u + u⁻¹).re = 2 * Real.cos θ := by
        rw [hexp, hinv, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
        simp [Real.cos_neg, Real.sin_neg]
        rw [Complex.cos_ofReal_re]
        ring
      rw [htrace] at hupper
      have hθ0 : 0 ≤ θ := by
        dsimp [θ]
        positivity
      have hθle : θ ≤ 2 * Real.pi / 5 := by
        dsimp [θ]
        have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd5
        apply div_le_div_of_nonneg_left
        · positivity
        · norm_num
        · exact hdR
      have href_le_pi : 2 * Real.pi / 5 ≤ Real.pi := by
        nlinarith [Real.pi_pos]
      have hcos_le : Real.cos (2 * Real.pi / 5) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0 href_le_pi hθle
      have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by norm_num
      have hsqrt_gt : (5 : ℝ) / 3 < Real.sqrt 5 := by
        nlinarith [Real.sqrt_nonneg 5]
      have hcos_ref : (1 : ℝ) / 6 < Real.cos (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
          Real.cos_two_mul, Real.cos_pi_div_five]
        nlinarith
      nlinarith
    have hmap_inj := (algebraMap K L).injective
    interval_cases d
    · have hy_one : y = 1 := IsPrimitiveRoot.one_right_iff.mp hyd
      have hγ_two : γ = 2 := by
        apply hmap_inj
        rw [hγ_eq, hy_one, map_ofNat]
        norm_num
      let σ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
      have : ((2 : ℂ).re) < (1 : ℝ) / 3 := by
        simpa only [hγ_two, map_ofNat] using hγ_upper σ
      norm_num at this
    · have hy_neg : y = -1 := hyd.eq_neg_one_of_two_right
      left
      apply hmap_inj
      rw [hγ_eq, hy_neg, map_neg, map_ofNat]
      norm_num
    · have htrace : y + y⁻¹ = -1 :=
        ShiftedSmallHouse.primitive_three_add_inv hyd
      right
      left
      apply hmap_inj
      rw [hγ_eq, map_neg, map_one]
      exact htrace
    · have htrace : y + y⁻¹ = 0 :=
        ShiftedSmallHouse.primitive_four_add_inv hyd
      right
      right
      apply hmap_inj
      rw [hγ_eq, map_zero]
      exact htrace
  · rcases Helpers.eq_two_or_neg_two_of_mem_maximalRealSubfield_of_house_eq_two
        hγ_real heq with hpos | hneg
    · let σ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
      have : ((2 : ℂ).re) < (1 : ℝ) / 3 := by
        simpa only [hpos, map_ofNat] using hγ_upper σ
      norm_num at this
    · exact Or.inl hneg

theorem house_eq_sqrt_five_of_quadratic_shift_house_le_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β ^ 2 - 5) ≤ 2) :
    house β = Real.sqrt 5 := by
  have hshift_int : IsIntegral ℤ (β ^ 2 - 5) :=
    (hβ_int.pow 2).sub (isIntegral_natCast 5)
  have hshift_real : β ^ 2 - 5 ∈ NumberField.maximalRealSubfield K :=
    sub_mem (pow_mem hβ_real 2) (natCast_mem _ 5)
  have hshift_upper (σ : K →+* ℂ) :
      (σ (β ^ 2 - 5)).re < (1 : ℝ) / 3 := by
    have him : (σ β).im = 0 :=
      Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
    have hreal : σ β = (((σ β).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_bounds.2 σ
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hmap : σ (β ^ 2 - 5) = ((((σ β).re ^ 2 - 5 : ℝ)) : ℂ) := by
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal]
      norm_num
    rw [hmap]
    simp only [Complex.ofReal_re]
    have hsq : (σ β).re ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      have habs_sq : |(σ β).re| ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
        nlinarith [abs_nonneg (σ β).re]
      simpa only [sq_abs] using habs_sq
    nlinarith
  rcases eq_neg_two_or_neg_one_or_zero_of_house_le_two_of_embeddings_lt_one_third
      hshift_int hshift_real hshift hshift_upper with hnegTwo | hnegOne | hzero
  · have hsq : β ^ 2 = 3 := by linear_combination hnegTwo
    have hhouse_sq := house_sq_eq_nat_of_sq_eq_nat 3 hsq
    exfalso
    norm_num at hhouse_sq
    nlinarith [hβ_bounds.1]
  · have hsq : β ^ 2 = 4 := by linear_combination hnegOne
    have hhouse_sq := house_sq_eq_nat_of_sq_eq_nat 4 hsq
    exfalso
    norm_num at hhouse_sq
    nlinarith [hβ_bounds.1]
  · apply Reductions.house_eq_sqrt_five_of_sq_eq_five
    linear_combination hzero

theorem house_eq_sqrt_five_of_quadratic_shift_six_house_le_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hshift : house (β ^ 2 - 6) ≤ 2) :
    house β = Real.sqrt 5 := by
  have hshift_int : IsIntegral ℤ (β ^ 2 - 6) :=
    (hβ_int.pow 2).sub (isIntegral_natCast 6)
  have hshift_real : β ^ 2 - 6 ∈ NumberField.maximalRealSubfield K :=
    sub_mem (pow_mem hβ_real 2) (natCast_mem _ 6)
  have hshift_upper (σ : K →+* ℂ) :
      (σ (β ^ 2 - 6)).re < (1 : ℝ) / 3 := by
    have him : (σ β).im = 0 :=
      Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
    have hreal : σ β = (((σ β).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_bounds.2 σ
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hmap : σ (β ^ 2 - 6) = ((((σ β).re ^ 2 - 6 : ℝ)) : ℂ) := by
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal]
      norm_num
    rw [hmap]
    simp only [Complex.ofReal_re]
    have hsq : (σ β).re ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      have habs_sq : |(σ β).re| ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
        nlinarith [abs_nonneg (σ β).re]
      simpa only [sq_abs] using habs_sq
    nlinarith
  rcases eq_neg_two_or_neg_one_or_zero_of_house_le_two_of_embeddings_lt_one_third
      hshift_int hshift_real hshift hshift_upper with hnegTwo | hnegOne | hzero
  · have hsq : β ^ 2 = 4 := by linear_combination hnegTwo
    have hhouse_sq := house_sq_eq_nat_of_sq_eq_nat 4 hsq
    exfalso
    norm_num at hhouse_sq
    nlinarith [hβ_bounds.1]
  · apply Reductions.house_eq_sqrt_five_of_sq_eq_five
    linear_combination hnegOne
  · have hsq : β ^ 2 = 6 := by linear_combination hzero
    have hhouse_sq := house_sq_eq_nat_of_sq_eq_nat 6 hsq
    exfalso
    norm_num at hhouse_sq
    nlinarith [hβ_bounds.2]

theorem house_eq_sqrt_five_of_quadratic_shift_moment_lt_five_thirds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ d : K ≃ₐ[ℚ] K, ‖ι (d (β ^ 2 - 5))‖ ^ 2 < (5 : ℝ) / 3) :
    house β = Real.sqrt 5 := by
  have hshift_ne' := Cassels.quadratic_shift_ne_zero_of_three_images
    g a hg_ne ha_ne hag_ne (5 : ℤ)
  have hshift_ne : β ^ 2 - 5 ≠ 0 := by
    simpa using hshift_ne'
  have hshift_int : IsIntegral ℤ (β ^ 2 - 5) :=
    (hβ_int.pow 2).sub (isIntegral_natCast 5)
  have hshift_house := Cassels.house_le_two_of_absolute_moment_lt_five_thirds
    n hshift_int hshift_ne ι hmoment
  exact house_eq_sqrt_five_of_quadratic_shift_house_le_two
    hβ_int hβ_real hβ_bounds hshift_house

theorem house_eq_sqrt_five_of_quadratic_shift_moment_lt_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ d : K ≃ₐ[ℚ] K, ‖ι (d (β ^ 2 - 5))‖ ^ 2 < 2) :
    house β = Real.sqrt 5 := by
  have hshift_ne' := Cassels.quadratic_shift_ne_zero_of_three_images
    g a hg_ne ha_ne hag_ne (5 : ℤ)
  have hshift_ne : β ^ 2 - 5 ≠ 0 := by
    simpa using hshift_ne'
  have hshift_int : IsIntegral ℤ (β ^ 2 - 5) :=
    (hβ_int.pow 2).sub (isIntegral_natCast 5)
  have hshift_house := Cassels.house_le_two_of_absolute_moment_lt_two
    n hshift_int hshift_ne ι hmoment
  exact house_eq_sqrt_five_of_quadratic_shift_house_le_two
    hβ_int hβ_real hβ_bounds hshift_house

lemma quadratic_shift_five_absolute_moment_lt_linear
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33) (hβ_ne : β ≠ 0)
    (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ d : K ≃ₐ[ℚ] K, ‖ι (d (β ^ 2 - 5))‖ ^ 2 <
      (((76 : ℝ) / 33) ^ 2 - 10) *
          ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ d : K ≃ₐ[ℚ] K, ‖ι (d β)‖ ^ 2) + 25 := by
  let G := K ≃ₐ[ℚ] K
  have hpoint (d : G) :
      ‖ι (d (β ^ 2 - 5))‖ ^ 2 <
        (((76 : ℝ) / 33) ^ 2 - 10) * ‖ι (d β)‖ ^ 2 + 25 := by
    have him : (ι (d β)).im = 0 := by
      simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp d.toRingHom)
    have hreal : ι (d β) = (((ι (d β)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    let r : ℝ := (ι (d β)).re
    have hreal' : ι (d β) = (r : ℂ) := hreal
    have hnorm := Helpers.embedding_norm_lt_of_house_lt
      hβ_upper (ι.comp d.toRingHom)
    change ‖ι (d β)‖ < (76 : ℝ) / 33 at hnorm
    have hne : ι (d β) ≠ 0 := by
      intro hzero
      have hd : d β = 0 := ι.injective (by simpa using hzero)
      exact hβ_ne (d.injective (by simpa using hd))
    have hsq : ‖ι (d β)‖ ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [norm_nonneg (ι (d β))]
    have hbeta_norm : ‖ι (d β)‖ ^ 2 = r ^ 2 := by
      calc
        ‖ι (d β)‖ ^ 2 = |r| ^ 2 := by
          rw [hreal', Complex.norm_real, Real.norm_eq_abs]
        _ = r ^ 2 := sq_abs _
    have hshift_map :
        ι (d (β ^ 2 - 5)) = (((r ^ 2 - 5 : ℝ)) : ℂ) := by
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hshift_norm :
        ‖ι (d (β ^ 2 - 5))‖ ^ 2 = (r ^ 2 - 5) ^ 2 := by
      rw [hshift_map, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hbeta_norm] at hsq
    rw [hshift_norm, hbeta_norm]
    have hr_sq_pos : 0 < r ^ 2 := by
      rw [← hbeta_norm]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    nlinarith
  have hsum :
      ∑ d : G, ‖ι (d (β ^ 2 - 5))‖ ^ 2 <
        ∑ d : G, ((((76 : ℝ) / 33) ^ 2 - 10) * ‖ι (d β)‖ ^ 2 + 25) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro d _
    exact hpoint d
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by positivity
  calc
    (Fintype.card G : ℝ)⁻¹ * ∑ d : G, ‖ι (d (β ^ 2 - 5))‖ ^ 2 <
        (Fintype.card G : ℝ)⁻¹ *
          ∑ d : G, ((((76 : ℝ) / 33) ^ 2 - 10) * ‖ι (d β)‖ ^ 2 + 25) := by
      exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcard_pos)
    _ = (((76 : ℝ) / 33) ^ 2 - 10) *
          ((Fintype.card G : ℝ)⁻¹ * ∑ d : G, ‖ι (d β)‖ ^ 2) + 25 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      field_simp

theorem house_eq_sqrt_five_or_normalized_second_moment_lt_12705_div_2557
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β) :
    house β = Real.sqrt 5 ∨
      (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) <
        (12705 : ℝ) / 2557 := by
  let M : ℝ := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
    ∑ d : K ≃ₐ[ℚ] K, ‖ι (d β)‖ ^ 2
  let Q : ℝ := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
    ∑ d : K ≃ₐ[ℚ] K, ‖ι (d (β ^ 2 - 5))‖ ^ 2
  by_cases hQ : Q < (5 : ℝ) / 3
  · left
    exact house_eq_sqrt_five_of_quadratic_shift_moment_lt_five_thirds
      n hβ_int hβ_real hβ_bounds ι g a hg_ne ha_ne hag_ne hQ
  · right
    push Not at hQ
    have hβ_ne : β ≠ 0 := by
      intro hzero
      subst β
      norm_num at hg_ne
    have hupper : Q < (((76 : ℝ) / 33) ^ 2 - 10) * M + 25 := by
      simpa only [Q, M] using
        quadratic_shift_five_absolute_moment_lt_linear (n := n)
          hβ_real hβ_bounds.2 hβ_ne ι
    have hMtrace : M = (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) :=
      Cassels.absolute_moment_eq_normalized_second_moment_of_real
        n hβ_real ι
    rw [← hMtrace]
    nlinarith

theorem house_eq_sqrt_five_or_normalized_second_moment_lt_25047_div_5114
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β) :
    house β = Real.sqrt 5 ∨
      (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) <
        (25047 : ℝ) / 5114 := by
  let M : ℝ := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
    ∑ d : K ≃ₐ[ℚ] K, ‖ι (d β)‖ ^ 2
  let Q : ℝ := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
    ∑ d : K ≃ₐ[ℚ] K, ‖ι (d (β ^ 2 - 5))‖ ^ 2
  by_cases hQ : Q < 2
  · left
    exact house_eq_sqrt_five_of_quadratic_shift_moment_lt_two
      n hβ_int hβ_real hβ_bounds ι g a hg_ne ha_ne hag_ne hQ
  · right
    push Not at hQ
    have hβ_ne : β ≠ 0 := by
      intro hzero
      subst β
      norm_num at hg_ne
    have hupper : Q < (((76 : ℝ) / 33) ^ 2 - 10) * M + 25 := by
      simpa only [Q, M] using
        quadratic_shift_five_absolute_moment_lt_linear (n := n)
          hβ_real hβ_bounds.2 hβ_ne ι
    have hMtrace : M = (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) :=
      Cassels.absolute_moment_eq_normalized_second_moment_of_real
        n hβ_real ι
    rw [← hMtrace]
    nlinarith

end Submission.LargeOrbit
