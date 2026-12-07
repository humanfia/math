import Submission.ConductorGap

namespace Submission.Cassels

open NumberField

lemma normalized_trace_eq_orbit_average
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    (x : K) (ι : K →+* ℂ) :
    algebraMap ℚ ℂ (Algebra.normalizedTrace ℚ K x) =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℂ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ι (g x) := by
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul]
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Module.finrank ℚ K := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank ℚ K]
  rw [hcard]
  have htrace := congrArg ι (trace_eq_sum_automorphisms (K := ℚ) (L := K) x)
  simp only [map_sum] at htrace
  have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext q
    simp
  change algebraMap ℚ ℂ
      ((Module.finrank ℚ K : ℚ)⁻¹ * Algebra.trace ℚ K x) = _
  rw [map_mul, map_inv₀]
  rw [← hcomp]
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [htrace]
  simp

lemma absolute_moment_eq_conjugation_trace
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x : K} (ι : K →+* ℂ) (c : K ≃ₐ[ℚ] K)
    (hc : ι.comp c.toRingHom = NumberField.ComplexEmbedding.conjugate ι) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
      (Algebra.normalizedTrace ℚ K (x * c x) : ℝ) := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have havg := normalized_trace_eq_orbit_average (x * c x) ι
  have hterm (g : K ≃ₐ[ℚ] K) :
      ι (g (x * c x)) = Complex.normSq (ι (g x)) := by
    rw [map_mul, map_mul]
    have hcomm : g (c x) = c (g x) := by
      have hgc := Helpers.cyclotomic_aut_comm n g c
      change (g * c) x = (c * g) x
      rw [hgc]
    rw [hcomm]
    have hcval := DFunLike.congr_fun hc (g x)
    change ι (c (g x)) = star (ι (g x)) at hcval
    rw [hcval, Complex.normSq_eq_conj_mul_self]
    change ι (g x) * (starRingEnd ℂ) (ι (g x)) =
      (starRingEnd ℂ) (ι (g x)) * ι (g x)
    ring
  simp_rw [hterm, Complex.normSq_eq_norm_sq] at havg
  apply Complex.ofReal_injective
  push_cast
  simpa [mul_comm] using havg.symm

lemma absolute_moment_algebraMap_eq
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n m : ℕ) [NeZero n] [NeZero m]
    [IsCyclotomicExtension {n} ℚ K]
    (F : IntermediateField ℚ K)
    [IsCyclotomicExtension {m} ℚ F]
    (x : F) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (algebraMap F K x))‖ ^ 2 =
      (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
        ∑ g : F ≃ₐ[ℚ] F, ‖(ι.comp (algebraMap F K)) (g x)‖ ^ 2 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  letI : IsGalois ℚ F := IsCyclotomicExtension.isGalois {m} ℚ F
  obtain ⟨cK, hcK⟩ :=
    Helpers.exists_aut_comp_eq_embedding n ι (NumberField.ComplexEmbedding.conjugate ι)
  let cF : F ≃ₐ[ℚ] F := cK.restrictNormal F
  have hcF :
      (ι.comp (algebraMap F K)).comp cF.toRingHom =
        NumberField.ComplexEmbedding.conjugate (ι.comp (algebraMap F K)) := by
    ext y
    have hcKy := DFunLike.congr_fun hcK (algebraMap F K y)
    change ι (algebraMap F K (cF y)) = star (ι (algebraMap F K y))
    rw [show algebraMap F K (cF y) = cK (algebraMap F K y) by
      exact AlgEquiv.restrictNormal_commutes cK F y]
    exact hcKy
  rw [absolute_moment_eq_conjugation_trace n ι cK hcK,
    absolute_moment_eq_conjugation_trace m (ι.comp (algebraMap F K)) cF hcF]
  have harg :
      algebraMap F K (x * cF x) =
        algebraMap F K x * cK (algebraMap F K x) := by
    rw [map_mul, AlgEquiv.restrictNormal_commutes]
  rw [← harg, Algebra.normalizedTrace_algebraMap_apply ℚ F K]

lemma absolute_moment_intCast
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    (z : ℤ) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (z : K))‖ ^ 2 = (z : ℝ) ^ 2 := by
  simp only [map_intCast, Complex.norm_intCast, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [sq_abs (z : ℝ)]

lemma absolute_moment_mul_eq_of_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {u x : K} (hu : IsOfFinOrder u) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (u * x))‖ ^ 2 =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 := by
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [map_mul, map_mul, norm_mul, mul_pow]
  obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hpow : (ι (g u)) ^ k = 1 := by
    rw [← map_pow, ← map_pow, huk, map_one, map_one]
  have hnorm : ‖ι (g u)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
  rw [hnorm]
  norm_num

theorem isOfFinOrder_of_absolute_moment_lt_three_halves (n : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero n] [IsCyclotomicExtension {n} ℚ K] {β : K},
      IsIntegral ℤ β → β ≠ 0 → (ι : K →+* ℂ) →
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (3 : ℝ) / 2 →
          IsOfFinOrder β := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro K _ _ _ _ _ β hβ_int hβ_ne ι hβ_moment
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
      by_cases hn : n = 1
      · subst n
        obtain ⟨f, hfdeg, hβ⟩ :=
          CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 1 hβ_int
        have hf0 : f.natDegree = 0 := by
          norm_num at hfdeg
          omega
        have hfC := Polynomial.eq_C_of_natDegree_eq_zero hf0
        rw [hfC, Polynomial.eval₂_C] at hβ
        let z : ℤ := f.coeff 0
        have hβz : (z : K) = β := by simpa [z] using hβ
        have hz_ne : z ≠ 0 := by
          intro hz
          apply hβ_ne
          rw [← hβz, hz]
          simp
        have hz_sq : (z : ℝ) ^ 2 < (3 : ℝ) / 2 := by
          rw [← absolute_moment_intCast z ι, hβz]
          exact hβ_moment
        have hz : z = 1 ∨ z = -1 := by
          have hzabs_lt : |z| < 2 := by
            have hzabs_nonneg : (0 : ℝ) ≤ (|z| : ℤ) := by positivity
            have hzabs_sq : (((|z| : ℤ) : ℝ)) ^ 2 = (z : ℝ) ^ 2 := by
              norm_num [sq_abs]
            have hzabs_lt_real : ((|z| : ℤ) : ℝ) < 2 := by
              nlinarith
            exact_mod_cast hzabs_lt_real
          have hz_bounds := abs_lt.mp hzabs_lt
          omega
        rcases hz with hz | hz
        · rw [← hβz, hz, isOfFinOrder_iff_pow_eq_one]
          exact ⟨1, by norm_num⟩
        · rw [← hβz, hz, isOfFinOrder_iff_pow_eq_one]
          exact ⟨2, by norm_num⟩
      obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hn
      obtain ⟨m, rfl⟩ := hpdiv
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : Fact p.Prime := ⟨hp⟩
      have hm_ne : m ≠ 0 := by
        intro hm
        subst m
        exact (NeZero.ne (p * 0)) (by simp)
      letI : NeZero m := ⟨hm_ne⟩
      have hm_lt : m < p * m := by
        simpa using (Nat.mul_lt_mul_right (NeZero.pos m)).2 hp.one_lt
      obtain ⟨f, -, hdecomp⟩ :=
        CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
          (p * m) hβ_int
      have hβ_decomp := hdecomp p hp.pos
      let F := lowerCyclotomicField (K := K) p m
      letI : IsCyclotomicExtension {m} ℚ F :=
        lowerCyclotomicField_isCyclotomic p m
      by_cases hpm : p ∣ m
      · obtain ⟨e, he_ne, -, hformula, he_lower⟩ :=
          exists_repeated_one_term_descent_of_moment_lt_three_halves
            p m hpm f hβ_decomp hβ_ne ι hβ_moment
        let γ : F := ⟨residueBlock (K := K) p m f e, he_lower⟩
        have hγ_int : IsIntegral ℤ γ :=
          isIntegral_intermediateField_of_isIntegral_val F γ
            (residueBlock_isIntegral (K := K) p m f e)
        have hγ_ne : γ ≠ 0 := by
          intro hγ
          apply he_ne
          exact congrArg Subtype.val hγ
        have hu : IsOfFinOrder
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ e.val) :=
          ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isOfFinOrder
            (NeZero.ne (p * m))).pow
        have hγ_coe : algebraMap F K γ = residueBlock (K := K) p m f e := rfl
        let ιF : F →+* ℂ := ι.comp (algebraMap F K)
        have hγ_moment :
            (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
                ∑ a : F ≃ₐ[ℚ] F, ‖ιF (a γ)‖ ^ 2 < (3 : ℝ) / 2 := by
          rw [← absolute_moment_algebraMap_eq (p * m) m F γ ι, hγ_coe,
            ← absolute_moment_mul_eq_of_isOfFinOrder hu ι, ← hformula]
          exact hβ_moment
        have hγ_order : IsOfFinOrder γ :=
          ih m hm_lt hγ_int hγ_ne ιF hγ_moment
        have hγ_order_K : IsOfFinOrder (algebraMap F K γ) :=
          isOfFinOrder_map_of_injective (algebraMap F K).toMonoidHom hγ_order
        rw [hformula]
        exact hu.mul (by simpa only [hγ_coe] using hγ_order_K)
      · have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
        obtain ⟨e, r₀, -, -, hformula⟩ :=
          exists_squarefree_one_term_descent_of_moment_lt_three_halves
            p m hcop f hβ_decomp hβ_ne ι hβ_moment
        have he_lower := squarefreeCoeff_mem_lower (K := K) p m hcop f e
        have hr₀_lower := squarefreeCoeff_mem_lower (K := K) p m hcop f r₀
        let γ : F := ⟨squarefreeCoeff (K := K) p m f e -
          squarefreeCoeff (K := K) p m f r₀, sub_mem he_lower hr₀_lower⟩
        have hγ_int : IsIntegral ℤ γ :=
          isIntegral_intermediateField_of_isIntegral_val F γ
            ((squarefreeCoeff_isIntegral (K := K) p m f e).sub
              (squarefreeCoeff_isIntegral (K := K) p m f r₀))
        have hu := squarefreeWeight_isOfFinOrder (K := K) p m e
        have hγ_ne : γ ≠ 0 := by
          intro hγ
          apply hβ_ne
          rw [hformula]
          have hval := congrArg Subtype.val hγ
          change squarefreeCoeff (K := K) p m f e -
              squarefreeCoeff (K := K) p m f r₀ = 0 at hval
          rw [hval, mul_zero]
        have hγ_coe : algebraMap F K γ =
            squarefreeCoeff (K := K) p m f e -
              squarefreeCoeff (K := K) p m f r₀ := rfl
        let ιF : F →+* ℂ := ι.comp (algebraMap F K)
        have hγ_moment :
            (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
                ∑ a : F ≃ₐ[ℚ] F, ‖ιF (a γ)‖ ^ 2 < (3 : ℝ) / 2 := by
          rw [← absolute_moment_algebraMap_eq (p * m) m F γ ι, hγ_coe,
            ← absolute_moment_mul_eq_of_isOfFinOrder hu ι, ← hformula]
          exact hβ_moment
        have hγ_order : IsOfFinOrder γ :=
          ih m hm_lt hγ_int hγ_ne ιF hγ_moment
        have hγ_order_K : IsOfFinOrder (algebraMap F K γ) :=
          isOfFinOrder_map_of_injective (algebraMap F K).toMonoidHom hγ_order
        rw [hformula]
        exact hu.mul (by simpa only [hγ_coe] using hγ_order_K)

lemma absolute_moment_eq_normalized_second_moment_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x : K} (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 =
      (Algebra.normalizedTrace ℚ K (x ^ 2) : ℝ) := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  rw [OrbitMoments.normalized_second_moment_re_eq_orbit_average hx_real ι]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have him : (ι (g x)).im = 0 := by
    simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
      hx_real (ι.comp g.toRingHom)
  have hreal : ι (g x) = (((ι (g x)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  exact sq_abs (ι (g x)).re

lemma eq_one_or_neg_one_of_isOfFinOrder_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (hx_order : IsOfFinOrder x) (ι : K →+* ℂ) :
    x = 1 ∨ x = -1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx_order
  have hpow : (ι x) ^ k = 1 := by
    rw [← map_pow, hxk, map_one]
  have hnorm : ‖ι x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
  have him : (ι x).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hx_real ι
  have hreal : ι x = (((ι x).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hfactor : ((ι x).re - 1) * ((ι x).re + 1) = 0 := by
    nlinarith [sq_abs (ι x).re]
  rcases mul_eq_zero.mp hfactor with hone | hneg
  · left
    have hre : (ι x).re = 1 := by linarith
    apply ι.injective
    calc
      ι x = (((ι x).re : ℝ) : ℂ) := hreal
      _ = 1 := by exact_mod_cast hre
      _ = ι 1 := by simp
  · right
    have hre : (ι x).re = -1 := by linarith
    apply ι.injective
    calc
      ι x = (((ι x).re : ℝ) : ℂ) := hreal
      _ = -1 := by exact_mod_cast hre
      _ = ι (-1) := by simp

lemma quadratic_shift_ne_zero_of_three_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (z : ℤ) : β ^ 2 - (z : K) ≠ 0 := by
  intro hzero
  have hsq (d : K ≃ₐ[ℚ] K) : (d β) ^ 2 = β ^ 2 := by
    have hd := congrArg d hzero
    simp only [map_sub, map_pow, map_intCast, map_zero] at hd
    linear_combination hd - hzero
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq g) with hg | hg
  · exact hg_ne hg
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq a) with ha | ha
    · exact ha_ne ha
    · exact hag_ne (ha.trans hg.symm)

lemma quadratic_shift_not_isOfFinOrder_of_three_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (z : ℤ) : ¬IsOfFinOrder (β ^ 2 - (z : K)) := by
  intro horder
  have hreal : β ^ 2 - (z : K) ∈ NumberField.maximalRealSubfield K :=
    sub_mem (pow_mem hβ_real 2) (intCast_mem _ z)
  rcases eq_one_or_neg_one_of_isOfFinOrder_of_real hreal horder ι with hone | hneg
  · have hsq (d : K ≃ₐ[ℚ] K) : (d β) ^ 2 = β ^ 2 := by
      have hd := congrArg d hone
      simp only [map_sub, map_pow, map_intCast, map_one] at hd
      linear_combination hd - hone
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq g) with hg | hg
    · exact hg_ne hg
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq a) with ha | ha
      · exact ha_ne ha
      · exact hag_ne (ha.trans hg.symm)
  · have hsq (d : K ≃ₐ[ℚ] K) : (d β) ^ 2 = β ^ 2 := by
      have hd := congrArg d hneg
      simp only [map_sub, map_pow, map_intCast, map_neg, map_one] at hd
      linear_combination hd - hneg
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq g) with hg | hg
    · exact hg_ne hg
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq a) with ha | ha
      · exact ha_ne ha
      · exact hag_ne (ha.trans hg.symm)

lemma three_halves_le_absolute_moment_quadratic_shift
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (z : ℤ) :
    (3 : ℝ) / 2 ≤
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ d : K ≃ₐ[ℚ] K, ‖ι (d (β ^ 2 - (z : K)))‖ ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hne := quadratic_shift_ne_zero_of_three_images g a hg_ne ha_ne hag_ne z
  have hint : IsIntegral ℤ (β ^ 2 - (z : K)) :=
    (hβ_int.pow 2).sub (isIntegral_intCast z)
  have horder := isOfFinOrder_of_absolute_moment_lt_three_halves n
    hint hne ι hlt
  exact quadratic_shift_not_isOfFinOrder_of_three_images
    hβ_real ι g a hg_ne ha_ne hag_ne z horder

lemma normalized_second_moment_lt_51183_div_10228_of_three_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β) :
    (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) <
      (51183 : ℝ) / 10228 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let G := K ≃ₐ[ℚ] K
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ *
    ∑ d : G, ‖ι (d β)‖ ^ 2
  let Q : ℝ := (Fintype.card G : ℝ)⁻¹ *
    ∑ d : G, ‖ι (d (β ^ 2 - ((5 : ℤ) : K)))‖ ^ 2
  have hQlower : (3 : ℝ) / 2 ≤ Q := by
    simpa only [Q, G] using
      (three_halves_le_absolute_moment_quadratic_shift
        n hβ_int hβ_real ι g a hg_ne ha_ne hag_ne (5 : ℤ))
  have hpoint (d : G) :
      ‖ι (d (β ^ 2 - ((5 : ℤ) : K)))‖ ^ 2 <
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
      have hβzero : β = 0 := d.injective (by simpa using hd)
      subst β
      simp at hg_ne
    have hsq : ‖ι (d β)‖ ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [norm_nonneg (ι (d β))]
    have hbeta_norm : ‖ι (d β)‖ ^ 2 = r ^ 2 := by
      calc
        ‖ι (d β)‖ ^ 2 = |r| ^ 2 := by
          rw [hreal', Complex.norm_real, Real.norm_eq_abs]
        _ = r ^ 2 := sq_abs _
    have hshift_map :
        ι (d (β ^ 2 - ((5 : ℤ) : K))) =
          (((r ^ 2 - 5 : ℝ)) : ℂ) := by
      simp only [map_sub, map_pow, map_intCast]
      rw [hreal']
      norm_num
    have hshift_norm :
        ‖ι (d (β ^ 2 - ((5 : ℤ) : K)))‖ ^ 2 =
          (r ^ 2 - 5) ^ 2 := by
      rw [hshift_map, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hbeta_norm] at hsq
    rw [hshift_norm, hbeta_norm]
    have hre_sq_pos : 0 < r ^ 2 := by
      rw [← hbeta_norm]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    nlinarith
  have hQupper : Q < (((76 : ℝ) / 33) ^ 2 - 10) * M + 25 := by
    dsimp only [Q, M]
    have hsum :
        ∑ d : G, ‖ι (d (β ^ 2 - ((5 : ℤ) : K)))‖ ^ 2 <
          ∑ d : G,
            ((((76 : ℝ) / 33) ^ 2 - 10) * ‖ι (d β)‖ ^ 2 + 25) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro d _
      exact hpoint d
    have hcard_pos : 0 < (Fintype.card G : ℝ) := by positivity
    calc
      (Fintype.card G : ℝ)⁻¹ *
          ∑ d : G, ‖ι (d (β ^ 2 - ((5 : ℤ) : K)))‖ ^ 2 <
        (Fintype.card G : ℝ)⁻¹ *
          ∑ d : G,
            ((((76 : ℝ) / 33) ^ 2 - 10) * ‖ι (d β)‖ ^ 2 + 25) := by
          exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcard_pos)
      _ = (((76 : ℝ) / 33) ^ 2 - 10) *
          ((Fintype.card G : ℝ)⁻¹ * ∑ d : G, ‖ι (d β)‖ ^ 2) + 25 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.mul_sum]
            field_simp
  have hMtrace : M = (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) :=
    absolute_moment_eq_normalized_second_moment_of_real n hβ_real ι
  rw [hMtrace] at hQupper
  nlinarith [hQlower, hQupper]

end Submission.Cassels
