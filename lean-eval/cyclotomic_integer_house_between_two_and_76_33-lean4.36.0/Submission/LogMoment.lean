import Submission.LowMoment

open NumberField

namespace Submission.LogMoment

theorem zero_le_sum_log_norm_automorphisms
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x) (hx_ne : x ≠ 0)
    (ι : K →+* ℂ) :
    0 ≤ ∑ g : K ≃ₐ[ℚ] K, Real.log ‖ι (g x)‖ := by
  let G := K ≃ₐ[ℚ] K
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ x) :=
    Algebra.isIntegral_norm ℚ hx_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx_ne
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hnorm_ne
    rw [← hz, hz0]
    norm_num
  have hnormprod := congrArg ι
    (Algebra.norm_eq_prod_automorphisms (K := ℚ) (L := K) x)
  have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext q
    simp
  have hnormprod' : algebraMap ℚ ℂ (Algebra.norm ℚ x) =
      ∏ g : G, ι (g x) := by
    rw [← hcomp]
    simpa only [RingHom.coe_comp, Function.comp_apply, map_prod] using hnormprod
  have hprod : ∏ g : G, ‖ι (g x)‖ = |(z : ℝ)| := by
    calc
      ∏ g : G, ‖ι (g x)‖ = ‖∏ g : G, ι (g x)‖ := by rw [norm_prod]
      _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := by rw [← hnormprod']
      _ = |(z : ℝ)| := by
        have hzC : algebraMap ℚ ℂ (Algebra.norm ℚ x) = (z : ℂ) := by
          rw [← hz]
          norm_num
        rw [hzC]
        exact Complex.norm_intCast z
  have hprod_one : 1 ≤ ∏ g : G, ‖ι (g x)‖ := by
    rw [hprod]
    exact_mod_cast Int.one_le_abs hz_ne
  rw [← Real.log_prod]
  · exact Real.log_nonneg hprod_one
  · intro g _
    rw [norm_ne_zero_iff]
    intro hzero
    apply hx_ne
    exact g.injective (ι.injective (by simpa using hzero))

lemma auxiliary_log_bound
    {t : ℝ} (_ht_nonneg : 0 ≤ t)
    (ht_upper : t < ((76 : ℝ) / 33) ^ 2)
    (ht_four : t ≠ 4) (ht_five : t ≠ 5) :
    t + (5 : ℝ) / 4 * Real.log |t - 5| +
        (1 : ℝ) / 4 * Real.log |t - 4| < (39 : ℝ) / 10 := by
  rcases lt_or_gt_of_ne ht_four with ht4 | ht4
  · have hu : 0 < 5 - t := by linarith
    have hv : 0 < 4 - t := by linarith
    have hu2 : 0 < (5 - t) / 2 := by positivity
    have hv23 : 0 < (4 - t) / ((2 : ℝ) / 3) := by positivity
    have hlogu_eq : Real.log (5 - t) =
        Real.log 2 + Real.log ((5 - t) / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hu2.ne']
      congr 1
      field_simp
    have hlogv_eq : Real.log (4 - t) =
        Real.log ((2 : ℝ) / 3) +
          Real.log ((4 - t) / ((2 : ℝ) / 3)) := by
      rw [← Real.log_mul (by norm_num : ((2 : ℝ) / 3) ≠ 0) hv23.ne']
      congr 1
      field_simp
    have hlogtwo : Real.log 2 < (7 : ℝ) / 10 := by
      have hstep : (407 : ℝ) / 400 < Real.exp ((7 : ℝ) / 400) := by
        convert Real.add_one_lt_exp (by norm_num : (7 : ℝ) / 400 ≠ 0) using 1
        all_goals norm_num
      have hpow : ((407 : ℝ) / 400) ^ 40 <
          Real.exp ((7 : ℝ) / 400) ^ 40 := by
        gcongr
      rw [← Real.exp_nat_mul] at hpow
      have hforty : ((40 : ℕ) : ℝ) * ((7 : ℝ) / 400) = (7 : ℝ) / 10 := by
        norm_num
      rw [hforty] at hpow
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
      have htwo : (2 : ℝ) < ((407 : ℝ) / 400) ^ 40 := by norm_num
      exact htwo.trans hpow
    have hlogtwo_thirds : Real.log ((2 : ℝ) / 3) < -(2 : ℝ) / 5 := by
      have hlog32 : (2 : ℝ) / 5 < Real.log ((3 : ℝ) / 2) := by
        have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ) / 2) (by norm_num)
        convert h using 1 <;> norm_num
      have hinv : Real.log ((2 : ℝ) / 3) = -Real.log ((3 : ℝ) / 2) := by
        rw [show (2 : ℝ) / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num, Real.log_inv]
      rw [hinv]
      linarith
    have hlogu_scaled := Real.log_le_sub_one_of_pos hu2
    have hlogv_scaled := Real.log_le_sub_one_of_pos hv23
    rw [abs_of_neg (by linarith : t - 5 < 0),
      abs_of_neg (by linarith : t - 4 < 0), neg_sub, neg_sub,
      hlogu_eq, hlogv_eq]
    nlinarith
  · rcases lt_or_gt_of_ne ht_five with ht5 | ht5
    · have hu : 0 < 5 - t := by linarith
      have hv : 0 < t - 4 := by linarith
      have hlogu := Real.log_lt_sub_one_of_pos hu (by linarith : 5 - t ≠ 1)
      have hlogv := Real.log_lt_sub_one_of_pos hv (by linarith : t - 4 ≠ 1)
      rw [abs_of_neg (by linarith : t - 5 < 0),
        abs_of_pos (by linarith : 0 < t - 4), neg_sub]
      nlinarith
    · have hu : 0 < t - 5 := by linarith
      have hv : 0 < t - 4 := by linarith
      have hu_delta : t - 5 < (331 : ℝ) / 1089 := by
        norm_num at ht_upper ⊢
        nlinarith
      have hlog_mono : Real.log (t - 5) < Real.log ((331 : ℝ) / 1089) :=
        Real.log_lt_log hu hu_delta
      have hdelta_factor : (331 : ℝ) / 1089 =
          (1 / 3 : ℝ) * (331 / 363 : ℝ) := by norm_num
      have hlog_delta : Real.log ((331 : ℝ) / 1089) =
          -Real.log 3 + Real.log ((331 : ℝ) / 363) := by
        rw [hdelta_factor,
          Real.log_mul (by norm_num : (1 / 3 : ℝ) ≠ 0)
            (by norm_num : (331 / 363 : ℝ) ≠ 0),
          show Real.log (1 / 3 : ℝ) = -Real.log 3 by
            rw [one_div, Real.log_inv]]
      have hlog_ratio := Real.log_lt_sub_one_of_pos
        (by norm_num : (0 : ℝ) < 331 / 363)
        (by norm_num : (331 : ℝ) / 363 ≠ 1)
      have hlogthree : (1097 : ℝ) / 1000 < Real.log 3 := by
        let R : ℝ := 3 * ((9 : ℝ) / 10) ^ 10
        have hlog109 : (2 : ℝ) / 19 < Real.log ((10 : ℝ) / 9) := by
          have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ) / 9) (by norm_num)
          convert h using 1 <;> norm_num
        have hRone : 1 < R := by
          dsimp [R]
          norm_num
        have hlogR : 2 * (R - 1) / (R + 1) < Real.log R := by
          have h := Real.lt_log_one_add_of_pos (x := R - 1) (by linarith)
          convert h using 1 <;> ring_nf
        have hfactor : (3 : ℝ) = ((10 : ℝ) / 9) ^ 10 * R := by
          dsimp [R]
          norm_num
        have hlogeq : Real.log 3 =
            10 * Real.log ((10 : ℝ) / 9) + Real.log R := by
          rw [hfactor, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          norm_num
        rw [hlogeq]
        dsimp [R] at hlogR
        norm_num at hlogR
        nlinarith
      have hlogu : Real.log (t - 5) < -(237 : ℝ) / 200 := by
        rw [hlog_delta] at hlog_mono
        nlinarith
      have hlogv := Real.log_lt_sub_one_of_pos hv (by linarith : t - 4 ≠ 1)
      rw [abs_of_pos hu, abs_of_pos hv]
      norm_num at ht_upper
      nlinarith

theorem normalized_second_moment_lt_39_div_10_of_three_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β) :
    (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) < (39 : ℝ) / 10 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let G := K ≃ₐ[ℚ] K
  let q4 : K := β ^ 2 - 4
  let q5 : K := β ^ 2 - 5
  have hq4_ne : q4 ≠ 0 := by
    simpa [q4] using Cassels.quadratic_shift_ne_zero_of_three_images
      g a hg_ne ha_ne hag_ne (4 : ℤ)
  have hq5_ne : q5 ≠ 0 := by
    simpa [q5] using Cassels.quadratic_shift_ne_zero_of_three_images
      g a hg_ne ha_ne hag_ne (5 : ℤ)
  have hq4_int : IsIntegral ℤ q4 := by
    exact (hβ_int.pow 2).sub (isIntegral_natCast 4)
  have hq5_int : IsIntegral ℤ q5 := by
    exact (hβ_int.pow 2).sub (isIntegral_natCast 5)
  have hlog4 : 0 ≤ ∑ d : G, Real.log ‖ι (d q4)‖ :=
    zero_le_sum_log_norm_automorphisms hq4_int hq4_ne ι
  have hlog5 : 0 ≤ ∑ d : G, Real.log ‖ι (d q5)‖ :=
    zero_le_sum_log_norm_automorphisms hq5_int hq5_ne ι
  have hpoint (d : G) :
      ‖ι (d β)‖ ^ 2 + (5 : ℝ) / 4 * Real.log ‖ι (d q5)‖ +
          (1 : ℝ) / 4 * Real.log ‖ι (d q4)‖ < (39 : ℝ) / 10 := by
    have him : (ι (d β)).im = 0 := by
      simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp d.toRingHom)
    have hreal : ι (d β) = (((ι (d β)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    let r : ℝ := (ι (d β)).re
    have hreal' : ι (d β) = (r : ℂ) := hreal
    let t : ℝ := ‖ι (d β)‖ ^ 2
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_upper : t < ((76 : ℝ) / 33) ^ 2 := by
      have hnorm := Helpers.embedding_norm_lt_of_house_lt
        hβ_upper (ι.comp d.toRingHom)
      change ‖ι (d β)‖ < (76 : ℝ) / 33 at hnorm
      dsimp [t]
      nlinarith [norm_nonneg (ι (d β))]
    have ht_eq : t = r ^ 2 := by
      dsimp [t]
      rw [hreal', Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hq4_map : ι (d q4) = (((r ^ 2 - 4 : ℝ)) : ℂ) := by
      dsimp [q4]
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hq5_map : ι (d q5) = (((r ^ 2 - 5 : ℝ)) : ℂ) := by
      dsimp [q5]
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hq4_norm : ‖ι (d q4)‖ = |t - 4| := by
      rw [hq4_map, Complex.norm_real, Real.norm_eq_abs, ht_eq]
    have hq5_norm : ‖ι (d q5)‖ = |t - 5| := by
      rw [hq5_map, Complex.norm_real, Real.norm_eq_abs, ht_eq]
    have ht_four : t ≠ 4 := by
      intro ht
      have : ‖ι (d q4)‖ = 0 := by rw [hq4_norm, ht]; norm_num
      apply hq4_ne
      apply d.injective
      apply ι.injective
      simpa using norm_eq_zero.mp this
    have ht_five : t ≠ 5 := by
      intro ht
      have : ‖ι (d q5)‖ = 0 := by rw [hq5_norm, ht]; norm_num
      apply hq5_ne
      apply d.injective
      apply ι.injective
      simpa using norm_eq_zero.mp this
    rw [hq4_norm, hq5_norm]
    exact auxiliary_log_bound ht_nonneg ht_upper ht_four ht_five
  have hsum :
      ∑ d : G, (‖ι (d β)‖ ^ 2 +
          (5 : ℝ) / 4 * Real.log ‖ι (d q5)‖ +
          (1 : ℝ) / 4 * Real.log ‖ι (d q4)‖) <
        ∑ _d : G, ((39 : ℝ) / 10) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro d _
    exact hpoint d
  have hsum_beta : ∑ d : G, ‖ι (d β)‖ ^ 2 <
      ((39 : ℝ) / 10) * Fintype.card G := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    nlinarith
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by positivity
  have habs :
      (Fintype.card G : ℝ)⁻¹ * ∑ d : G, ‖ι (d β)‖ ^ 2 < (39 : ℝ) / 10 := by
    calc
      (Fintype.card G : ℝ)⁻¹ * ∑ d : G, ‖ι (d β)‖ ^ 2 <
          (Fintype.card G : ℝ)⁻¹ * (((39 : ℝ) / 10) * Fintype.card G) := by
        exact mul_lt_mul_of_pos_left hsum_beta (inv_pos.mpr hcard_pos)
      _ = (39 : ℝ) / 10 := by field_simp
  rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real n hβ_real ι] at habs
  exact habs

theorem normalized_second_moment_lt_four_of_three_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β) :
    (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) < 4 := by
  have h := normalized_second_moment_lt_39_div_10_of_three_images
    n hβ_int hβ_real hβ_upper ι g a hg_ne ha_ne hag_ne
  norm_num at h ⊢
  linarith

end Submission.LogMoment
