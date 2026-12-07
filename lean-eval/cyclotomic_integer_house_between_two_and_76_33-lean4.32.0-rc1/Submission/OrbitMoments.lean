import Submission.Helpers
import Mathlib.Analysis.MeanInequalities
import Mathlib.FieldTheory.NormalizedTrace

open NumberField

namespace Submission.OrbitMoments

lemma trace_eq_int_of_isIntegral
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx : IsIntegral ℤ x) :
    ∃ z : ℤ, Algebra.trace ℚ K x = (z : ℚ) := by
  have htrace : IsIntegral ℤ (Algebra.trace ℚ K x) :=
    Algebra.isIntegral_trace hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp htrace
  exact ⟨z, hz.symm⟩

lemma sum_automorphisms_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x : K} (hx : IsIntegral ℤ x) :
    ∃ z : ℤ, ∑ g : K ≃ₐ[ℚ] K, g x = (z : K) := by
  obtain ⟨z, hz⟩ := trace_eq_int_of_isIntegral hx
  refine ⟨z, ?_⟩
  rw [← trace_eq_sum_automorphisms, hz]
  norm_num

lemma sum_embedding_automorphism_powers_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x : K} (hx : IsIntegral ℤ x) (ι : K →+* ℂ) (k : ℕ) :
    ∃ z : ℤ, ∑ g : K ≃ₐ[ℚ] K, (ι (g x)) ^ k = (z : ℂ) := by
  obtain ⟨z, hz⟩ := sum_automorphisms_eq_int (hx.pow k)
  refine ⟨z, ?_⟩
  have hmap := congrArg ι hz
  simpa only [map_sum, map_pow, map_intCast] using hmap

lemma sum_embedding_automorphism_mixed_powers_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (ι : K →+* ℂ) (k l : ℕ) :
    ∃ z : ℤ,
      ∑ g : K ≃ₐ[ℚ] K, (ι (g x)) ^ k * (ι (g y)) ^ l = (z : ℂ) := by
  obtain ⟨z, hz⟩ := sum_automorphisms_eq_int ((hx.pow k).mul (hy.pow l))
  refine ⟨z, ?_⟩
  have hmap := congrArg ι hz
  simpa only [map_sum, map_mul, map_pow, map_intCast] using hmap

lemma sum_embedding_automorphism_re_mixed_powers_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (hy_real : y ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (k l : ℕ) :
    ∃ z : ℤ,
      ∑ g : K ≃ₐ[ℚ] K, (ι (g x)).re ^ k * (ι (g y)).re ^ l = (z : ℝ) := by
  obtain ⟨z, hz⟩ := sum_embedding_automorphism_mixed_powers_eq_int hx hy ι k l
  refine ⟨z, ?_⟩
  calc
    ∑ g : K ≃ₐ[ℚ] K, (ι (g x)).re ^ k * (ι (g y)).re ^ l =
        ∑ g : K ≃ₐ[ℚ] K,
          Complex.reCLM ((ι (g x)) ^ k * (ι (g y)) ^ l) := by
      apply Finset.sum_congr rfl
      intro g _
      have hx_im : (ι (g x)).im = 0 := by
        simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hx_real (ι.comp g.toRingHom)
      have hy_im : (ι (g y)).im = 0 := by
        simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hy_real (ι.comp g.toRingHom)
      have hx_coe : ι (g x) = ((ι (g x)).re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa using hx_im
      have hy_coe : ι (g y) = ((ι (g y)).re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa using hy_im
      rw [hx_coe, hy_coe, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      rfl
    _ = Complex.reCLM
        (∑ g : K ≃ₐ[ℚ] K, (ι (g x)) ^ k * (ι (g y)) ^ l) := by
      rw [map_sum]
    _ = Complex.reCLM (z : ℂ) := by rw [hz]
    _ = (z : ℝ) := by simp

lemma sum_embedding_automorphism_re_powers_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x : K} (hx : IsIntegral ℤ x)
    (hx_real : x ∈ NumberField.maximalRealSubfield K) (ι : K →+* ℂ) (k : ℕ) :
    ∃ z : ℤ, ∑ g : K ≃ₐ[ℚ] K, (ι (g x)).re ^ k = (z : ℝ) := by
  obtain ⟨z, hz⟩ := sum_embedding_automorphism_powers_eq_int hx ι k
  refine ⟨z, ?_⟩
  calc
    ∑ g : K ≃ₐ[ℚ] K, (ι (g x)).re ^ k =
        ∑ g : K ≃ₐ[ℚ] K, Complex.reCLM ((ι (g x)) ^ k) := by
      apply Finset.sum_congr rfl
      intro g _
      have him : (ι (g x)).im = 0 := by
        simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hx_real (ι.comp g.toRingHom)
      have hreal : ι (g x) = ((ι (g x)).re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa using him
      rw [hreal]
      rw [← Complex.ofReal_pow]
      rfl
    _ = Complex.reCLM (∑ g : K ≃ₐ[ℚ] K, (ι (g x)) ^ k) := by
      rw [map_sum]
    _ = Complex.reCLM (z : ℂ) := by rw [hz]
    _ = (z : ℝ) := by simp

lemma sum_embedding_automorphism_squares_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x : K} (hx : IsIntegral ℤ x) (ι : K →+* ℂ) :
    ∃ z : ℤ, ∑ g : K ≃ₐ[ℚ] K, (ι (g x)) ^ 2 = (z : ℂ) :=
  sum_embedding_automorphism_powers_eq_int hx ι 2

lemma sum_embedding_automorphism_re_squares_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsGalois ℚ K] {x : K} (hx : IsIntegral ℤ x)
    (hx_real : x ∈ NumberField.maximalRealSubfield K) (ι : K →+* ℂ) :
    ∃ z : ℤ, ∑ g : K ≃ₐ[ℚ] K, (ι (g x)).re ^ 2 = (z : ℝ) :=
  sum_embedding_automorphism_re_powers_eq_int hx hx_real ι 2

theorem normalized_second_moment_eq_orbit_average
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    (β : K) (ι : K →+* ℂ) :
    algebraMap ℚ ℂ (Algebra.normalizedTrace ℚ K (β ^ 2)) =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℂ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, (ι (g β)) ^ 2 := by
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul]
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Module.finrank ℚ K := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank ℚ K]
  rw [hcard]
  have htrace := congrArg ι (trace_eq_sum_automorphisms (K := ℚ) (L := K) (β ^ 2))
  simp only [map_sum, map_pow] at htrace
  have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext q
    simp
  change algebraMap ℚ ℂ ((Module.finrank ℚ K : ℚ)⁻¹ * Algebra.trace ℚ K (β ^ 2)) = _
  rw [map_mul, map_inv₀]
  rw [← hcomp]
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [htrace]
  simp

theorem normalized_second_moment_re_eq_orbit_average
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K) (ι : K →+* ℂ) :
    (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, (ι (g β)).re ^ 2 := by
  have hcomplex := normalized_second_moment_eq_orbit_average β ι
  have hsum : ∑ g : K ≃ₐ[ℚ] K, (ι (g β)) ^ 2 =
      (((∑ g : K ≃ₐ[ℚ] K, (ι (g β)).re ^ 2 : ℝ)) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro g _
    have him : (ι (g β)).im = 0 := by
      simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp g.toRingHom)
    have hreal : ι (g β) = (((ι (g β)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    rw [hreal]
    norm_num
  rw [hsum] at hcomplex
  apply Complex.ofReal_injective
  push_cast
  simpa using hcomplex

theorem normalized_second_moment_lt_sq_of_house_lt
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    {B : ℝ} (hβ_house : house β < B) (ι : K →+* ℂ) :
    (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) < B ^ 2 := by
  rw [normalized_second_moment_re_eq_orbit_average hβ_real ι]
  have hsum : ∑ g : K ≃ₐ[ℚ] K, (ι (g β)).re ^ 2 <
      ∑ _g : K ≃ₐ[ℚ] K, B ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro g _
    have him : (ι (g β)).im = 0 := by
      simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp g.toRingHom)
    have hreal : ι (g β) = (((ι (g β)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    have hnorm := Helpers.embedding_norm_lt_of_house_lt
      hβ_house (ι.comp g.toRingHom)
    change ‖ι (g β)‖ < B at hnorm
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    nlinarith [sq_abs (ι (g β)).re, abs_nonneg (ι (g β)).re]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_pos : 0 < (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) := by positivity
  calc
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, (ι (g β)).re ^ 2 <
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          (Fintype.card (K ≃ₐ[ℚ] K) * B ^ 2) := by
      exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcard_pos)
    _ = B ^ 2 := by field_simp

theorem absolute_second_moment_lt_sq_of_house_lt
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} {B : ℝ} (hβ_house : house β < B) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < B ^ 2 := by
  have hsum : ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 <
      ∑ _g : K ≃ₐ[ℚ] K, B ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro g _
    have hnorm := Helpers.embedding_norm_lt_of_house_lt
      hβ_house (ι.comp g.toRingHom)
    change ‖ι (g β)‖ < B at hnorm
    nlinarith [norm_nonneg (ι (g β))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_pos : 0 < (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) := by positivity
  calc
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 <
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          (Fintype.card (K ≃ₐ[ℚ] K) * B ^ 2) := by
      exact mul_lt_mul_of_pos_left hsum (inv_pos.mpr hcard_pos)
    _ = B ^ 2 := by field_simp

theorem prod_embedding_automorphism_re_eq_norm
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K) (ι : K →+* ℂ) :
    ∏ g : K ≃ₐ[ℚ] K, (ι (g β)).re = (Algebra.norm ℚ β : ℝ) := by
  have hnormprod := congrArg ι (Algebra.norm_eq_prod_automorphisms (K := ℚ) (L := K) β)
  simp only [map_prod] at hnormprod
  have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext q
    simp
  have hnormprod' : algebraMap ℚ ℂ (Algebra.norm ℚ β) =
      ∏ g : K ≃ₐ[ℚ] K, ι (g β) := by
    rw [← hcomp]
    exact hnormprod
  have hprod_real : ∏ g : K ≃ₐ[ℚ] K, ι (g β) =
      (((∏ g : K ≃ₐ[ℚ] K, (ι (g β)).re : ℝ)) : ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro g _
    have him : (ι (g β)).im = 0 := by
      simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp g.toRingHom)
    apply Complex.ext
    · simp
    · simpa using him
  rw [hprod_real] at hnormprod'
  have hre := congrArg Complex.re hnormprod'
  calc
    ∏ g : K ≃ₐ[ℚ] K, (ι (g β)).re =
        Complex.re (algebraMap ℚ ℂ (Algebra.norm ℚ β)) := by
      simpa only [Complex.ofReal_re] using hre.symm
    _ = (Algebra.norm ℚ β : ℝ) := by simp

theorem one_le_absolute_second_moment
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0) (ι : K →+* ℂ) :
    1 ≤ (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 := by
  let G := K ≃ₐ[ℚ] K
  let v : G → ℝ := fun g => ‖ι (g β)‖ ^ 2
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ β) :=
    Algebra.isIntegral_norm ℚ hβ_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ β ≠ 0 := Algebra.norm_ne_zero_iff.mpr hβ_ne
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hnorm_ne
    rw [← hz, hz0]
    norm_num
  have hnormprod := congrArg ι
    (Algebra.norm_eq_prod_automorphisms (K := ℚ) (L := K) β)
  have hcomp : ι.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext q
    simp
  have hnormprod' : algebraMap ℚ ℂ (Algebra.norm ℚ β) =
      ∏ g : G, ι (g β) := by
    rw [← hcomp]
    simpa only [RingHom.coe_comp, Function.comp_apply, map_prod] using hnormprod
  have hprod : ∏ g : G, v g = (z : ℝ) ^ 2 := by
    calc
      ∏ g : G, v g = (∏ g : G, ‖ι (g β)‖) ^ 2 := by
        simpa [v] using Finset.prod_pow (Finset.univ : Finset G) 2
          (fun g : G => ‖ι (g β)‖)
      _ = ‖∏ g : G, ι (g β)‖ ^ 2 := by rw [norm_prod]
      _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ β)‖ ^ 2 := by rw [← hnormprod']
      _ = (z : ℝ) ^ 2 := by
        have hzC : algebraMap ℚ ℂ (Algebra.norm ℚ β) = (z : ℂ) := by
          rw [← hz]
          norm_num
        rw [hzC, Complex.norm_intCast]
        exact sq_abs (z : ℝ)
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz_ne
  have hprod_one : 1 ≤ ∏ g : G, v g := by
    rw [hprod]
    nlinarith [sq_abs (z : ℝ)]
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by positivity
  have hgeom_one : 1 ≤ (∏ g : G, v g) ^ (Fintype.card G : ℝ)⁻¹ :=
    Real.one_le_rpow hprod_one (inv_nonneg.mpr hcard_pos.le)
  have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset G)
    (fun _ : G => (1 : ℝ)) v (by
      intro _ _
      norm_num)
      (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact_mod_cast Fintype.card_pos)
      (by
        intro g _
        exact sq_nonneg ‖ι (g β)‖)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hamgm
  calc
    1 ≤ (∏ g : G, v g) ^ (Fintype.card G : ℝ)⁻¹ := hgeom_one
    _ ≤ (∑ g : G, v g) / Fintype.card G := hamgm
    _ = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, v g := by
      rw [div_eq_mul_inv, mul_comm]

theorem one_le_normalized_second_moment
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (hβ_ne : β ≠ 0)
    (ι : K →+* ℂ) :
    1 ≤ (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) := by
  let G := K ≃ₐ[ℚ] K
  let v : G → ℝ := fun g => (ι (g β)).re ^ 2
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ β) :=
    Algebra.isIntegral_norm ℚ hβ_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ β ≠ 0 := Algebra.norm_ne_zero_iff.mpr hβ_ne
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hnorm_ne
    rw [← hz, hz0]
    norm_num
  have hprod_re := prod_embedding_automorphism_re_eq_norm hβ_real ι
  have hprod : ∏ g : G, v g = (z : ℝ) ^ 2 := by
    calc
      ∏ g : G, v g = (∏ g : G, (ι (g β)).re) ^ 2 := by
        simpa [v] using
          Finset.prod_pow (Finset.univ : Finset G) 2 (fun g : G => (ι (g β)).re)
      _ = (Algebra.norm ℚ β : ℝ) ^ 2 := by rw [hprod_re]
      _ = (z : ℝ) ^ 2 := by
        have hzR : (Algebra.norm ℚ β : ℝ) = (z : ℝ) := by exact_mod_cast hz.symm
        rw [hzR]
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz_ne
  have hprod_one : 1 ≤ ∏ g : G, v g := by
    rw [hprod]
    nlinarith [sq_abs (z : ℝ)]
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by positivity
  have hgeom_one : 1 ≤ (∏ g : G, v g) ^ (Fintype.card G : ℝ)⁻¹ :=
    Real.one_le_rpow hprod_one (inv_nonneg.mpr hcard_pos.le)
  have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset G)
    (fun _ : G => (1 : ℝ)) v (by
      intro _ _
      norm_num)
      (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact_mod_cast Fintype.card_pos)
      (by
        intro g _
        exact sq_nonneg (ι (g β)).re)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hamgm
  rw [normalized_second_moment_re_eq_orbit_average hβ_real ι]
  calc
    1 ≤ (∏ g : G, v g) ^ (Fintype.card G : ℝ)⁻¹ := hgeom_one
    _ ≤ (∑ g : G, v g) / Fintype.card G := hamgm
    _ = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, v g := by
      rw [div_eq_mul_inv, mul_comm]

end Submission.OrbitMoments
