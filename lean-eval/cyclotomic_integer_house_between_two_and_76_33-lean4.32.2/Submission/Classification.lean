import Submission.DegreeCases
import Submission.OrbitMoments
import Submission.CyclotomicRepresentation

open NumberField

namespace Submission.Classification

lemma exists_embedding_re_lt_neg_one_of_house_sub_one_gt_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hshift : 2 < house (β - 1)) :
    ∃ σ : K →+* ℂ, (σ β).re < -1 := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ (β - 1)‖₊)
  have hshift_norm : house (β - 1) = ‖σ (β - 1)‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hβ_norm := Helpers.embedding_norm_lt_of_house_lt hβ_upper σ
  have hβ_abs : |(σ β).re| < (76 : ℝ) / 33 := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_norm
    exact hβ_norm
  have hshift_abs : 2 < |(σ β).re - 1| := by
    rw [hshift_norm, map_sub, map_one, hreal] at hshift
    have hcoerce : ((σ β).re : ℂ) - 1 = (((σ β).re - 1 : ℝ) : ℂ) := by norm_num
    rw [hcoerce, Complex.norm_real, Real.norm_eq_abs] at hshift
    exact hshift
  refine ⟨σ, ?_⟩
  by_cases hnonneg : 0 ≤ (σ β).re - 1
  · rw [abs_of_nonneg hnonneg] at hshift_abs
    have hx_lt_three : (σ β).re < 3 := by
      have := (abs_lt.mp hβ_abs).2
      norm_num at this ⊢
      linarith
    linarith
  · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hshift_abs
    linarith

lemma exists_embedding_one_lt_re_of_house_add_one_gt_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hshift : 2 < house (β + 1)) :
    ∃ σ : K →+* ℂ, 1 < (σ β).re := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ (β + 1)‖₊)
  have hshift_norm : house (β + 1) = ‖σ (β + 1)‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hβ_norm := Helpers.embedding_norm_lt_of_house_lt hβ_upper σ
  have hβ_abs : |(σ β).re| < (76 : ℝ) / 33 := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_norm
    exact hβ_norm
  have hshift_abs : 2 < |(σ β).re + 1| := by
    rw [hshift_norm, map_add, map_one, hreal] at hshift
    have hcoerce : ((σ β).re : ℂ) + 1 = (((σ β).re + 1 : ℝ) : ℂ) := by norm_num
    rw [hcoerce, Complex.norm_real, Real.norm_eq_abs] at hshift
    exact hshift
  refine ⟨σ, ?_⟩
  by_cases hnonneg : 0 ≤ (σ β).re + 1
  · rw [abs_of_nonneg hnonneg] at hshift_abs
    linarith
  · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hshift_abs
    have hx_gt_neg_three : -3 < (σ β).re := by
      have := (abs_lt.mp hβ_abs).1
      norm_num at this ⊢
      linarith
    linarith

lemma exists_embedding_global_min_of_house_sub_one_gt_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hshift : 2 < house (β - 1)) :
    ∃ σ : K →+* ℂ,
      (σ β).re < -1 ∧ ∀ τ : K →+* ℂ, (σ β).re ≤ (τ β).re := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ (β - 1)‖₊)
  have hshift_norm : house (β - 1) = ‖σ (β - 1)‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hβ_norm := Helpers.embedding_norm_lt_of_house_lt hβ_upper σ
  have hβ_abs : |(σ β).re| < (76 : ℝ) / 33 := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_norm
    exact hβ_norm
  have hshift_abs : 2 < |(σ β).re - 1| := by
    rw [hshift_norm, map_sub, map_one, hreal] at hshift
    have hcoerce : ((σ β).re : ℂ) - 1 = (((σ β).re - 1 : ℝ) : ℂ) := by norm_num
    rw [hcoerce, Complex.norm_real, Real.norm_eq_abs] at hshift
    exact hshift
  have hσ_neg : (σ β).re < -1 := by
    by_cases hnonneg : 0 ≤ (σ β).re - 1
    · rw [abs_of_nonneg hnonneg] at hshift_abs
      have hx_lt_three : (σ β).re < 3 := by
        have := (abs_lt.mp hβ_abs).2
        norm_num at this ⊢
        linarith
      linarith
    · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hshift_abs
      linarith
  refine ⟨σ, hσ_neg, fun τ => ?_⟩
  have hτ_im : (τ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real τ
  have hτ_real : τ β = ((τ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hτ_im
  have hτ_le : ‖τ (β - 1)‖ ≤ house (β - 1) :=
    NumberField.norm_embedding_le_house (β - 1) τ
  rw [map_sub, map_one, hτ_real, hshift_norm, map_sub, map_one, hreal] at hτ_le
  have hτ_coerce : ((τ β).re : ℂ) - 1 = (((τ β).re - 1 : ℝ) : ℂ) := by norm_num
  have hσ_coerce : ((σ β).re : ℂ) - 1 = (((σ β).re - 1 : ℝ) : ℂ) := by norm_num
  rw [hτ_coerce, hσ_coerce, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith : (σ β).re - 1 < 0)] at hτ_le
  have hτ_lower : -((τ β).re - 1) ≤ |(τ β).re - 1| := neg_le_abs _
  linarith

lemma exists_embedding_global_max_of_house_add_one_gt_two
    {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hshift : 2 < house (β + 1)) :
    ∃ σ : K →+* ℂ,
      1 < (σ β).re ∧ ∀ τ : K →+* ℂ, (τ β).re ≤ (σ β).re := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
    (fun σ : K →+* ℂ => ‖σ (β + 1)‖₊)
  have hshift_norm : house (β + 1) = ‖σ (β + 1)‖ := by
    rw [NumberField.house_eq_sup', hσ]
    rfl
  have him : (σ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real σ
  have hreal : σ β = ((σ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hβ_norm := Helpers.embedding_norm_lt_of_house_lt hβ_upper σ
  have hβ_abs : |(σ β).re| < (76 : ℝ) / 33 := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hβ_norm
    exact hβ_norm
  have hshift_abs : 2 < |(σ β).re + 1| := by
    rw [hshift_norm, map_add, map_one, hreal] at hshift
    have hcoerce : ((σ β).re : ℂ) + 1 = (((σ β).re + 1 : ℝ) : ℂ) := by norm_num
    rw [hcoerce, Complex.norm_real, Real.norm_eq_abs] at hshift
    exact hshift
  have hσ_pos : 1 < (σ β).re := by
    by_cases hnonneg : 0 ≤ (σ β).re + 1
    · rw [abs_of_nonneg hnonneg] at hshift_abs
      linarith
    · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hshift_abs
      have hx_gt_neg_three : -3 < (σ β).re := by
        have := (abs_lt.mp hβ_abs).1
        norm_num at this ⊢
        linarith
      linarith
  refine ⟨σ, hσ_pos, fun τ => ?_⟩
  have hτ_im : (τ β).im = 0 :=
    Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real τ
  have hτ_real : τ β = ((τ β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hτ_im
  have hτ_le : ‖τ (β + 1)‖ ≤ house (β + 1) :=
    NumberField.norm_embedding_le_house (β + 1) τ
  rw [map_add, map_one, hτ_real, hshift_norm, map_add, map_one, hreal] at hτ_le
  have hτ_coerce : ((τ β).re : ℂ) + 1 = (((τ β).re + 1 : ℝ) : ℂ) := by norm_num
  have hσ_coerce : ((σ β).re : ℂ) + 1 = (((σ β).re + 1 : ℝ) : ℂ) := by norm_num
  rw [hτ_coerce, hσ_coerce, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < (σ β).re + 1)] at hτ_le
  have hτ_upper : (τ β).re + 1 ≤ |(τ β).re + 1| := le_abs_self _
  linarith

theorem cosine_or_two_sided_conjugates
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      (∃ σ : K →+* ℂ, (σ β).re < -1) ∧
      (∃ τ : K →+* ℂ, 1 < (τ β).re) := by
  by_cases hminus : house (β - 1) ≤ 2
  · exact Or.inl (ShiftedSmallHouse.shifted_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds hminus)
  by_cases hplus : house (β + 1) ≤ 2
  · exact Or.inl (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds (Or.inr hplus))
  · right
    exact ⟨exists_embedding_re_lt_neg_one_of_house_sub_one_gt_two
      hβ_real hβ_bounds.2 (lt_of_not_ge hminus),
      exists_embedding_one_lt_re_of_house_add_one_gt_two
        hβ_real hβ_bounds.2 (lt_of_not_ge hplus)⟩

theorem cosine_or_galois_opposite_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      ∃ (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K),
        1 < (ι β).re ∧ (ι (g β)).re < -1 := by
  rcases cosine_or_two_sided_conjugates hβ_int hβ_real hβ_bounds with hcos | hopposite
  · exact Or.inl hcos
  · obtain ⟨⟨σ, hσ⟩, ⟨ι, hι⟩⟩ := hopposite
    obtain ⟨g, hg⟩ := Helpers.exists_aut_comp_eq_embedding n ι σ
    right
    refine ⟨ι, g, hι, ?_⟩
    have hvalue : ι (g β) = σ β := DFunLike.congr_fun hg β
    rw [hvalue]
    exact hσ

theorem cosine_or_galois_extremal_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33) :
    house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      ∃ (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K),
        1 < (ι β).re ∧ (ι (g β)).re < -1 ∧
        (∀ a : K ≃ₐ[ℚ] K, (ι (g β)).re ≤ (ι (a β)).re) ∧
        (∀ a : K ≃ₐ[ℚ] K, (ι (a β)).re ≤ (ι β).re) := by
  by_cases hminus : house (β - 1) ≤ 2
  · exact Or.inl (ShiftedSmallHouse.shifted_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds hminus)
  by_cases hplus : house (β + 1) ≤ 2
  · exact Or.inl (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds (Or.inr hplus))
  · obtain ⟨σ, hσ, hσ_min⟩ := exists_embedding_global_min_of_house_sub_one_gt_two
      hβ_real hβ_bounds.2 (lt_of_not_ge hminus)
    obtain ⟨ι, hι, hι_max⟩ := exists_embedding_global_max_of_house_add_one_gt_two
      hβ_real hβ_bounds.2 (lt_of_not_ge hplus)
    obtain ⟨g, hg⟩ := Helpers.exists_aut_comp_eq_embedding n ι σ
    right
    refine ⟨ι, g, hι, ?_, ?_, ?_⟩
    · have hvalue : ι (g β) = σ β := DFunLike.congr_fun hg β
      rw [hvalue]
      exact hσ
    · intro a
      have hvalue : ι (g β) = σ β := DFunLike.congr_fun hg β
      rw [hvalue]
      exact hσ_min (ι.comp a.toRingHom)
    · intro a
      exact hι_max (ι.comp a.toRingHom)

lemma house_sub_eq_extremal_span
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K)
    (hmin : ∀ a : K ≃ₐ[ℚ] K, (ι (g β)).re ≤ (ι (a β)).re)
    (hmax : ∀ a : K ≃ₐ[ℚ] K, (ι (a β)).re ≤ (ι β).re) :
    house (β - g β) = (ι β).re - (ι (g β)).re := by
  apply le_antisymm
  · obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun τ : K →+* ℂ => ‖τ (β - g β)‖₊)
    obtain ⟨a, ha⟩ := Helpers.exists_aut_comp_eq_embedding n ι τ
    have hτβ : τ β = ι (a β) := by
      have := DFunLike.congr_fun ha β
      exact this.symm
    have hτgβ : τ (g β) = ι ((a * g) β) := by
      have := DFunLike.congr_fun ha (g β)
      change ι (a (g β)) = τ (g β) at this
      change τ (g β) = ι (a (g β))
      exact this.symm
    have hleft_real : ι (a β) = ((ι (a β)).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hβ_real (ι.comp a.toRingHom)
    have hright_real : ι ((a * g) β) = ((ι ((a * g) β)).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hβ_real (ι.comp (a * g).toRingHom)
    rw [NumberField.house_eq_sup', hτ]
    change ‖τ (β - g β)‖ ≤ _
    rw [map_sub, hτβ, hτgβ, hleft_real, hright_real]
    have hcoerce : ((ι (a β)).re : ℂ) - ((ι ((a * g) β)).re : ℂ) =
        ((((ι (a β)).re - (ι ((a * g) β)).re : ℝ)) : ℂ) := by norm_num
    rw [hcoerce, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · have hamin := hmin a
      have hagmax := hmax (a * g)
      linarith
    · have hamax := hmax a
      have hagmin := hmin (a * g)
      linarith
  · have hβ_real' : ι β = ((ι β).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real ι
    have hg_real : ι (g β) = ((ι (g β)).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hβ_real (ι.comp g.toRingHom)
    have horder : (ι (g β)).re ≤ (ι β).re := by simpa using hmin 1
    have hnorm : ‖ι (β - g β)‖ = (ι β).re - (ι (g β)).re := by
      calc
        ‖ι (β - g β)‖ = ‖(((ι β).re - (ι (g β)).re : ℝ) : ℂ)‖ := by
          rw [map_sub, hβ_real', hg_real]
          norm_num
        _ = |(ι β).re - (ι (g β)).re| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ = (ι β).re - (ι (g β)).re :=
          abs_of_nonneg (sub_nonneg.mpr horder)
    rw [← hnorm]
    exact NumberField.norm_embedding_le_house (β - g β) ι

lemma bounded_quadratic_relation_of_two_element_orbit
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (g : K ≃ₐ[ℚ] K) (hg_ne : g β ≠ β)
    (horbit : ∀ a : K ≃ₐ[ℚ] K, a β = β ∨ a β = g β) :
    ∃ a b : ℤ, -4 ≤ a ∧ a ≤ 4 ∧ -5 ≤ b ∧ b ≤ 5 ∧
      β ^ 2 - (a : K) * β + b = 0 := by
  have halg : alg = (DivisionRing.toRatAlgebra : Algebra ℚ K) := Subsingleton.elim _ _
  cases halg
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hg_sq : g (g β) = β := by
    rcases horbit (g * g) with h | h
    · change (g * g) β = β
      exact h
    · have hfix : g β = β := by
        apply g.injective
        change (g * g) β = g β
        exact h
      exact (hg_ne hfix).elim
  have hcomm (a : K ≃ₐ[ℚ] K) : a (g β) = g (a β) := by
    have h := congrArg (fun e : K ≃ₐ[ℚ] K => e β) (Helpers.cyclotomic_aut_comm n a g)
    change (a * g) β = (g * a) β
    exact h
  have hsum_fixed (a : K ≃ₐ[ℚ] K) : a (β + g β) = β + g β := by
    rw [map_add, hcomm]
    rcases horbit a with ha | ha
    · rw [ha]
    · rw [ha, hg_sq, add_comm]
  have hprod_fixed (a : K ≃ₐ[ℚ] K) : a (β * g β) = β * g β := by
    rw [map_mul, hcomm]
    rcases horbit a with ha | ha
    · rw [ha]
    · rw [ha, hg_sq, mul_comm]
  obtain ⟨s, hs⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (β + g β)).mpr hsum_fixed
  obtain ⟨p, hp⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (β * g β)).mpr hprod_fixed
  have hg_int : IsIntegral ℤ (g β) := map_isIntegral_int g.toRingHom hβ_int
  have hs_int : IsIntegral ℤ s := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rw [hs]
    exact hβ_int.add hg_int
  have hp_int : IsIntegral ℤ p := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rw [hp]
    exact hβ_int.mul hg_int
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs_int
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp_int
  have hsum : β + g β = (a : K) := by
    rw [← hs, ← ha]
    norm_num
  have hprod : β * g β = (b : K) := by
    rw [← hp, ← hb]
    norm_num
  have hsum_house : house (β + g β) < (152 : ℝ) / 33 := by
    calc
      house (β + g β) ≤ house β + house (g β) := NumberField.house_add_le β (g β)
      _ = 2 * house β := by rw [Helpers.house_algEquiv]; ring
      _ < (152 : ℝ) / 33 := by nlinarith
  have hprod_house : house (β * g β) < 6 := by
    calc
      house (β * g β) ≤ house β * house (g β) := NumberField.house_mul_le β (g β)
      _ = house β ^ 2 := by rw [Helpers.house_algEquiv]; ring
      _ < ((76 : ℝ) / 33) ^ 2 := by nlinarith [NumberField.house_nonneg β]
      _ < 6 := by norm_num
  have ha_abs_lt : ((|a| : ℤ) : ℝ) < 5 := by
    have hcast : house (a : K) < (152 : ℝ) / 33 := by rwa [← hsum]
    rw [NumberField.house_intCast] at hcast
    norm_num at hcast ⊢
    nlinarith
  have hb_abs_lt : ((|b| : ℤ) : ℝ) < 6 := by
    have hcast : house (b : K) < 6 := by rwa [← hprod]
    rw [NumberField.house_intCast] at hcast
    exact hcast
  have ha_abs : |a| < 5 := by exact_mod_cast ha_abs_lt
  have hb_abs : |b| < 6 := by exact_mod_cast hb_abs_lt
  have ha_bounds := abs_lt.mp ha_abs
  have hb_bounds := abs_lt.mp hb_abs
  refine ⟨a, b, by omega, by omega, by omega, by omega, ?_⟩
  rw [← hsum, ← hprod]
  ring

theorem conclusion_of_two_element_galois_orbit
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (g : K ≃ₐ[ℚ] K) (hg_ne : g β ≠ β)
    (horbit : ∀ a : K ≃ₐ[ℚ] K, a β = β ∨ a β = g β) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  obtain ⟨a, b, ha_lower, ha_upper, hb_lower, hb_upper, hβ_eq⟩ :=
    bounded_quadratic_relation_of_two_element_orbit
      n hβ_int hβ_bounds.2 g hg_ne horbit
  rcases DegreeCases.conclusion_of_bounded_quadratic_relation hβ_real hβ_bounds
      a b ha_lower ha_upper hb_lower hb_upper hβ_eq with hfive | hthirteen
  · exact Or.inr (Or.inl hfive)
  · exact Or.inr (Or.inr (Or.inr (Or.inr hthirteen)))

lemma opposite_pair_difference_house_bounds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K)
    (hpos : 1 < (ι β).re) (hneg : (ι (g β)).re < -1) :
    2 < house (β - g β) ∧ house (β - g β) < (152 : ℝ) / 33 := by
  have hβ_coe : ι β = ((ι β).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hβ_real ι
  have hg_real : ι (g β) = ((ι (g β)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp g.toRingHom)
  constructor
  · have hnorm : 2 < ‖ι (β - g β)‖ := by
      rw [map_sub, hβ_coe, hg_real]
      have hdiff : 0 < (ι β).re - (ι (g β)).re := by linarith
      have hcoerce : ((ι β).re : ℂ) - ((ι (g β)).re : ℂ) =
          (((ι β).re - (ι (g β)).re : ℝ) : ℂ) := by norm_num
      rw [hcoerce, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdiff]
      linarith
    exact lt_of_lt_of_le hnorm (NumberField.norm_embedding_le_house (β - g β) ι)
  · have hsub := NumberField.house_add_le β (-g β)
    rw [ShiftedSmallHouse.house_neg, Helpers.house_algEquiv] at hsub
    have hsub' : house (β - g β) ≤ 2 * house β := by
      simpa [sub_eq_add_neg, two_mul] using hsub
    nlinarith

lemma opposite_pair_difference_data
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K)
    (hpos : 1 < (ι β).re) (hneg : (ι (g β)).re < -1) :
    IsIntegral ℤ (β - g β) ∧
      β - g β ∈ NumberField.maximalRealSubfield K ∧
      2 < house (β - g β) ∧ house (β - g β) < (152 : ℝ) / 33 := by
  have hg_int : IsIntegral ℤ (g β) := map_isIntegral_int g.toRingHom hβ_int
  have hg_real : g β ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro σ
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (σ.comp g.toRingHom)
  exact ⟨hβ_int.sub hg_int, sub_mem hβ_real hg_real,
    opposite_pair_difference_house_bounds hβ_real hβ_upper ι g hpos hneg⟩

lemma opposite_pair_second_moment_data
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K)
    (hpos : 1 < (ι β).re) (hneg : (ι (g β)).re < -1) :
    ∃ z : ℤ,
      2 < (z : ℝ) ∧
      (z : ℝ) < Fintype.card (K ≃ₐ[ℚ] K) * ((76 : ℝ) / 33) ^ 2 ∧
      ∑ a : K ≃ₐ[ℚ] K, (ι (a β)).re ^ 2 = (z : ℝ) := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  obtain ⟨z, hz⟩ := OrbitMoments.sum_embedding_automorphism_re_squares_eq_int
    hβ_int hβ_real ι
  refine ⟨z, ?_, ?_, hz⟩
  · have hgne : g ≠ 1 := by
      intro hg
      subst g
      simp only [AlgEquiv.one_apply] at hneg
      linarith
    have hsum_lower :
        (ι ((1 : K ≃ₐ[ℚ] K) β)).re ^ 2 + (ι (g β)).re ^ 2 ≤
          ∑ a : K ≃ₐ[ℚ] K, (ι (a β)).re ^ 2 := by
      exact Finset.add_le_sum (fun a _ => sq_nonneg (ι (a β)).re)
        (Finset.mem_univ 1) (Finset.mem_univ g) hgne.symm
    rw [hz] at hsum_lower
    simp only [AlgEquiv.one_apply] at hsum_lower
    nlinarith
  · rw [← hz]
    calc
      ∑ a : K ≃ₐ[ℚ] K, (ι (a β)).re ^ 2 <
          ∑ _a : K ≃ₐ[ℚ] K, ((76 : ℝ) / 33) ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro a _
        have him : (ι (a β)).im = 0 := by
          simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
            hβ_real (ι.comp a.toRingHom)
        have hreal : ι (a β) = ((ι (a β)).re : ℂ) := by
          apply Complex.ext
          · simp
          · simpa using him
        have hnorm := Helpers.embedding_norm_lt_of_house_lt hβ_upper
          (ι.comp a.toRingHom)
        have hnorm' : ‖ι (a β)‖ < (76 : ℝ) / 33 := by simpa using hnorm
        rw [hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm'
        nlinarith [sq_abs (ι (a β)).re, abs_nonneg (ι (a β)).re]
      _ = Fintype.card (K ≃ₐ[ℚ] K) * ((76 : ℝ) / 33) ^ 2 := by simp

lemma difference_square_trace_eq_even_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (g : K ≃ₐ[ℚ] K) :
    ∃ z : ℤ, Algebra.trace ℚ K ((β - g β) ^ 2) = ((2 * z : ℤ) : ℚ) := by
  obtain ⟨s, hs⟩ := OrbitMoments.trace_eq_int_of_isIntegral (hβ_int.pow 2)
  obtain ⟨c, hc⟩ := OrbitMoments.trace_eq_int_of_isIntegral
    (hβ_int.mul (map_isIntegral_int g.toRingHom hβ_int))
  have hc' : Algebra.trace ℚ K (β * g β) = (c : ℚ) := by simpa using hc
  refine ⟨s - c, ?_⟩
  have hgtrace : Algebra.trace ℚ K ((g β) ^ 2) = Algebra.trace ℚ K (β ^ 2) := by
    rw [← map_pow]
    exact Algebra.trace_eq_of_algEquiv g (β ^ 2)
  have hsq : (β - g β) ^ 2 = β ^ 2 + (g β) ^ 2 -
      (β * g β + β * g β) := by ring
  rw [hsq, map_sub, map_add, map_add, hgtrace, hs, hc']
  push_cast
  ring

lemma opposite_pair_normalized_second_moment_bounds
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g : K ≃ₐ[ℚ] K)
    (hpos : 1 < (ι β).re) (hneg : (ι (g β)).re < -1) :
    1 ≤ (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) ∧
      (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) < ((76 : ℝ) / 33) ^ 2 ∧
      1 ≤ (Algebra.normalizedTrace ℚ K ((β - g β) ^ 2) : ℝ) ∧
      (Algebra.normalizedTrace ℚ K ((β - g β) ^ 2) : ℝ) < ((152 : ℝ) / 33) ^ 2 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hβ_ne : β ≠ 0 := by
    intro hβ
    subst β
    norm_num at hpos
  obtain ⟨hδ_int, hδ_real, _, hδ_upper⟩ :=
    opposite_pair_difference_data hβ_int hβ_real hβ_upper ι g hpos hneg
  have hδ_ne : β - g β ≠ 0 := by
    intro hδ
    have hmap := congrArg ι hδ
    simp only [map_sub, map_zero, sub_eq_zero] at hmap
    have hre := congrArg Complex.re hmap
    linarith
  exact ⟨OrbitMoments.one_le_normalized_second_moment hβ_int hβ_real hβ_ne ι,
    OrbitMoments.normalized_second_moment_lt_sq_of_house_lt hβ_real hβ_upper ι,
    OrbitMoments.one_le_normalized_second_moment hδ_int hδ_real hδ_ne ι,
    OrbitMoments.normalized_second_moment_lt_sq_of_house_lt hδ_real hδ_upper ι⟩

theorem conclusion_of_transform_cases
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hcases :
      β ^ 4 - 5 * β ^ 2 + 1 = 0 ∨
      house (β ^ 2 - 3) = 2 ∨
      (house (β - 1) ≤ 2 ∨ house (β + 1) ≤ 2) ∨
      house (β ^ 4 - 6 * β ^ 2 + 6) = 2 ∨
      house (β ^ 2 - β - 1) = 2) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  rcases hcases with hfirst | hsqrtFive | hcosine | hfourth | hthirteen
  · exact Or.inl (PolynomialCases.house_eq_first_candidate_of_quartic_eq_zero
      hβ_real hfirst hβ_bounds.1)
  · right
    left
    exact Reductions.house_eq_sqrt_five_of_quadratic_shift_house_eq_two
      hβ_real hβ_bounds hsqrtFive
  · right
    right
    left
    exact ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds hcosine
  · right
    right
    right
    left
    exact Reductions.house_eq_fourth_candidate_of_quartic_transform_house_eq_two
      hβ_real hβ_bounds hfourth
  · right
    right
    right
    right
    exact Reductions.house_eq_quadratic_thirteen_of_transform_house_eq_two
      hβ_real hβ_bounds hthirteen

end Submission.Classification
