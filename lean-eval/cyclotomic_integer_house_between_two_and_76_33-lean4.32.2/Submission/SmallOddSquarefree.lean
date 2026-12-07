import Submission.FiveRootThree
import Submission.LowerBudget
import Submission.SmallSquarefree

namespace Submission.SmallOddSquarefree

open NumberField

lemma minpoly_eq_golden_of_sq_sub_self_sub_one_eq_zero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x)
    (hpoly : x ^ 2 - x - 1 = 0) :
    minpoly ℚ x = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X - 1
  have hp_monic : p.Monic := by
    dsimp only [p]
    monicity
    norm_num
  have hp_degree : p.natDegree = 2 := by
    dsimp only [p]
    compute_degree!
  have hx_int_rat : IsIntegral ℚ x := hx_int.tower_top
  have hroot : Polynomial.aeval x p = 0 := by
    simp [p, hpoly]
  have hdvd : minpoly ℚ x ∣ p := minpoly.dvd ℚ x hroot
  have hdegree_le : (minpoly ℚ x).natDegree ≤ 2 := by
    rw [← hp_degree]
    exact Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero
  have hdegree_ne_one : (minpoly ℚ x).natDegree ≠ 1 := by
    intro hdegree
    rw [minpoly.natDegree_eq_one_iff] at hdegree
    obtain ⟨q, hq⟩ := hdegree
    have hq_int : IsIntegral ℤ q := by
      apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
        (FaithfulSMul.algebraMap_injective ℚ K)).mp
      rwa [hq]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, q = z :=
      (hq_int.exists_int_iff_exists_rat).mp ⟨q, rfl⟩
    have hq_poly : q ^ 2 - q - 1 = 0 := by
      apply (algebraMap ℚ K).injective
      simpa only [map_sub, map_pow, map_one, map_zero, hq] using hpoly
    rw [hz] at hq_poly
    rcases lt_or_ge z 1 with hz_lt_one | hz_ge_one
    · by_cases hz_zero : z = 0
      · subst z
        norm_num at hq_poly
      · have hz_le : z ≤ -1 := by omega
        have hz_le_rat : (z : ℚ) ≤ -1 := by exact_mod_cast hz_le
        nlinarith [sq_nonneg ((z : ℚ) + 1)]
    · by_cases hz_one : z = 1
      · subst z
        norm_num at hq_poly
      · have hz_ge : 2 ≤ z := by omega
        have hz_ge_rat : (2 : ℚ) ≤ z := by exact_mod_cast hz_ge
        nlinarith [sq_nonneg ((z : ℚ) - 1)]
  have hdegree_pos : 0 < (minpoly ℚ x).natDegree :=
    minpoly.natDegree_pos hx_int_rat
  have hdegree_ne_zero : (minpoly ℚ x).natDegree ≠ 0 :=
    Nat.ne_of_gt hdegree_pos
  have hdegree_cases :
      (minpoly ℚ x).natDegree = 1 ∨ (minpoly ℚ x).natDegree = 2 := by
    omega
  have hdegree : (minpoly ℚ x).natDegree = 2 :=
    hdegree_cases.resolve_left hdegree_ne_one
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hx_int_rat) hp_monic hdvd
  rw [hdegree, hp_degree]

lemma normalizedTrace_eq_one_half_of_sq_sub_self_sub_one_eq_zero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x)
    (hpoly : x ^ 2 - x - 1 = 0) :
    Algebra.normalizedTrace ℚ K x = (1 : ℚ) / 2 := by
  have hmin := minpoly_eq_golden_of_sq_sub_self_sub_one_eq_zero
    hx_int hpoly
  rw [Algebra.normalizedTrace_minpoly, hmin]
  have hdegree :
      (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  have hnext :
      (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ).nextCoeff = -1 := by
    rw [Polynomial.nextCoeff, hdegree]
    norm_num [Polynomial.coeff_one]
  rw [hdegree, hnext]
  norm_num

lemma absolute_moment_eq_three_halves_of_sq_sub_self_sub_one_eq_zero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x)
    (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (hpoly : x ^ 2 - x - 1 = 0) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = (3 : ℝ) / 2 := by
  rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real
    n hx_real ι]
  have htrace :=
    normalizedTrace_eq_one_half_of_sq_sub_self_sub_one_eq_zero hx_int hpoly
  have hsquare : x ^ 2 = x + 1 := by linear_combination hpoly
  have hone :
      Algebra.normalizedTrace ℚ K (1 : K) = (1 : ℚ) := by
    simpa using
      (Algebra.normalizedTrace_algebraMap_apply_eq_self ℚ K (1 : ℚ))
  rw [hsquare, map_add, htrace, hone]
  norm_num

lemma absolute_moment_eq_one_of_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx : IsOfFinOrder x) (ι : K →+* ℂ) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 1 := by
  obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hnorm (g : K ≃ₐ[ℚ] K) : ‖ι (g x)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ hk.ne'
    rw [← map_pow, ← map_pow, hxk, map_one, map_one]
  simp_rw [hnorm]
  simp

lemma trace_representation_of_real_rootListBudget_two
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {x : K} (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hbudget : TwoPower.HasRootListBudget x 2)
    (hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 2) :
    ∃ u : K, IsOfFinOrder u ∧ x = u + u⁻¹ := by
  obtain ⟨l, hlroot, hlsum, hllen⟩ := hbudget
  have hllen_nat : l.length ≤ 2 := by exact_mod_cast hllen
  rcases l with _ | ⟨u, l⟩
  · simp only [List.sum_nil] at hlsum
    rw [← hlsum] at hmoment
    simp at hmoment
  · rcases l with _ | ⟨v, l⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
      have hu : IsOfFinOrder u := hlroot u (by simp)
      have hu_moment := absolute_moment_eq_one_of_isOfFinOrder hu ι
      rw [hlsum] at hu_moment
      linarith
    · have hl_nil : l = [] := by
        cases l with
        | nil => rfl
        | cons w l =>
            simp only [List.length_cons] at hllen_nat
            omega
      subst l
      simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
      have hu : IsOfFinOrder u := hlroot u (by simp)
      have hv : IsOfFinOrder v := hlroot v (by simp)
      have hx_ne : x ≠ 0 := by
        intro hx
        rw [hx] at hmoment
        simp at hmoment
      have hu_ne := RootGeometry.ne_zero_of_isOfFinOrder hu
      have hv_ne := RootGeometry.ne_zero_of_isOfFinOrder hv
      have hstar : star (ι x) = ι x :=
        Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield hx_real ι
      have hinv : u + v = u⁻¹ + v⁻¹ := by
        apply ι.injective
        calc
          ι (u + v) = ι x := by rw [hlsum]
          _ = star (ι x) := hstar.symm
          _ = star (ι (u + v)) := by rw [hlsum]
          _ = star (ι u) + star (ι v) := by simp only [map_add, star_add]
          _ = ι u⁻¹ + ι v⁻¹ := by
            rw [TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hu,
              TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hv]
          _ = ι (u⁻¹ + v⁻¹) := by rw [map_add]
      have hfactor : (u + v) * (u * v - 1) = 0 := by
        field_simp [hu_ne, hv_ne] at hinv
        linear_combination hinv
      have huv : u * v = 1 := by
        rcases mul_eq_zero.mp hfactor with hsum | hprod
        · exact (hx_ne (hlsum ▸ hsum)).elim
        · exact sub_eq_zero.mp hprod
      have hv_inv : v = u⁻¹ := by
        apply (mul_left_cancel₀ hu_ne)
        rw [huv, mul_inv_cancel₀ hu_ne]
      exact ⟨u, hu, by rw [← hlsum, hv_inv]⟩

lemma complex_exp_trace_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹).re =
        2 * Real.cos θ := by
  have hinv :
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hinv]
  simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

lemma complex_primitive_exp_trace_re (d k : ℕ) (hd : 0 < d) :
    let w : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (d : ℂ)))
    (w + w⁻¹).re = 2 * Real.cos (2 * Real.pi * (k : ℝ) / d) := by
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / d
  have hd_complex : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd_real : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (d : ℂ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
    congr 1
    dsimp only [θ]
    push_cast
    field_simp [hd_complex, hd_real]
  dsimp only
  rw [hexp, complex_exp_trace_re]

lemma one_half_le_cos_of_nonneg_of_le_pi_div_three
    {θ : ℝ} (hθ_nonneg : 0 ≤ θ) (hθ_le : θ ≤ Real.pi / 3) :
    (1 : ℝ) / 2 ≤ Real.cos θ := by
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hθ_nonneg, hθ_le.trans (by nlinarith [Real.pi_pos])⟩
  have hthird_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hcos := Real.antitoneOn_cos hθ_mem hthird_mem hθ_le
  rwa [Real.cos_pi_div_three] at hcos

lemma orderOf_eq_one_or_two_or_four_or_six_or_ten_of_trace_gt_neg_five_sixths
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {u : K} (hu : IsOfFinOrder u)
    (hlower : ∀ φ : K →+* ℂ,
      -(5 : ℝ) / 6 < (φ (u + u⁻¹)).re) :
    orderOf u = 1 ∨ orderOf u = 2 ∨ orderOf u = 4 ∨
      orderOf u = 6 ∨ orderOf u = 10 := by
  let d := orderOf u
  have hd_pos : 0 < d := hu.orderOf_pos
  have hud : IsPrimitiveRoot u d := IsPrimitiveRoot.orderOf u
  by_cases hd_odd : Odd d
  · obtain ⟨k, hdk⟩ := hd_odd
    by_cases hd_one : d = 1
    · exact Or.inl hd_one
    · have hk_pos : 0 < k := by omega
      have hk_coprime : k.Coprime d := by
        rw [hdk, show 2 * k + 1 = 1 + k + k by omega,
          Nat.coprime_add_self_right, Nat.coprime_add_self_right]
        exact Nat.coprime_one_right k
      let w : ℂ :=
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (d : ℂ)))
      have hw : IsPrimitiveRoot w d := by
        dsimp only [w]
        exact Complex.isPrimitiveRoot_exp_of_coprime k d hd_pos.ne' hk_coprime
      obtain ⟨φ, hφ⟩ :=
        SmallHouse.exists_rat_embedding_of_primitive_root hd_pos hud hw
      have htrace := hlower φ
      simp only [map_add, map_inv₀, hφ] at htrace
      have htrace_re :
          (w + w⁻¹).re = 2 * Real.cos (2 * Real.pi * (k : ℝ) / d) :=
        complex_primitive_exp_trace_re d k hd_pos
      rw [htrace_re] at htrace
      have hangle :
          2 * Real.pi * (k : ℝ) / d = Real.pi - Real.pi / d := by
        rw [hdk]
        have hk_den : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk_den]
        norm_num
      rw [hangle, Real.cos_pi_sub] at htrace
      have hd_three : 3 ≤ d := by omega
      have hd_real_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hangle_nonneg : 0 ≤ Real.pi / d := by positivity
      have hangle_le : Real.pi / d ≤ Real.pi / 3 := by
        rw [div_le_div_iff_of_pos_left Real.pi_pos hd_real_pos (by norm_num)]
        exact_mod_cast hd_three
      have hcos :=
        one_half_le_cos_of_nonneg_of_le_pi_div_three hangle_nonneg hangle_le
      linarith
  · have hd_even : Even d := Nat.not_odd_iff_even.mp hd_odd
    obtain ⟨e, hde⟩ := hd_even
    have he_pos : 0 < e := by omega
    by_cases he_even : Even e
    · by_cases he_two : e = 2
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · have he_four : 4 ≤ e := by
          obtain ⟨t, het⟩ := he_even
          omega
        let k := e + 1
        have hk_two : k.Coprime 2 := by
          apply Nat.coprime_two_right.mpr
          exact he_even.add_one
        have hk_e : k.Coprime e := by
          dsimp only [k]
          rw [show e + 1 = 1 + e by omega, Nat.coprime_add_self_left]
          exact Nat.coprime_one_left e
        have hk_coprime : k.Coprime d := by
          rw [hde]
          simpa [two_mul] using Nat.Coprime.mul_right hk_two hk_e
        let w : ℂ :=
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (d : ℂ)))
        have hw : IsPrimitiveRoot w d := by
          dsimp only [w]
          exact Complex.isPrimitiveRoot_exp_of_coprime
            k d hd_pos.ne' hk_coprime
        obtain ⟨φ, hφ⟩ :=
          SmallHouse.exists_rat_embedding_of_primitive_root hd_pos hud hw
        have htrace := hlower φ
        simp only [map_add, map_inv₀, hφ] at htrace
        have htrace_re :
            (w + w⁻¹).re =
              2 * Real.cos (2 * Real.pi * (k : ℝ) / d) :=
          complex_primitive_exp_trace_re d k hd_pos
        rw [htrace_re] at htrace
        have he_real_pos : (0 : ℝ) < e := by exact_mod_cast he_pos
        have hangle :
            2 * Real.pi * (k : ℝ) / d = Real.pi / e + Real.pi := by
          dsimp only [k]
          rw [hde]
          push_cast
          field_simp [he_real_pos.ne']
          ring
        rw [hangle, Real.cos_add_pi] at htrace
        have hsmall_nonneg : 0 ≤ Real.pi / e := by positivity
        have hsmall_le : Real.pi / e ≤ Real.pi / 3 := by
          rw [div_le_div_iff_of_pos_left Real.pi_pos he_real_pos (by norm_num)]
          exact_mod_cast (show 3 ≤ e by omega)
        have hcos :=
          one_half_le_cos_of_nonneg_of_le_pi_div_three
            hsmall_nonneg hsmall_le
        linarith
    · have he_odd : Odd e := Nat.not_even_iff_odd.mp he_even
      by_cases he_seven : 7 ≤ e
      · let k := e + 2
        have hk_odd : Odd k := by
          dsimp only [k]
          exact he_odd.add_even (by norm_num)
        have hk_two : k.Coprime 2 := Nat.coprime_two_right.mpr hk_odd
        have hk_e : k.Coprime e := by
          dsimp only [k]
          rw [show e + 2 = 2 + e by omega, Nat.coprime_add_self_left]
          exact Nat.coprime_two_left.mpr he_odd
        have hk_coprime : k.Coprime d := by
          rw [hde]
          simpa [two_mul] using Nat.Coprime.mul_right hk_two hk_e
        let w : ℂ :=
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (d : ℂ)))
        have hw : IsPrimitiveRoot w d := by
          dsimp only [w]
          exact Complex.isPrimitiveRoot_exp_of_coprime
            k d hd_pos.ne' hk_coprime
        obtain ⟨φ, hφ⟩ :=
          SmallHouse.exists_rat_embedding_of_primitive_root hd_pos hud hw
        have htrace := hlower φ
        simp only [map_add, map_inv₀, hφ] at htrace
        have htrace_re :
            (w + w⁻¹).re =
              2 * Real.cos (2 * Real.pi * (k : ℝ) / d) :=
          complex_primitive_exp_trace_re d k hd_pos
        rw [htrace_re] at htrace
        have he_real_pos : (0 : ℝ) < e := by exact_mod_cast he_pos
        have hangle :
            2 * Real.pi * (k : ℝ) / d =
              2 * Real.pi / e + Real.pi := by
          dsimp only [k]
          rw [hde]
          push_cast
          field_simp [he_real_pos.ne']
          ring
        rw [hangle, Real.cos_add_pi] at htrace
        have hsmall_nonneg : 0 ≤ 2 * Real.pi / e := by positivity
        have hsmall_le : 2 * Real.pi / e ≤ Real.pi / 3 := by
          rw [div_le_iff₀ he_real_pos]
          have he_real : (7 : ℝ) ≤ e := by exact_mod_cast he_seven
          nlinarith [Real.pi_pos]
        have hcos :=
          one_half_le_cos_of_nonneg_of_le_pi_div_three
            hsmall_nonneg hsmall_le
        linarith
      · have he_lt : e < 7 := by omega
        have he_cases : e = 1 ∨ e = 3 ∨ e = 5 := by
          obtain ⟨t, het⟩ := he_odd
          omega
        rcases he_cases with rfl | rfl | rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

theorem no_real_rootListBudget_two_of_all_embeddings_gt_neg_five_sixths
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x)
    (hx_real : x ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hbudget : TwoPower.HasRootListBudget x 2)
    (hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = 2)
    (hlower : ∀ φ : K →+* ℂ, -(5 : ℝ) / 6 < (φ x).re) :
    False := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  obtain ⟨u, hu, hxu⟩ :=
    trace_representation_of_real_rootListBudget_two
      hx_real ι hbudget hmoment
  have horders :=
    orderOf_eq_one_or_two_or_four_or_six_or_ten_of_trace_gt_neg_five_sixths
      hu (fun φ => by simpa only [hxu] using hlower φ)
  have hu_primitive : IsPrimitiveRoot u (orderOf u) :=
    IsPrimitiveRoot.orderOf u
  rcases horders with horder | horder | horder | horder | horder
  · have hu_one : u = 1 := orderOf_eq_one_iff.mp horder
    have hx_two : x = (2 : K) := by rw [hxu, hu_one]; norm_num
    have htwo := Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι
    rw [hx_two] at hmoment
    norm_num at htwo hmoment
    linarith
  · have hu_two : IsPrimitiveRoot u 2 := by simpa [horder] using hu_primitive
    have hu_neg : u = -1 := hu_two.eq_neg_one_of_two_right
    have hx_neg_two : x = (-2 : K) := by rw [hxu, hu_neg]; norm_num
    have htwo := Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι
    rw [hx_neg_two] at hmoment
    norm_num at htwo hmoment
    linarith
  · have hu_four : IsPrimitiveRoot u 4 := by simpa [horder] using hu_primitive
    have htrace : u + u⁻¹ = 0 :=
      ShiftedSmallHouse.primitive_four_add_inv hu_four
    rw [hxu, htrace] at hmoment
    simp at hmoment
  · have hu_six : IsPrimitiveRoot u 6 := by simpa [horder] using hu_primitive
    have htrace : u + u⁻¹ = 1 :=
      ShiftedSmallHouse.primitive_six_add_inv hu_six
    rw [hxu, htrace] at hmoment
    simp at hmoment
  · have hu_ten : IsPrimitiveRoot u 10 := by simpa [horder] using hu_primitive
    have hu_two : IsPrimitiveRoot (u ^ 2) 5 :=
      hu_ten.pow (by norm_num) (by norm_num)
    have hu_five : u ^ 5 = -1 := by
      have hprimitive : IsPrimitiveRoot (u ^ 5) 2 :=
        hu_ten.pow (by norm_num) (by norm_num)
      exact hprimitive.eq_neg_one_of_two_right
    have hu_ne_neg : u ≠ -1 := by
      intro hu_neg
      have hpow_ne := hu_ten.pow_ne_one_of_pos_of_lt
        (show (2 : ℕ) ≠ 0 by norm_num) (show 2 < 10 by norm_num)
      apply hpow_ne
      rw [hu_neg]
      norm_num
    have hcyclo : u ^ 4 - u ^ 3 + u ^ 2 - u + 1 = 0 := by
      have hfac :
          (u + 1) * (u ^ 4 - u ^ 3 + u ^ 2 - u + 1) = 0 := by
        calc
          (u + 1) * (u ^ 4 - u ^ 3 + u ^ 2 - u + 1) =
              u ^ 5 + 1 := by ring
          _ = 0 := by rw [hu_five]; ring
      rcases mul_eq_zero.mp hfac with hu | hpoly
      · exact (hu_ne_neg (eq_neg_of_add_eq_zero_left hu)).elim
      · exact hpoly
    have htrace :
        u + u⁻¹ = 1 + u ^ 2 + (u ^ 2)⁻¹ := by
      have hu_ne := hu_ten.ne_zero (by norm_num)
      field_simp [hu_ne]
      ring_nf at hcyclo ⊢
      linear_combination -hcyclo
    have hpoly : x ^ 2 - x - 1 = 0 := by
      rw [hxu, htrace]
      exact ShiftedSmallHouse.primitive_five_shift_poly hu_two
    have hgolden_moment :=
      absolute_moment_eq_three_halves_of_sq_sub_self_sub_one_eq_zero
        n hx_int hx_real hpoly ι
    linarith

theorem rootListBudget_weighted_sum
    {K I : Type*} [Field K] [DecidableEq I]
    (D : Finset I) (weight term : I → K) (budget : I → ℝ)
    (hweight : ∀ r ∈ D, IsOfFinOrder (weight r))
    (hterm : ∀ r ∈ D, TwoPower.HasRootListBudget (term r) (budget r)) :
    TwoPower.HasRootListBudget
      (∑ r ∈ D, weight r * term r) (∑ r ∈ D, budget r) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      exact ⟨[], by simp, by simp, by simp⟩
  | @insert r D hrD ih =>
      obtain ⟨lr, hlr_root, hlr_sum, hlr_length⟩ :=
        hterm r (by simp)
      obtain ⟨lD, hlD_root, hlD_sum, hlD_length⟩ := ih
        (fun s hs => hweight s (by simp [hs]))
        (fun s hs => hterm s (by simp [hs]))
      let lifted : List K := lr.map (weight r * ·)
      refine ⟨lifted ++ lD, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          exact (hweight r (by simp)).mul (hlr_root v hv)
        · exact hlD_root u hu
      · rw [List.sum_append]
        have hlifted : lifted.sum = weight r * term r := by
          calc
            lifted.sum = weight r * lr.sum := by
              simpa [lifted] using
                (List.sum_map_mul_left lr (fun v : K => v) (weight r))
            _ = weight r * term r := by rw [hlr_sum]
        rw [hlifted, hlD_sum]
        simp only [Finset.sum_insert, hrD, not_false_eq_true]
      · simp only [lifted, List.length_append, List.length_map, Nat.cast_add]
        rw [Finset.sum_insert hrD]
        linarith

theorem rootListBudget_of_baseSupport_moment_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (ι : K →+* ℂ)
    (hbudget :
      (∑ r ∈ SmallSquarefree.baseSupport (K := K) p m f,
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) p m f r -
              Cassels.squarefreeCoeff (K := K) p m f 0))‖ ^ 2) < 4) :
    TwoPower.HasRootListBudget β
      (∑ r ∈ SmallSquarefree.baseSupport (K := K) p m f,
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) p m f r -
              Cassels.squarefreeCoeff (K := K) p m f 0))‖ ^ 2) := by
  classical
  let D : Finset (ZMod p) :=
    SmallSquarefree.baseSupport (K := K) p m f
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  let term : ZMod p → K := fun r =>
    Cassels.squarefreeCoeff (K := K) p m f r -
      Cassels.squarefreeCoeff (K := K) p m f 0
  let budget : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (term r))‖ ^ 2
  have hbudget' : (∑ r ∈ D, budget r) < 4 := by
    simpa only [D, budget, term] using hbudget
  have hterm (r : ZMod p) (hr : r ∈ D) :
      TwoPower.HasRootListBudget (term r) (budget r) := by
    have hr_nonneg : 0 ≤ budget r := by
      dsimp only [budget]
      positivity
    have hr_lt : budget r < 4 := by
      have hr_le : budget r ≤ ∑ s ∈ D, budget s := by
        exact Finset.single_le_sum
          (fun s hs => by
            dsimp only [budget]
            positivity)
          hr
      exact hr_le.trans_lt hbudget'
    apply LowerBudget.rootListBudget_of_mem_lower p m hm
    · dsimp only [term]
      exact (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f 0)
    · dsimp only [term]
      exact sub_mem
        (Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f r)
        (Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f 0)
    · simpa only [budget, term] using hr_lt
  have hsum :
      TwoPower.HasRootListBudget
        (∑ r ∈ D, weight r * term r) (∑ r ∈ D, budget r) :=
    rootListBudget_weighted_sum D weight term budget
      (fun r _ =>
        Cassels.squarefreeWeight_isOfFinOrder (K := K) p m r)
      hterm
  have hformula := SmallSquarefree.baseSupport_formula p m hpm f hβ
  simpa only [D, weight, term, budget, hformula] using hsum

theorem rootListBudget_of_support_moment_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (r₀ : ZMod p)
    (hformula : β = ∑ r ∈
        Finset.univ.filter (fun r =>
          Cassels.squarefreeCoeff (K := K) p m f r ≠
            Cassels.squarefreeCoeff (K := K) p m f r₀),
        Cassels.squarefreeWeight (K := K) p m r *
          (Cassels.squarefreeCoeff (K := K) p m f r -
            Cassels.squarefreeCoeff (K := K) p m f r₀))
    (ι : K →+* ℂ)
    (hbudget :
      (∑ r ∈ Finset.univ.filter (fun r =>
          Cassels.squarefreeCoeff (K := K) p m f r ≠
            Cassels.squarefreeCoeff (K := K) p m f r₀),
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) p m f r -
              Cassels.squarefreeCoeff (K := K) p m f r₀))‖ ^ 2) < 4) :
    TwoPower.HasRootListBudget β
      (∑ r ∈ Finset.univ.filter (fun r =>
          Cassels.squarefreeCoeff (K := K) p m f r ≠
            Cassels.squarefreeCoeff (K := K) p m f r₀),
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) p m f r -
              Cassels.squarefreeCoeff (K := K) p m f r₀))‖ ^ 2) := by
  classical
  let D : Finset (ZMod p) :=
    Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) p m f r ≠
        Cassels.squarefreeCoeff (K := K) p m f r₀
  let weight : ZMod p → K := Cassels.squarefreeWeight (K := K) p m
  let term : ZMod p → K := fun r =>
    Cassels.squarefreeCoeff (K := K) p m f r -
      Cassels.squarefreeCoeff (K := K) p m f r₀
  let budget : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (term r))‖ ^ 2
  have hbudget' : (∑ r ∈ D, budget r) < 4 := by
    simpa only [D, budget, term] using hbudget
  have hterm (r : ZMod p) (hr : r ∈ D) :
      TwoPower.HasRootListBudget (term r) (budget r) := by
    have hr_nonneg : 0 ≤ budget r := by
      dsimp only [budget]
      positivity
    have hr_lt : budget r < 4 := by
      have hr_le : budget r ≤ ∑ s ∈ D, budget s := by
        exact Finset.single_le_sum
          (fun s _ => by
            dsimp only [budget]
            positivity)
          hr
      exact hr_le.trans_lt hbudget'
    apply LowerBudget.rootListBudget_of_mem_lower p m hm
    · dsimp only [term]
      exact (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) p m f r₀)
    · dsimp only [term]
      exact sub_mem
        (Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f r)
        (Cassels.squarefreeCoeff_mem_lower (K := K) p m hpm f r₀)
    · simpa only [budget, term] using hr_lt
  have hsum :
      TwoPower.HasRootListBudget
        (∑ r ∈ D, weight r * term r) (∑ r ∈ D, budget r) :=
    rootListBudget_weighted_sum D weight term budget
      (fun r _ =>
        Cassels.squarefreeWeight_isOfFinOrder (K := K) p m r)
      hterm
  simpa only [D, weight, term, budget, hformula] using hsum

theorem conclusion_of_three_roots
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) {β u v w : K}
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (hu : IsOfFinOrder u) (hv : IsOfFinOrder v) (hw : IsOfFinOrder w)
    (hβ : u + v + w = β)
    (hclass :
      u + v + w ∈ F ∨
        Cassels.IsSumOfTwoRootsOfUnity (u + v + w) ∨
        u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1) :
    β ∈ F ∨ house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  rcases hclass with hlower | htwo | hu_one | hu_neg | hv_one | hv_neg |
      hw_one | hw_neg
  · exact Or.inl (by simpa only [hβ] using hlower)
  · exact Or.inr (Or.inl (by
      apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
      simpa only [hβ] using htwo))
  · right
    right
    apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds
    left
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨v, w, hv, hw, ?_⟩
    rw [← hβ, hu_one]
    ring
  · right
    right
    apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds
    right
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨v, w, hv, hw, ?_⟩
    rw [← hβ, hu_neg]
    ring
  · right
    right
    apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds
    left
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨u, w, hu, hw, ?_⟩
    rw [← hβ, hv_one]
    ring
  · right
    right
    apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds
    right
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨u, w, hu, hw, ?_⟩
    rw [← hβ, hv_neg]
    ring
  · right
    right
    apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds
    left
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨u, v, hu, hv, ?_⟩
    rw [← hβ, hw_one]
    ring
  · right
    right
    apply ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
      hβ_int hβ_real hβ_bounds
    right
    apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
    refine ⟨u, v, hu, hv, ?_⟩
    rw [← hβ, hw_neg]
    ring

theorem conclusion_of_root_list_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (F : IntermediateField ℚ K)
    (hthree : ∀ {u v w : K},
      IsOfFinOrder u → IsOfFinOrder v → IsOfFinOrder w →
      u + v + w ∈ NumberField.maximalRealSubfield K →
      house (u + v + w) < (76 : ℝ) / 33 →
      u + v + w ∈ F ∨
        Cassels.IsSumOfTwoRootsOfUnity (u + v + w) ∨
        u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1)
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    {M : ℝ} (hbudget : TwoPower.HasRootListBudget β M) (hM : M < 4) :
    β ∈ F ∨ house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  obtain ⟨l, hlroot, hlsum, hllen⟩ := hbudget
  have hllen_lt : (l.length : ℝ) < 4 := hllen.trans_lt hM
  have hllen_nat : l.length < 4 := by exact_mod_cast hllen_lt
  rcases l with _ | ⟨u, l⟩
  · simp only [List.sum_nil] at hlsum
    subst β
    exact Or.inl (zero_mem F)
  · rcases l with _ | ⟨v, l⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
      have hu : IsOfFinOrder u := hlroot u (by simp)
      right
      left
      rw [← hlsum, Cassels.house_eq_one_of_isOfFinOrder hu]
      norm_num
    · rcases l with _ | ⟨w, l⟩
      · simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
        have hu : IsOfFinOrder u := hlroot u (by simp)
        have hv : IsOfFinOrder v := hlroot v (by simp)
        right
        left
        apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
        exact ⟨u, v, hu, hv, hlsum.symm⟩
      · have hl_nil : l = [] := by
          cases l with
          | nil => rfl
          | cons z l =>
              simp only [List.length_cons] at hllen_nat
              omega
        subst l
        simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
        have hu : IsOfFinOrder u := hlroot u (by simp)
        have hv : IsOfFinOrder v := hlroot v (by simp)
        have hw : IsOfFinOrder w := hlroot w (by simp)
        have hβ_three : u + v + w = β := by
          rw [← hlsum]
          ring
        apply conclusion_of_three_roots F hβ_int hβ_real hβ_bounds
          hu hv hw hβ_three
        apply hthree hu hv hw
        · rw [hβ_three]
          exact hβ_real
        · rw [hβ_three]
          exact hβ_bounds.2

theorem five_conclusion_of_root_list_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K}
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    {M : ℝ} (hbudget : TwoPower.HasRootListBudget β M) (hM : M < 4) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  apply conclusion_of_root_list_budget
    (Cassels.lowerCyclotomicField (K := K) 5 m)
    (fun hu hv hw hreal hhouse =>
      FiveRootReality.real_sum_three_roots m hpm hu hv hw hreal hhouse)
    hβ_int hβ_real hβ_bounds hbudget hM

theorem seven_conclusion_of_root_list_budget
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K]
    (hpm : Nat.Coprime 7 m) {β : K}
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    {M : ℝ} (hbudget : TwoPower.HasRootListBudget β M) (hM : M < 4) :
    β ∈ Cassels.lowerCyclotomicField (K := K) 7 m ∨
      house β ≤ 2 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
  apply conclusion_of_root_list_budget
    (Cassels.lowerCyclotomicField (K := K) 7 m)
    (fun hu hv hw hreal _ =>
      SevenRootReality.real_sum_three_roots m hpm hu hv hw hreal)
    hβ_int hβ_real hβ_bounds hbudget hM

end Submission.SmallOddSquarefree
