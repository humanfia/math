import Submission.TwoPowerReality

namespace Submission.ThreeTwoPower

open NumberField

noncomputable section

lemma primitive_three_normSq_int_linear (y : ℂ)
    (hy : IsPrimitiveRoot y 3) (a b : ℤ) :
    Complex.normSq ((a : ℂ) * y + b) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hypow : y ^ 3 = 1 := hy.pow_eq_one
  have hynorm : ‖y‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hypow (by norm_num)
  have hynormSq : Complex.normSq y = 1 := by
    rw [Complex.normSq_eq_norm_sq, hynorm]
    norm_num
  have hpoly : y ^ 2 + y + 1 = 0 := by
    have hroot := hy.isRoot_cyclotomic (by norm_num)
    rw [Polynomial.cyclotomic_three] at hroot
    simpa [Polynomial.IsRoot] using hroot
  have hyinv : y⁻¹ = y ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    simpa [pow_succ] using hypow
  have hstar : star y = y⁻¹ :=
    TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
      (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
  have hsum : y.re = -(1 : ℝ) / 2 := by
    have hre := congrArg Complex.re hpoly
    have hstarre := congrArg Complex.re hstar
    rw [hyinv] at hstarre
    change y.re = (y ^ 2).re at hstarre
    simp only [pow_two, Complex.mul_re] at hstarre
    simp only [pow_two, Complex.mul_re, Complex.one_re, Complex.add_re,
      Complex.zero_re] at hre
    nlinarith
  calc
    Complex.normSq ((a : ℂ) * y + b) =
        (a : ℝ) ^ 2 * Complex.normSq y +
          2 * (a : ℝ) * b * y.re + (b : ℝ) ^ 2 := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul, sub_zero, Complex.add_im,
        Complex.mul_im, zero_mul, add_zero]
      ring
    _ = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      rw [hynormSq, hsum]
      push_cast
      ring

lemma primitive_six_normSq_int_linear (y : ℂ)
    (hy : IsPrimitiveRoot y 6) (a b : ℤ) :
    Complex.normSq ((a : ℂ) * y + b) =
      ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hypow : y ^ 6 = 1 := hy.pow_eq_one
  have hynorm : ‖y‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hypow (by norm_num)
  have hynormSq : Complex.normSq y = 1 := by
    rw [Complex.normSq_eq_norm_sq, hynorm]
    norm_num
  have hpoly : y ^ 2 - y + 1 = 0 := by
    have hroot := hy.isRoot_cyclotomic (by norm_num)
    rw [Polynomial.cyclotomic_six] at hroot
    simpa [Polynomial.IsRoot] using hroot
  have hyinv : y⁻¹ = 1 - y := by
    apply inv_eq_of_mul_eq_one_left
    linear_combination -hpoly
  have hstar : star y = y⁻¹ :=
    TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
      (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
  have hsum : y.re = (1 : ℝ) / 2 := by
    have hstarre := congrArg Complex.re hstar
    rw [hyinv] at hstarre
    change y.re = (1 - y).re at hstarre
    simp only [Complex.sub_re, Complex.one_re] at hstarre
    nlinarith
  calc
    Complex.normSq ((a : ℂ) * y + b) =
        (a : ℝ) ^ 2 * Complex.normSq y +
          2 * (a : ℝ) * b * y.re + (b : ℝ) ^ 2 := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul, sub_zero, Complex.add_im,
        Complex.mul_im, zero_mul, add_zero]
      ring
    _ = ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
      rw [hynormSq, hsum]
      push_cast
      ring

lemma eisenstein_three_cases (a b : ℤ)
    (h : a ^ 2 - a * b + b ^ 2 < 4) :
    (a = 0 ∧ b = 0) ∨
    (a = 0 ∧ (b = 1 ∨ b = -1)) ∨
    ((a = 1 ∨ a = -1) ∧ b = 0) ∨
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) ∨
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨
    (a = 1 ∧ b = 2) ∨ (a = -1 ∧ b = -2) ∨
    (a = 2 ∧ b = 1) ∨ (a = -2 ∧ b = -1) := by
  have ha_sq : 3 * a ^ 2 < 16 := by
    nlinarith [sq_nonneg (2 * b - a)]
  have hb_sq : 3 * b ^ 2 < 16 := by
    nlinarith [sq_nonneg (2 * a - b)]
  have ha_lower : -3 < a := by nlinarith
  have ha_upper : a < 3 := by nlinarith
  have hb_lower : -3 < b := by nlinarith
  have hb_upper : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b
  all_goals norm_num at h
  all_goals norm_num

lemma eisenstein_six_cases (a b : ℤ)
    (h : a ^ 2 + a * b + b ^ 2 < 4) :
    (a = 0 ∧ b = 0) ∨
    (a = 0 ∧ (b = 1 ∨ b = -1)) ∨
    ((a = 1 ∨ a = -1) ∧ b = 0) ∨
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) ∨
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) ∨
    (a = 1 ∧ b = -2) ∨ (a = -1 ∧ b = 2) ∨
    (a = 2 ∧ b = -1) ∨ (a = -2 ∧ b = 1) := by
  have ha_sq : 3 * a ^ 2 < 16 := by
    nlinarith [sq_nonneg (2 * b + a)]
  have hb_sq : 3 * b ^ 2 < 16 := by
    nlinarith [sq_nonneg (2 * a + b)]
  have ha_lower : -3 < a := by nlinarith
  have ha_upper : a < 3 := by nlinarith
  have hb_lower : -3 < b := by nlinarith
  have hb_upper : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b
  all_goals norm_num at h
  all_goals norm_num

lemma hasRootListBudget_of_conductor_three
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsCyclotomicExtension {3} ℚ K] {x : K}
    (hx_int : IsIntegral ℤ x) (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 4) :
    TwoPower.HasRootListBudget x
      ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2) := by
  letI : NeZero 3 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  let z : K := IsCyclotomicExtension.zeta 3 ℚ K
  have hz : IsPrimitiveRoot z 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨f, hfdeg, hfx⟩ :=
    CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 3 hx_int
  have hfdeg_one : f.natDegree ≤ 1 := by
    have htot : Nat.totient 3 = 2 := by decide
    rw [htot] at hfdeg
    omega
  obtain ⟨a, b, hf⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one hfdeg_one
  have hx : (a : K) * z + b = x := by
    rw [hf] at hfx
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hfx
    rw [algebraMap_int_eq] at hfx
    simp only [Int.coe_castRingHom] at hfx
    simpa only [z] using hfx
  let N : ℤ := a ^ 2 - a * b + b ^ 2
  have hterm (g : K ≃ₐ[ℚ] K) : ‖ι (g x)‖ ^ 2 = (N : ℝ) := by
    rw [← hx]
    simp only [map_add, map_mul, map_intCast]
    rw [← Complex.normSq_eq_norm_sq]
    exact primitive_three_normSq_int_linear (ι (g z))
      ((hz.map_of_injective g.injective).map_of_injective ι.injective) a b
  have hM_eq :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = (N : ℝ) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by
      positivity
    field_simp
  have hNlt : N < 4 := by
    rw [hM_eq] at hM
    exact_mod_cast hM
  have hone : IsOfFinOrder (1 : K) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨1, by simp⟩
  have hnegone : IsOfFinOrder (-1 : K) := Cassels.finOrder_neg_one
  have hzorder : IsOfFinOrder z := hz.isOfFinOrder (by norm_num)
  have hnegz : IsOfFinOrder (-z) := by
    simpa only [neg_mul, one_mul] using hnegone.mul hzorder
  have hzsq : IsOfFinOrder (z ^ 2) := hzorder.pow
  have hnegzsq : IsOfFinOrder (-(z ^ 2)) := by
    simpa only [neg_mul, one_mul] using hnegone.mul hzsq
  have hsingle {u : K} (hu : IsOfFinOrder u) :
      ∀ v ∈ [u], IsOfFinOrder v := by
    intro v hv
    rw [List.mem_singleton] at hv
    rwa [hv]
  have hbudget (l : List K) (hlroots : ∀ u ∈ l, IsOfFinOrder u)
      (hlsum : l.sum = x) (hlen : (l.length : ℝ) ≤ (N : ℝ)) :
      TwoPower.HasRootListBudget x
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2) := by
    refine ⟨l, hlroots, hlsum, ?_⟩
    rwa [hM_eq]
  rcases eisenstein_three_cases a b hNlt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbudget [] (by simp) (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [1] (hsingle hone) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [-1] (hsingle hnegone) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [z] (hsingle hzorder) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [-z] (hsingle hnegz) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [-(z ^ 2)] (hsingle hnegzsq) (by
      have hpoly : z ^ 2 + z + 1 = 0 := by
        have hroot := hz.isRoot_cyclotomic (by norm_num)
        rw [Polynomial.cyclotomic_three] at hroot
        simpa [Polynomial.IsRoot] using hroot
      rw [← hx]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linear_combination -hpoly)
      (by norm_num [N])
  · exact hbudget [z ^ 2] (hsingle hzsq) (by
      have hpoly : z ^ 2 + z + 1 = 0 := by
        have hroot := hz.isRoot_cyclotomic (by norm_num)
        rw [Polynomial.cyclotomic_three] at hroot
        simpa [Polynomial.IsRoot] using hroot
      rw [← hx]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linear_combination hpoly)
      (by norm_num [N])
  · exact hbudget [z, -1] (by simp [hzorder, hnegone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [-z, 1] (by simp [hnegz, hone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [z, 1, 1] (by simp [hzorder, hone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [-z, -1, -1] (by simp [hnegz, hnegone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [z, z, 1] (by simp [hzorder, hone])
      (by rw [← hx]; norm_num; ring) (by norm_num [N])
  · exact hbudget [-z, -z, -1] (by simp [hnegz, hnegone])
      (by rw [← hx]; norm_num; ring) (by norm_num [N])

lemma hasRootListBudget_of_conductor_six
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [IsCyclotomicExtension {6} ℚ K] {x : K}
    (hx_int : IsIntegral ℤ x) (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 < 4) :
    TwoPower.HasRootListBudget x
      ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2) := by
  letI : NeZero 6 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {6} ℚ K
  let z : K := IsCyclotomicExtension.zeta 6 ℚ K
  have hz : IsPrimitiveRoot z 6 := IsCyclotomicExtension.zeta_spec 6 ℚ K
  obtain ⟨f, hfdeg, hfx⟩ :=
    CyclotomicRepresentation.exists_int_polynomial_eval_zeta_eq 6 hx_int
  have hfdeg_one : f.natDegree ≤ 1 := by
    have htot : Nat.totient 6 = 2 := by decide
    rw [htot] at hfdeg
    omega
  obtain ⟨a, b, hf⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one hfdeg_one
  have hx : (a : K) * z + b = x := by
    rw [hf] at hfx
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hfx
    rw [algebraMap_int_eq] at hfx
    simp only [Int.coe_castRingHom] at hfx
    simpa only [z] using hfx
  let N : ℤ := a ^ 2 + a * b + b ^ 2
  have hterm (g : K ≃ₐ[ℚ] K) : ‖ι (g x)‖ ^ 2 = (N : ℝ) := by
    rw [← hx]
    simp only [map_add, map_mul, map_intCast]
    rw [← Complex.normSq_eq_norm_sq]
    exact primitive_six_normSq_int_linear (ι (g z))
      ((hz.map_of_injective g.injective).map_of_injective ι.injective) a b
  have hM_eq :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2 = (N : ℝ) := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by
      positivity
    field_simp
  have hNlt : N < 4 := by
    rw [hM_eq] at hM
    exact_mod_cast hM
  have hone : IsOfFinOrder (1 : K) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨1, by simp⟩
  have hnegone : IsOfFinOrder (-1 : K) := Cassels.finOrder_neg_one
  have hzorder : IsOfFinOrder z := hz.isOfFinOrder (by norm_num)
  have hnegz : IsOfFinOrder (-z) := by
    simpa only [neg_mul, one_mul] using hnegone.mul hzorder
  have hzsq : IsOfFinOrder (z ^ 2) := hzorder.pow
  have hnegzsq : IsOfFinOrder (-(z ^ 2)) := by
    simpa only [neg_mul, one_mul] using hnegone.mul hzsq
  have hsingle {u : K} (hu : IsOfFinOrder u) :
      ∀ v ∈ [u], IsOfFinOrder v := by
    intro v hv
    rw [List.mem_singleton] at hv
    rwa [hv]
  have hbudget (l : List K) (hlroots : ∀ u ∈ l, IsOfFinOrder u)
      (hlsum : l.sum = x) (hlen : (l.length : ℝ) ≤ (N : ℝ)) :
      TwoPower.HasRootListBudget x
        ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2) := by
    refine ⟨l, hlroots, hlsum, ?_⟩
    rwa [hM_eq]
  rcases eisenstein_six_cases a b hNlt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbudget [] (by simp) (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [1] (hsingle hone) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [-1] (hsingle hnegone) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [z] (hsingle hzorder) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [-z] (hsingle hnegz) (by rw [← hx]; norm_num)
      (by norm_num [N])
  · exact hbudget [z ^ 2] (hsingle hzsq) (by
      have hpoly : z ^ 2 - z + 1 = 0 := by
        have hroot := hz.isRoot_cyclotomic (by norm_num)
        rw [Polynomial.cyclotomic_six] at hroot
        simpa [Polynomial.IsRoot] using hroot
      rw [← hx]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linear_combination hpoly)
      (by norm_num [N])
  · exact hbudget [-(z ^ 2)] (hsingle hnegzsq) (by
      have hpoly : z ^ 2 - z + 1 = 0 := by
        have hroot := hz.isRoot_cyclotomic (by norm_num)
        rw [Polynomial.cyclotomic_six] at hroot
        simpa [Polynomial.IsRoot] using hroot
      rw [← hx]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linear_combination -hpoly)
      (by norm_num [N])
  · exact hbudget [z, 1] (by simp [hzorder, hone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [-z, -1] (by simp [hnegz, hnegone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [z, -1, -1] (by simp [hzorder, hnegone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [-z, 1, 1] (by simp [hnegz, hone])
      (by rw [← hx]; norm_num) (by norm_num [N])
  · exact hbudget [z, z, -1] (by simp [hzorder, hnegone])
      (by rw [← hx]; norm_num; ring) (by norm_num [N])
  · exact hbudget [-z, -z, 1] (by simp [hnegz, hone])
      (by rw [← hx]; norm_num; ring) (by norm_num [N])

theorem hasRootListBudget_of_three_two_power (k : ℕ) :
    ∀ {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero (3 * 2 ^ k)] [IsCyclotomicExtension {3 * 2 ^ k} ℚ K]
      {x : K}, IsIntegral ℤ x → (ι : K →+* ℂ) →
      let M := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x)‖ ^ 2
      M < 4 → TwoPower.HasRootListBudget x M := by
  induction k using Nat.twoStepInduction with
  | zero =>
      intro K _ _ _ _ _ x hx_int ι M hM
      have hcycl : IsCyclotomicExtension {3} ℚ K := by
        simpa using (inferInstance : IsCyclotomicExtension {3 * 2 ^ 0} ℚ K)
      letI : IsCyclotomicExtension {3} ℚ K := hcycl
      exact hasRootListBudget_of_conductor_three hx_int ι hM
  | one =>
      intro K _ _ _ _ _ x hx_int ι M hM
      have hcycl : IsCyclotomicExtension {6} ℚ K := by
        simpa using (inferInstance : IsCyclotomicExtension {3 * 2 ^ 1} ℚ K)
      letI : IsCyclotomicExtension {6} ℚ K := hcycl
      exact hasRootListBudget_of_conductor_six hx_int ι hM
  | more k ih ih' =>
      intro K _ _ _ _ _ x hx_int ι M hM
      let m : ℕ := 3 * 2 ^ (k + 1)
      have hm_ne : m ≠ 0 := by positivity
      letI : NeZero m := ⟨hm_ne⟩
      letI : NeZero 2 := ⟨by norm_num⟩
      letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have hn : 3 * 2 ^ (k + 2) = 2 * m := by
        dsimp [m]
        ring
      have hcycl : IsCyclotomicExtension {2 * m} ℚ K := by
        simpa only [← hn] using (inferInstance :
          IsCyclotomicExtension {3 * 2 ^ (k + 2)} ℚ K)
      letI : IsCyclotomicExtension {2 * m} ℚ K := hcycl
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {2 * m} ℚ K
      obtain ⟨f, -, hdecomp⟩ :=
        CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
          (2 * m) hx_int
      have hx_decomp := hdecomp 2 (by norm_num)
      let F := Cassels.lowerCyclotomicField (K := K) 2 m
      letI : IsCyclotomicExtension {m} ℚ F :=
        Cassels.lowerCyclotomicField_isCyclotomic 2 m
      let block : ZMod 2 → K := Cassels.residueBlock (K := K) 2 m f
      let momentK : ZMod 2 → ℝ := fun r =>
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
      have hmoment : M = momentK 0 + momentK 1 := by
        have h := Cassels.absolute_moment_eq_sum_residueBlocks
          2 m (by
            refine ⟨3 * 2 ^ k, ?_⟩
            simp [m, pow_succ]
            ring) f hx_decomp ι
        change M = ∑ r : ZMod 2, momentK r at h
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide] at h
        simpa using h
      have hmoment_nonneg (r : ZMod 2) : 0 ≤ momentK r := by
        dsimp [momentK]
        positivity
      let γ : ZMod 2 → F := fun r =>
        ⟨block r, Cassels.residueBlock_mem_lower 2 m f r⟩
      let ιF : F →+* ℂ := ι.comp (algebraMap F K)
      let momentF : ZMod 2 → ℝ := fun r =>
        (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
          ∑ g : F ≃ₐ[ℚ] F, ‖ιF (g (γ r))‖ ^ 2
      have hmoment_eq (r : ZMod 2) : momentK r = momentF r := by
        dsimp only [momentK, momentF, ιF]
        rw [← show algebraMap F K (γ r) = block r from rfl]
        exact Cassels.absolute_moment_algebraMap_eq (2 * m) m F (γ r) ι
      have hmomentF_lt (r : ZMod 2) : momentF r < 4 := by
        rw [← hmoment_eq]
        have hr_le : momentK r ≤ momentK 0 + momentK 1 := by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hr with rfl | rfl
          · linarith [hmoment_nonneg 1]
          · linarith [hmoment_nonneg 0]
        rw [← hmoment] at hr_le
        exact hr_le.trans_lt hM
      have hγ_int (r : ZMod 2) : IsIntegral ℤ (γ r) :=
        Cassels.isIntegral_intermediateField_of_isIntegral_val F (γ r)
          (Cassels.residueBlock_isIntegral (K := K) 2 m f r)
      have hm_pow : m = 3 * 2 ^ (k + 1) := rfl
      have hbudget (r : ZMod 2) :
          TwoPower.HasRootListBudget (γ r) (momentF r) := by
        have h := ih' (K := F) (x := γ r) (hγ_int r) ιF
        simpa only [hm_pow, momentF] using h (hmomentF_lt r)
      obtain ⟨l0, hl0roots, hl0sum, hl0len⟩ := hbudget 0
      obtain ⟨l1, hl1roots, hl1sum, hl1len⟩ := hbudget 1
      let z : K := IsCyclotomicExtension.zeta (2 * m) ℚ K
      let weight : ZMod 2 → K := fun r => z ^ r.val
      let liftList (r : ZMod 2) (l : List F) : List K :=
        l.map fun u => weight r * algebraMap F K u
      have hweight (r : ZMod 2) : IsOfFinOrder (weight r) :=
        ((IsCyclotomicExtension.zeta_spec (2 * m) ℚ K).isOfFinOrder
          (NeZero.ne (2 * m))).pow
      have hlift_roots (r : ZMod 2) (l : List F)
          (hl : ∀ u ∈ l, IsOfFinOrder u) :
          ∀ u ∈ liftList r l, IsOfFinOrder u := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact (hweight r).mul (Cassels.isOfFinOrder_map_of_injective
          (algebraMap F K).toMonoidHom (hl v hv))
      have hlift_sum (r : ZMod 2) (l : List F) :
          (liftList r l).sum = weight r * algebraMap F K l.sum := by
        dsimp [liftList]
        rw [List.sum_map_mul_left]
        congr 1
        simp
      refine ⟨liftList 0 l0 ++ liftList 1 l1, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hlift_roots 0 l0 hl0roots u hu
        · exact hlift_roots 1 l1 hl1roots u hu
      · rw [List.sum_append, hlift_sum, hlift_sum, hl0sum, hl1sum]
        change weight 0 * block 0 + weight 1 * block 1 = x
        rw [← hx_decomp, Cassels.sum_range_eq_sum_zmod]
        change weight 0 * block 0 + weight 1 * block 1 =
          ∑ r : ZMod 2, weight r * block r
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
        simp
      · simp only [liftList, List.length_append, List.length_map, Nat.cast_add]
        rw [hmoment, hmoment_eq, hmoment_eq]
        linarith

end

end Submission.ThreeTwoPower
