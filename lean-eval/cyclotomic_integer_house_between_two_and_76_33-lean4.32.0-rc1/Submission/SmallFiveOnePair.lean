import Submission.SmallFiveFourier

namespace Submission.SmallFiveOnePair

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

private lemma zmod_five_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_three_ne_zero : (3 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_four_ne_zero : (4 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_eq_one_add_one :
    (2 : ZMod 5) = 1 + 1 := by decide

private lemma zmod_five_three_eq_two_add_one :
    (3 : ZMod 5) = 2 + 1 := by decide

private lemma zmod_five_four_eq_two_add_two :
    (4 : ZMod 5) = 2 + 2 := by decide

private lemma zmod_five_two_mul_one :
    (2 : ZMod 5) * 1 = 2 := by decide

private lemma zmod_five_two_mul_four :
    (2 : ZMod 5) * 4 = 3 := by decide

private lemma zmod_five_two_mul_two :
    (2 : ZMod 5) * 2 = 4 := by decide

private lemma zmod_five_two_mul_three :
    (2 : ZMod 5) * 3 = 1 := by decide

private lemma zmod_five_three_mul_one :
    (3 : ZMod 5) * 1 = 3 := by decide

private lemma zmod_five_three_mul_four :
    (3 : ZMod 5) * 4 = 2 := by decide

private lemma zmod_five_three_mul_two :
    (3 : ZMod 5) * 2 = 1 := by decide

private lemma zmod_five_three_mul_three :
    (3 : ZMod 5) * 3 = 4 := by decide

private lemma zmod_five_four_mul_one :
    (4 : ZMod 5) * 1 = 4 := by decide

private lemma zmod_five_four_mul_four :
    (4 : ZMod 5) * 4 = 1 := by decide

private lemma zmod_five_four_mul_two :
    (4 : ZMod 5) * 2 = 3 := by decide

private lemma zmod_five_four_mul_three :
    (4 : ZMod 5) * 3 = 2 := by decide

lemma one_stable_pair_integer_cases
    (a b t s : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hbudget : 2 * a + 2 * b + 4 * t + s ≤ 15) :
    (t = 1 ∧
        (a = 1 ∨ b = 1 ∨ s = 1 ∨
          (a = 2 ∧ b = 2 ∧ (s = 2 ∨ s = 3)))) ∨
      (t = 2 ∧
        ((a = 1 ∧ b = 1 ∧ (s = 1 ∨ s = 2 ∨ s = 3)) ∨
          (a = 1 ∧ b = 2 ∧ s = 1) ∨
          (a = 2 ∧ b = 1 ∧ s = 1))) := by
  omega

lemma pairwise_moment_sum_of_one_stable_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (ι : K →+* ℂ) (coeff : ZMod 5 → K)
    (h₁ : coeff 4 = coeff 1)
    (hbar₀ :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 3 - coeff 0))‖ ^ 2 =
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 2 - coeff 0))‖ ^ 2)
    (hbar₁ :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 3 - coeff 1))‖ ^ 2 =
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 2 - coeff 1))‖ ^ 2) :
    let G := K ≃ₐ[ℚ] K
    let moment : K → ℝ := fun x =>
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g x)‖ ^ 2
    ∑ r : ZMod 5, ∑ q : ZMod 5, moment (coeff r - coeff q) =
      4 * moment (coeff 1 - coeff 0) +
        4 * moment (coeff 2 - coeff 0) +
        8 * moment (coeff 2 - coeff 1) +
        2 * moment (coeff 2 - coeff 3) := by
  dsimp only
  let e : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have he (r : Fin 5) : e r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (e r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, ∑ q : ZMod 5,
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff r - coeff q))‖ ^ 2) =
        ∑ r : Fin 5, ∑ q : Fin 5,
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (coeff (r.val : ZMod 5) -
                coeff (q.val : ZMod 5)))‖ ^ 2 := by
    symm
    apply Fintype.sum_equiv e
    intro r
    apply Fintype.sum_equiv e
    intro q
    rw [he r, he q]
  rw [hconvert]
  norm_num [Fin.sum_univ_succ, h₁]
  have hsymm (x y : K) :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g x) - ι (g y)‖ ^ 2 =
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g y) - ι (g x)‖ ^ 2 := by
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [show ι (g x) - ι (g y) = -(ι (g y) - ι (g x)) by ring,
      norm_neg]
  have hbar₀' :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 3)) - ι (g (coeff 0))‖ ^ 2 =
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 2)) - ι (g (coeff 0))‖ ^ 2 := by
    simpa only [map_sub] using hbar₀
  have hbar₁' :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 3)) - ι (g (coeff 1))‖ ^ 2 =
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 2)) - ι (g (coeff 1))‖ ^ 2 := by
    simpa only [map_sub] using hbar₁
  rw [hsymm (coeff 0) (coeff 1), hsymm (coeff 0) (coeff 2),
    hsymm (coeff 0) (coeff 3), hsymm (coeff 1) (coeff 2),
    hsymm (coeff 1) (coeff 3), hsymm (coeff 3) (coeff 2),
    hbar₀', hbar₁']
  ring

lemma fifth_trace_fourth_moment_contradiction
    (A₁ A₂ A₃ A₄ T : ℝ)
    (hsq : A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 = T ^ 2 + 10)
    (hfour : A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
      -11 * T ^ 4 + 60 * T ^ 2 + 30)
    (hT_lower : (25 : ℝ) / 36 ≤ T ^ 2)
    (hT_upper : T ^ 2 ≤ 4)
    (hA₁ : |A₁| < (76 : ℝ) / 33)
    (hA₂ : |A₂| < (76 : ℝ) / 33)
    (hA₃ : |A₃| < (76 : ℝ) / 33)
    (hA₄ : |A₄| < (76 : ℝ) / 33) :
    False := by
  have hH : (0 : ℝ) < 76 / 33 := by norm_num
  have hA₁sq : A₁ ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    nlinarith [sq_abs A₁, abs_nonneg A₁]
  have hA₂sq : A₂ ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    nlinarith [sq_abs A₂, abs_nonneg A₂]
  have hA₃sq : A₃ ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    nlinarith [sq_abs A₃, abs_nonneg A₃]
  have hA₄sq : A₄ ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    nlinarith [sq_abs A₄, abs_nonneg A₄]
  have hA₁four :
      A₁ ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * A₁ ^ 2 := by
    nlinarith [sq_nonneg (A₁ ^ 2)]
  have hA₂four :
      A₂ ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * A₂ ^ 2 := by
    nlinarith [sq_nonneg (A₂ ^ 2)]
  have hA₃four :
      A₃ ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * A₃ ^ 2 := by
    nlinarith [sq_nonneg (A₃ ^ 2)]
  have hA₄four :
      A₄ ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * A₄ ^ 2 := by
    nlinarith [sq_nonneg (A₄ ^ 2)]
  have hmoment_upper :
      -11 * T ^ 4 + 60 * T ^ 2 + 30 ≤
        ((76 : ℝ) / 33) ^ 2 * (T ^ 2 + 10) := by
    rw [← hfour, ← hsq]
    nlinarith
  have hinter :
      0 ≤ (T ^ 2 - (25 : ℝ) / 36) * (4 - T ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hT_lower) (sub_nonneg.mpr hT_upper)
  norm_num at hmoment_upper hinter
  nlinarith

private lemma primitive_five_trace_phase_square_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1) :
    let T := z + star z
    let A₁ := -T - (y ^ 3 * z + y ^ 2 * star z)
    let A₂ := -T - (y * z + y ^ 4 * star z)
    let A₃ := -T - (y ^ 4 * z + y * star z)
    let A₄ := -T - (y ^ 2 * z + y ^ 3 * star z)
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 = T ^ 2 + 10 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hy6 : y ^ 6 = y := by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]
  have hy8 : y ^ 8 = y ^ 3 := by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]
  dsimp only
  ring_nf
  rw [hy5, hy6, hy8, hz_mul]
  ring_nf
  linear_combination
    (4 + 3 * z ^ 2 + 3 * (star z) ^ 2) * hysum

private lemma primitive_five_trace_phase_fourth_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1) :
    let T := z + star z
    let A₁ := -T - (y ^ 3 * z + y ^ 2 * star z)
    let A₂ := -T - (y * z + y ^ 4 * star z)
    let A₃ := -T - (y ^ 4 * z + y * star z)
    let A₄ := -T - (y ^ 2 * z + y ^ 3 * star z)
    A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
      -11 * T ^ 4 + 60 * T ^ 2 + 30 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hz_ne : z ≠ 0 := by
    intro hzero
    subst z
    norm_num at hz
  have hstar_z : star z = z⁻¹ := by
    apply mul_left_cancel₀ hz_ne
    rw [hz_mul, mul_inv_cancel₀ hz_ne]
  dsimp only
  rw [hstar_z]
  field_simp [hz_ne]
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
    pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
    pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
    pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 16 hy5]
  norm_num
  ring_nf
  linear_combination
    (15 + 48 * z ^ 2 + 60 * z ^ 4 + 48 * z ^ 6 + 15 * z ^ 8) * hysum

private lemma primitive_five_trace_abs_lt_five_sixths
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1)
    (h₁ :
      ‖-(z + star z) - (y ^ 3 * z + y ^ 2 * star z)‖ <
        (76 : ℝ) / 33)
    (h₂ :
      ‖-(z + star z) - (y * z + y ^ 4 * star z)‖ <
        (76 : ℝ) / 33)
    (h₃ :
      ‖-(z + star z) - (y ^ 4 * z + y * star z)‖ <
        (76 : ℝ) / 33)
    (h₄ :
      ‖-(z + star z) - (y ^ 2 * z + y ^ 3 * star z)‖ <
        (76 : ℝ) / 33) :
    |(z + star z).re| < (5 : ℝ) / 6 := by
  let T : ℂ := z + star z
  let A₁ : ℂ := -T - (y ^ 3 * z + y ^ 2 * star z)
  let A₂ : ℂ := -T - (y * z + y ^ 4 * star z)
  let A₃ : ℂ := -T - (y ^ 4 * z + y * star z)
  let A₄ : ℂ := -T - (y ^ 2 * z + y ^ 3 * star z)
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hstar_y : star y = y ^ 4 := by
    have hstar_inv :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply mul_right_cancel₀ hy_ne
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy5.symm
        _ = y ^ 4 * y := by ring
    simpa only [RingHom.id_apply, hy_inv] using hstar_inv
  have hstar_y2 : star (y ^ 2) = y ^ 3 := by
    rw [star_pow, hstar_y]
    calc
      (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]
  have hstar_y3 : star (y ^ 3) = y ^ 2 := by
    rw [star_pow, hstar_y]
    calc
      (y ^ 4) ^ 3 = (y ^ 5) ^ 2 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [hy5, one_pow, one_mul]
  have hstar_y4 : star (y ^ 4) = y := by
    rw [star_pow, hstar_y]
    calc
      (y ^ 4) ^ 4 = (y ^ 5) ^ 3 * y := by ring
      _ = y := by rw [hy5, one_pow, one_mul]
  have hTstar : star T = T := by
    dsimp only [T]
    rw [star_add, star_star]
    ring
  have hA₁star : star A₁ = A₁ := by
    dsimp only [A₁]
    rw [star_sub, star_neg, hTstar, star_add, star_mul, star_mul,
      hstar_y3, hstar_y2, star_star]
    ring
  have hA₂star : star A₂ = A₂ := by
    dsimp only [A₂]
    rw [star_sub, star_neg, hTstar, star_add, star_mul, star_mul,
      hstar_y, hstar_y4, star_star]
    ring
  have hA₃star : star A₃ = A₃ := by
    dsimp only [A₃]
    rw [star_sub, star_neg, hTstar, star_add, star_mul, star_mul,
      hstar_y4, hstar_y, star_star]
    ring
  have hA₄star : star A₄ = A₄ := by
    dsimp only [A₄]
    rw [star_sub, star_neg, hTstar, star_add, star_mul, star_mul,
      hstar_y2, hstar_y3, star_star]
    ring
  have hTeq : T = ((T.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hTstar).symm
  have hA₁eq : A₁ = ((A₁.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hA₁star).symm
  have hA₂eq : A₂ = ((A₂.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hA₂star).symm
  have hA₃eq : A₃ = ((A₃.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hA₃star).symm
  have hA₄eq : A₄ = ((A₄.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hA₄star).symm
  have hsqC :
      A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 = T ^ 2 + 10 := by
    simpa only [T, A₁, A₂, A₃, A₄] using
      primitive_five_trace_phase_square_identity hy hz
  have hfourC :
      A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
        -11 * T ^ 4 + 60 * T ^ 2 + 30 := by
    simpa only [T, A₁, A₂, A₃, A₄] using
      primitive_five_trace_phase_fourth_identity hy hz
  have hsq :
      A₁.re ^ 2 + A₂.re ^ 2 + A₃.re ^ 2 + A₄.re ^ 2 =
        T.re ^ 2 + 10 := by
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hTeq] at hsqC
    exact_mod_cast hsqC
  have hfour :
      A₁.re ^ 4 + A₂.re ^ 4 + A₃.re ^ 4 + A₄.re ^ 4 =
        -11 * T.re ^ 4 + 60 * T.re ^ 2 + 30 := by
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hTeq] at hfourC
    exact_mod_cast hfourC
  have hT_upper : T.re ^ 2 ≤ 4 := by
    rw [Complex.normSq_apply] at hz
    have hTre : T.re = 2 * z.re := by
      dsimp only [T]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [hTre]
    nlinarith [sq_nonneg z.im]
  have hA₁ : |A₁.re| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm A₁).trans_lt (by simpa only [A₁, T] using h₁)
  have hA₂ : |A₂.re| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm A₂).trans_lt (by simpa only [A₂, T] using h₂)
  have hA₃ : |A₃.re| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm A₃).trans_lt (by simpa only [A₃, T] using h₃)
  have hA₄ : |A₄.re| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm A₄).trans_lt (by simpa only [A₄, T] using h₄)
  by_contra hT
  push Not at hT
  have hT_lower : (25 : ℝ) / 36 ≤ T.re ^ 2 := by
    nlinarith [sq_abs T.re, abs_nonneg T.re]
  exact fifth_trace_fourth_moment_contradiction
    A₁.re A₂.re A₃.re A₄.re T.re hsq hfour
      hT_lower hT_upper hA₁ hA₂ hA₃ hA₄

private lemma primitive_five_skew_phase_center_abs_lt_five_sixths
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1)
    (hskew : Complex.normSq (z - star z) = 1)
    (D : ℝ)
    (h₁ :
      ‖-(D : ℂ) + y ^ 2 * z + y ^ 3 * star z‖ <
        (76 : ℝ) / 33)
    (h₂ :
      ‖-(D : ℂ) + y ^ 4 * z + y * star z‖ <
        (76 : ℝ) / 33)
    (h₃ :
      ‖-(D : ℂ) + y * z + y ^ 4 * star z‖ <
        (76 : ℝ) / 33)
    (h₄ :
      ‖-(D : ℂ) + y ^ 3 * z + y ^ 2 * star z‖ <
        (76 : ℝ) / 33) :
    |D| < (5 : ℝ) / 6 := by
  let T : ℂ := z + star z
  let P₁ : ℂ := y ^ 2 * z + y ^ 3 * star z
  let P₂ : ℂ := y ^ 4 * z + y * star z
  let P₃ : ℂ := y * z + y ^ 4 * star z
  let P₄ : ℂ := y ^ 3 * z + y ^ 2 * star z
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hy4 : y ^ 4 = -1 - y - y ^ 2 - y ^ 3 := by
    linear_combination hysum
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hz_ne : z ≠ 0 := by
    intro hzero
    subst z
    norm_num at hz
  have hstar_z : star z = z⁻¹ := by
    apply mul_left_cancel₀ hz_ne
    rw [hz_mul, mul_inv_cancel₀ hz_ne]
  have hskew_sq : (z - star z) ^ 2 = -1 := by
    have hstar_skew : star (z - star z) = -(z - star z) := by
      rw [star_sub, star_star]
      ring
    have hmul : star (z - star z) * (z - star z) = 1 := by
      change (starRingEnd ℂ) (z - star z) * (z - star z) = 1
      rw [← Complex.normSq_eq_conj_mul_self]
      rw [hskew]
      norm_num
    rw [hstar_skew] at hmul
    linear_combination -hmul
  have hT_sq : T ^ 2 = 3 := by
    dsimp only [T]
    calc
      (z + star z) ^ 2 =
          (z - star z) ^ 2 + 4 * (z * star z) := by ring
      _ = 3 := by rw [hskew_sq, hz_mul]; norm_num
  have hstar_y : star y = y ^ 4 := by
    have hstar_inv :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply mul_right_cancel₀ hy_ne
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy5.symm
        _ = y ^ 4 * y := by ring
    simpa only [RingHom.id_apply, hy_inv] using hstar_inv
  have hstar_y2 : star (y ^ 2) = y ^ 3 := by
    rw [star_pow, hstar_y]
    calc
      (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]
  have hstar_y3 : star (y ^ 3) = y ^ 2 := by
    rw [star_pow, hstar_y]
    calc
      (y ^ 4) ^ 3 = (y ^ 5) ^ 2 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [hy5, one_pow, one_mul]
  have hstar_y4 : star (y ^ 4) = y := by
    rw [star_pow, hstar_y]
    calc
      (y ^ 4) ^ 4 = (y ^ 5) ^ 3 * y := by ring
      _ = y := by rw [hy5, one_pow, one_mul]
  have hTstar : star T = T := by
    dsimp only [T]
    rw [star_add, star_star]
    ring
  have hP₁star : star P₁ = P₁ := by
    dsimp only [P₁]
    rw [star_add, star_mul, star_mul, hstar_y2, hstar_y3, star_star]
    ring
  have hP₂star : star P₂ = P₂ := by
    dsimp only [P₂]
    rw [star_add, star_mul, star_mul, hstar_y4, hstar_y, star_star]
    ring
  have hP₃star : star P₃ = P₃ := by
    dsimp only [P₃]
    rw [star_add, star_mul, star_mul, hstar_y, hstar_y4, star_star]
    ring
  have hP₄star : star P₄ = P₄ := by
    dsimp only [P₄]
    rw [star_add, star_mul, star_mul, hstar_y3, hstar_y2, star_star]
    ring
  have hTeq : T = ((T.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hTstar).symm
  have hP₁eq : P₁ = ((P₁.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hP₁star).symm
  have hP₂eq : P₂ = ((P₂.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hP₂star).symm
  have hP₃eq : P₃ = ((P₃.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hP₃star).symm
  have hP₄eq : P₄ = ((P₄.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hP₄star).symm
  have hT_sq_real : T.re ^ 2 = 3 := by
    rw [hTeq] at hT_sq
    exact_mod_cast hT_sq
  have hzpoly : z ^ 4 - z ^ 2 + 1 = 0 := by
    dsimp only [T] at hT_sq
    rw [hstar_z] at hT_sq
    field_simp [hz_ne] at hT_sq
    ring_nf at hT_sq ⊢
    linear_combination hT_sq
  have hproduct (X : ℂ) :
      (X - P₁) * (X - P₂) * (X - P₃) * (X - P₄) =
        X ^ 4 + T * X ^ 3 - 2 * X ^ 2 - 2 * T * X - 1 := by
    dsimp only [P₁, P₂, P₃, P₄, T]
    rw [hstar_z]
    field_simp [hz_ne]
    ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
      pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
      pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
      pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 14 hy5]
    rw [hy4]
    ring_nf
    linear_combination
      (z ^ 4 + 1 + X * z * (z ^ 2 + 1) + X ^ 2 * z ^ 2) * hzpoly
  have hproduct_real (X : ℝ) :
      (X - P₁.re) * (X - P₂.re) * (X - P₃.re) * (X - P₄.re) =
        X ^ 4 + T.re * X ^ 3 - 2 * X ^ 2 - 2 * T.re * X - 1 := by
    have h := hproduct (X : ℂ)
    rw [hP₁eq, hP₂eq, hP₃eq, hP₄eq, hTeq] at h
    exact_mod_cast h
  let C : ℝ := (97 : ℝ) / 66
  have hpoly_pos :
      C ^ 4 + T.re * C ^ 3 - 2 * C ^ 2 - 2 * T.re * C - 1 < 0 := by
    dsimp only [C]
    norm_num at hT_sq_real ⊢
    nlinarith
  have hpoly_neg :
      (-C) ^ 4 + T.re * (-C) ^ 3 - 2 * (-C) ^ 2 -
          2 * T.re * (-C) - 1 < 0 := by
    dsimp only [C]
    norm_num at hT_sq_real ⊢
    nlinarith
  have hexists_upper :
      C < P₁.re ∨ C < P₂.re ∨ C < P₃.re ∨ C < P₄.re := by
    by_contra h
    push Not at h
    obtain ⟨hP₁, hP₂, hP₃, hP₄⟩ := h
    have hnonneg :
        0 ≤ (C - P₁.re) * (C - P₂.re) *
          (C - P₃.re) * (C - P₄.re) := by positivity
    rw [hproduct_real C] at hnonneg
    linarith
  have hexists_lower :
      P₁.re < -C ∨ P₂.re < -C ∨ P₃.re < -C ∨ P₄.re < -C := by
    by_contra h
    push Not at h
    obtain ⟨hP₁, hP₂, hP₃, hP₄⟩ := h
    have hnonneg :
        0 ≤ ((-C) - P₁.re) * ((-C) - P₂.re) *
          ((-C) - P₃.re) * ((-C) - P₄.re) := by
      have h₁nonpos : (-C) - P₁.re ≤ 0 := by linarith
      have h₂nonpos : (-C) - P₂.re ≤ 0 := by linarith
      have h₃nonpos : (-C) - P₃.re ≤ 0 := by linarith
      have h₄nonpos : (-C) - P₄.re ≤ 0 := by linarith
      have h₁₂nonneg :
          0 ≤ ((-C) - P₁.re) * ((-C) - P₂.re) :=
        mul_nonneg_of_nonpos_of_nonpos h₁nonpos h₂nonpos
      have h₁₂₃nonpos :
          ((-C) - P₁.re) * ((-C) - P₂.re) *
              ((-C) - P₃.re) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h₁₂nonneg h₃nonpos
      exact mul_nonneg_of_nonpos_of_nonpos h₁₂₃nonpos h₄nonpos
    rw [hproduct_real (-C)] at hnonneg
    linarith
  have hbound (P : ℂ) (hP : ‖-(D : ℂ) + P‖ < (76 : ℝ) / 33) :
      |(-D + P.re : ℝ)| < (76 : ℝ) / 33 := by
    have hre :
        |(-(D : ℂ) + P).re| < (76 : ℝ) / 33 :=
      (Complex.abs_re_le_norm (-(D : ℂ) + P)).trans_lt hP
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] using hre
  have hP₁bound : |(-D + P₁.re : ℝ)| < (76 : ℝ) / 33 := by
    apply hbound P₁
    simpa only [P₁, add_assoc] using h₁
  have hP₂bound : |(-D + P₂.re : ℝ)| < (76 : ℝ) / 33 := by
    apply hbound P₂
    simpa only [P₂, add_assoc] using h₂
  have hP₃bound : |(-D + P₃.re : ℝ)| < (76 : ℝ) / 33 := by
    apply hbound P₃
    simpa only [P₃, add_assoc] using h₃
  have hP₄bound : |(-D + P₄.re : ℝ)| < (76 : ℝ) / 33 := by
    apply hbound P₄
    simpa only [P₄, add_assoc] using h₄
  rw [abs_lt]
  constructor
  · by_contra hD
    push Not at hD
    rcases hexists_upper with hP | hP | hP | hP
    · have := (abs_lt.mp hP₁bound).2
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
    · have := (abs_lt.mp hP₂bound).2
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
    · have := (abs_lt.mp hP₃bound).2
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
    · have := (abs_lt.mp hP₄bound).2
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
  · by_contra hD
    push Not at hD
    rcases hexists_lower with hP | hP | hP | hP
    · have := (abs_lt.mp hP₁bound).1
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
    · have := (abs_lt.mp hP₂bound).1
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
    · have := (abs_lt.mp hP₃bound).1
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith
    · have := (abs_lt.mp hP₄bound).1
      dsimp only [C] at hP
      norm_num at hP ⊢
      linarith

lemma no_one_stable_five_delta_skew_root_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {β d δ δbar η : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hd_int : IsIntegral ℤ d) (hd_ne : d ≠ 0)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hδ_lower : δ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hδbar_lower : δbar ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd_real : d ∈ NumberField.maximalRealSubfield K)
    (hδ_root : IsOfFinOrder δ) (hη_root : IsOfFinOrder η)
    (hη : η = δ - δbar)
    (hδbar_star : ∀ φ : K →+* ℂ, φ δbar = star (φ δ))
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = -d + weight 2 * δ + weight 3 * δbar) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = -d + weight 2 * δ + weight 3 * δbar at hformula
  have hweight_add (r s : ZMod 5) :
      weight (r + s) = weight r * weight s := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (r + s) * Cassels.excludedPhase 5 m =
      r * Cassels.excludedPhase 5 m +
        s * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hweight_two : weight 2 = weight 1 ^ 2 := by
    rw [zmod_five_two_eq_one_add_one, hweight_add]
    ring
  have hweight_three : weight 3 = weight 1 ^ 3 := by
    rw [zmod_five_three_eq_two_add_one, hweight_add, hweight_two]
    ring
  have hweight_four : weight 4 = weight 1 ^ 4 := by
    rw [zmod_five_four_eq_two_add_two, hweight_add, hweight_two]
    ring
  have hphase (φ : K →+* ℂ) (q : ZMod 5) (hq : q ≠ 0) :
      ‖-φ d + φ (weight (q * 2)) * φ δ +
          φ (weight (q * 3)) * φ δbar‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          -φ d + φ (weight (q * 2)) * φ δ +
            φ (weight (q * 3)) * φ δbar := by
      calc
        φ (g β) =
            φ (g (-d + weight 2 * δ + weight 3 * δbar)) := by
              rw [hformula]
        _ = _ := by
          simp only [map_add, map_neg, map_mul]
          rw [hfix d hd_lower, hfix δ hδ_lower,
            hfix δbar hδbar_lower, hweight 2, hweight 3]
    have hnorm :=
      Helpers.embedding_norm_lt_of_house_lt hβ_upper
        (φ.comp g.toRingHom)
    change ‖φ (g β)‖ < (76 : ℝ) / 33 at hnorm
    rwa [hmap] at hnorm
  have hd_embedding_bound (φ : K →+* ℂ) :
      |(φ d).re| < (5 : ℝ) / 6 := by
    let y : ℂ := φ (weight 1)
    let z : ℂ := φ δ
    have hse :
        (1 : ZMod 5) * Cassels.excludedPhase 5 m ≠ 0 :=
      mul_ne_zero zmod_five_one_ne_zero
        (Cassels.excludedPhase_ne_zero 5 m hpm)
    have hcop :
        ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val.Coprime 5 := by
      apply Nat.Coprime.symm
      apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
      intro hdiv
      have hval :
          ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
      exact hse ((ZMod.val_eq_zero _).mp hval)
    have hweight_primitive : IsPrimitiveRoot (weight 1) 5 := by
      dsimp only [weight, Cassels.squarefreeWeight,
        Cassels.algebraicPhaseChar]
      rw [AddChar.zmodChar_apply]
      exact
        (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
          _ hcop
    have hy : IsPrimitiveRoot y 5 :=
      hweight_primitive.map_of_injective φ.injective
    have hz_norm : ‖z‖ = 1 := by
      simpa only [z] using
        RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hδ_root
    have hz_normSq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz_norm]
      norm_num
    have hη_norm : ‖φ η‖ = 1 :=
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hη_root
    have hskew_map : φ η = z - star z := by
      dsimp only [z]
      rw [hη, map_sub, hδbar_star φ]
    have hskew_normSq : Complex.normSq (z - star z) = 1 := by
      rw [← hskew_map, Complex.normSq_eq_norm_sq, hη_norm]
      norm_num
    have hdstar : star (φ d) = φ d :=
      Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield hd_real φ
    have hdmap : φ d = (((φ d).re : ℝ) : ℂ) :=
      (Complex.conj_eq_iff_re.mp hdstar).symm
    have hδbarmap : φ δbar = star z := by
      simpa only [z] using hδbar_star φ
    have hq₁ := hphase φ 1 zmod_five_one_ne_zero
    have hq₂ := hphase φ 2 zmod_five_two_ne_zero
    have hq₃ := hphase φ 3 zmod_five_three_ne_zero
    have hq₄ := hphase φ 4 zmod_five_four_ne_zero
    have hq₁' :
        ‖-((φ d).re : ℂ) + y ^ 2 * z + y ^ 3 * star z‖ <
          (76 : ℝ) / 33 := by
      simp only [one_mul] at hq₁
      rw [hdmap, hδbarmap, hweight_two, hweight_three] at hq₁
      simpa only [y, z, map_pow] using hq₁
    have hq₂' :
        ‖-((φ d).re : ℂ) + y ^ 4 * z + y * star z‖ <
          (76 : ℝ) / 33 := by
      rw [zmod_five_two_mul_two, zmod_five_two_mul_three] at hq₂
      rw [hdmap, hδbarmap, hweight_four] at hq₂
      simpa only [y, z, map_pow] using hq₂
    have hq₃' :
        ‖-((φ d).re : ℂ) + y * z + y ^ 4 * star z‖ <
          (76 : ℝ) / 33 := by
      rw [zmod_five_three_mul_two, zmod_five_three_mul_three] at hq₃
      rw [hdmap, hδbarmap, hweight_four] at hq₃
      simpa only [y, z, map_pow] using hq₃
    have hq₄' :
        ‖-((φ d).re : ℂ) + y ^ 3 * z + y ^ 2 * star z‖ <
          (76 : ℝ) / 33 := by
      rw [zmod_five_four_mul_two, zmod_five_four_mul_three] at hq₄
      rw [hdmap, hδbarmap, hweight_two, hweight_three] at hq₄
      simpa only [y, z, map_pow] using hq₄
    exact primitive_five_skew_phase_center_abs_lt_five_sixths
      hy hz_normSq hskew_normSq (φ d).re hq₁' hq₂' hq₃' hq₄'
  have hd_house_lt : house d < (5 : ℝ) / 6 := by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ d‖₊)
    have hhouse : house d = ‖φ d‖ := by
      rw [NumberField.house_eq_sup', hφ]
      rfl
    have him : (φ d).im = 0 :=
      Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hd_real φ
    have hnorm : ‖φ d‖ = |(φ d).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him]
      norm_num
      simpa only [pow_two] using
        (Real.sqrt_sq_eq_abs (φ d).re)
    rw [hhouse, hnorm]
    exact hd_embedding_bound φ
  have hd_house_one : 1 ≤ house d :=
    NumberField.one_le_house_of_isIntegral hd_int hd_ne
  linarith

lemma no_one_stable_five_root_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {β d e ebar δ : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hd_int : IsIntegral ℤ d) (hd_ne : d ≠ 0)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (he_lower : e ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hebar_lower : ebar ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd_real : d ∈ NumberField.maximalRealSubfield K)
    (he_root : IsOfFinOrder e) (hδ_root : IsOfFinOrder δ)
    (hδ : δ = e - d)
    (hebar_star : ∀ φ : K →+* ℂ, φ ebar = star (φ e))
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = (weight 1 + weight 4) * d + weight 2 * e + weight 3 * ebar) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = (weight 1 + weight 4) * d +
    weight 2 * e + weight 3 * ebar at hformula
  have hweight_add (r s : ZMod 5) :
      weight (r + s) = weight r * weight s := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (r + s) * Cassels.excludedPhase 5 m =
      r * Cassels.excludedPhase 5 m +
        s * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hweight_two : weight 2 = weight 1 ^ 2 := by
    rw [zmod_five_two_eq_one_add_one, hweight_add]
    ring
  have hweight_three : weight 3 = weight 1 ^ 3 := by
    rw [zmod_five_three_eq_two_add_one, hweight_add, hweight_two]
    ring
  have hweight_four : weight 4 = weight 1 ^ 4 := by
    rw [zmod_five_four_eq_two_add_two, hweight_add, hweight_two]
    ring
  have hphase (φ : K →+* ℂ) (q : ZMod 5) (hq : q ≠ 0) :
      ‖(φ (weight (q * 1)) + φ (weight (q * 4))) * φ d +
          φ (weight (q * 2)) * φ e +
          φ (weight (q * 3)) * φ ebar‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          (φ (weight (q * 1)) + φ (weight (q * 4))) * φ d +
            φ (weight (q * 2)) * φ e +
            φ (weight (q * 3)) * φ ebar := by
      calc
        φ (g β) =
            φ (g ((weight 1 + weight 4) * d +
              weight 2 * e + weight 3 * ebar)) := by rw [hformula]
        _ = _ := by
          simp only [map_add, map_mul]
          rw [hfix d hd_lower, hfix e he_lower, hfix ebar hebar_lower,
            hweight 1, hweight 4, hweight 2, hweight 3]
    have hnorm :=
      Helpers.embedding_norm_lt_of_house_lt hβ_upper
        (φ.comp g.toRingHom)
    change ‖φ (g β)‖ < (76 : ℝ) / 33 at hnorm
    rwa [hmap] at hnorm
  have hd_embedding_bound (φ : K →+* ℂ) :
      |(φ d).re| < (5 : ℝ) / 6 := by
    let y : ℂ := φ (weight 1)
    let z : ℂ := φ e
    let w : ℂ := φ δ
    have hse :
        (1 : ZMod 5) * Cassels.excludedPhase 5 m ≠ 0 :=
      mul_ne_zero zmod_five_one_ne_zero
        (Cassels.excludedPhase_ne_zero 5 m hpm)
    have hcop :
        ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val.Coprime 5 := by
      apply Nat.Coprime.symm
      apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
      intro hdiv
      have hval :
          ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
      exact hse ((ZMod.val_eq_zero _).mp hval)
    have hweight_primitive : IsPrimitiveRoot (weight 1) 5 := by
      dsimp only [weight, Cassels.squarefreeWeight,
        Cassels.algebraicPhaseChar]
      rw [AddChar.zmodChar_apply]
      exact
        (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
          _ hcop
    have hy : IsPrimitiveRoot y 5 :=
      hweight_primitive.map_of_injective φ.injective
    have hy5 : y ^ 5 = 1 := hy.pow_eq_one
    have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
      simpa [Finset.sum_range_succ] using
        hy.geom_sum_eq_zero (by norm_num : 1 < 5)
    have hz_norm : ‖z‖ = 1 := by
      simpa only [z] using
        RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ he_root
    have hw_norm : ‖w‖ = 1 := by
      simpa only [w] using
        RootGeometry.embedding_norm_eq_one_of_isOfFinOrder φ hδ_root
    have hz_normSq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz_norm]
      norm_num
    have hw_normSq : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, hw_norm]
      norm_num
    have hz_mul : z * star z = 1 :=
      PhaseFour.mul_star_eq_one_of_normSq_eq_one hz_normSq
    have hw_mul : w * star w = 1 :=
      PhaseFour.mul_star_eq_one_of_normSq_eq_one hw_normSq
    have hdmap : φ d = z - w := by
      dsimp only [z, w]
      rw [hδ, map_sub]
      ring
    have hdstar : star (φ d) = φ d :=
      Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield hd_real φ
    have hstar_diff : star z - star w = z - w := by
      rw [← star_sub, ← hdmap, hdstar, hdmap]
    have hzw_ne : z ≠ w := by
      intro heq
      apply hd_ne
      apply φ.injective
      rw [map_zero, hdmap, heq, sub_self]
    have hfactor : (z - w) * (z * w + 1) = 0 := by
      linear_combination
        (-z * w) * hstar_diff + w * hz_mul - z * hw_mul
    have hzw : z * w = -1 := by
      exact sub_eq_zero.mp
        (show z * w - -1 = 0 by
          simpa only [sub_neg_eq_add] using
            (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hzw_ne))
    have hz_ne : z ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hz_mul
      exact zero_ne_one hz_mul
    have hw_star : w = -star z := by
      apply mul_left_cancel₀ hz_ne
      rw [hzw, mul_neg, hz_mul]
    have hdmap_trace : φ d = z + star z := by
      rw [hdmap, hw_star]
      ring
    have hebarmap : φ ebar = star z := by
      simpa only [z] using hebar_star φ
    have hq₁ := hphase φ 1 zmod_five_one_ne_zero
    have hq₂ := hphase φ 2 zmod_five_two_ne_zero
    have hq₃ := hphase φ 3 zmod_five_three_ne_zero
    have hq₄ := hphase φ 4 zmod_five_four_ne_zero
    have hq₁' :
        ‖(y + y ^ 4) * (z + star z) +
            y ^ 2 * z + y ^ 3 * star z‖ <
          (76 : ℝ) / 33 := by
      simpa only [one_mul, hdmap_trace, hebarmap, y, z,
        hweight_two, hweight_three, hweight_four, map_pow] using hq₁
    have hq₂' :
        ‖(y ^ 2 + y ^ 3) * (z + star z) +
            y ^ 4 * z + y * star z‖ <
          (76 : ℝ) / 33 := by
      rw [zmod_five_two_mul_one, zmod_five_two_mul_four,
        zmod_five_two_mul_two, zmod_five_two_mul_three] at hq₂
      simpa only [hdmap_trace, hebarmap, y, z,
        hweight_two, hweight_three, hweight_four, map_pow] using hq₂
    have hq₃' :
        ‖(y ^ 3 + y ^ 2) * (z + star z) +
            y * z + y ^ 4 * star z‖ <
          (76 : ℝ) / 33 := by
      rw [zmod_five_three_mul_one, zmod_five_three_mul_four,
        zmod_five_three_mul_two, zmod_five_three_mul_three] at hq₃
      simpa only [hdmap_trace, hebarmap, y, z,
        hweight_two, hweight_three, hweight_four, map_pow] using hq₃
    have hq₄' :
        ‖(y ^ 4 + y) * (z + star z) +
            y ^ 3 * z + y ^ 2 * star z‖ <
          (76 : ℝ) / 33 := by
      rw [zmod_five_four_mul_one, zmod_five_four_mul_four,
        zmod_five_four_mul_two, zmod_five_four_mul_three] at hq₄
      simpa only [hdmap_trace, hebarmap, y, z,
        hweight_two, hweight_three, hweight_four, map_pow] using hq₄
    have hA₁ :
        (y + y ^ 4) * (z + star z) +
            y ^ 2 * z + y ^ 3 * star z =
          -(z + star z) - (y ^ 3 * z + y ^ 2 * star z) := by
      linear_combination (z + star z) * hysum
    have hA₂ :
        (y ^ 2 + y ^ 3) * (z + star z) +
            y ^ 4 * z + y * star z =
          -(z + star z) - (y * z + y ^ 4 * star z) := by
      linear_combination (z + star z) * hysum
    have hA₃ :
        (y ^ 3 + y ^ 2) * (z + star z) +
            y * z + y ^ 4 * star z =
          -(z + star z) - (y ^ 4 * z + y * star z) := by
      linear_combination (z + star z) * hysum
    have hA₄ :
        (y ^ 4 + y) * (z + star z) +
            y ^ 3 * z + y ^ 2 * star z =
          -(z + star z) - (y ^ 2 * z + y ^ 3 * star z) := by
      linear_combination (z + star z) * hysum
    have htrace :=
      primitive_five_trace_abs_lt_five_sixths hy hz_normSq
        (by rwa [← hA₁]) (by rwa [← hA₂])
        (by rwa [← hA₃]) (by rwa [← hA₄])
    rwa [← hdmap_trace] at htrace
  have hd_house_lt : house d < (5 : ℝ) / 6 := by
    obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ d‖₊)
    have hhouse : house d = ‖φ d‖ := by
      rw [NumberField.house_eq_sup', hφ]
      rfl
    have him : (φ d).im = 0 :=
      Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hd_real φ
    have hnorm : ‖φ d‖ = |(φ d).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him]
      norm_num
      simpa only [pow_two] using
        (Real.sqrt_sq_eq_abs (φ d).re)
    rw [hhouse, hnorm]
    exact hd_embedding_bound φ
  have hd_house_one : 1 ≤ house d :=
    NumberField.one_le_house_of_isIntegral hd_int hd_ne
  linarith

lemma no_one_stable_five_two_unit_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {β d e ebar δ η : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (he_lower : e ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hebar_lower : ebar ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd_real : d ∈ NumberField.maximalRealSubfield K)
    (hd_root : IsOfFinOrder d) (he_root : IsOfFinOrder e)
    (hδ : δ = e - d) (hη : η = e - ebar)
    (ι : K →+* ℂ) (s : ℝ)
    (hs : s = 1 ∨ s = 2 ∨ s = 3)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g δ)‖ ^ 2 = 2)
    (hη_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g η)‖ ^ 2 = s)
    (hη_root : s = 1 → IsOfFinOrder η)
    (hebar_star : ∀ φ : K →+* ℂ, φ ebar = star (φ e))
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = (weight 1 + weight 4) * d +
        weight 2 * e + weight 3 * ebar) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = (weight 1 + weight 4) * d +
    weight 2 * e + weight 3 * ebar at hformula
  have hweight_add (r q : ZMod 5) :
      weight (r + q) = weight r * weight q := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (r + q) * Cassels.excludedPhase 5 m =
      r * Cassels.excludedPhase 5 m +
        q * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hweight_two : weight 2 = weight 1 ^ 2 := by
    rw [zmod_five_two_eq_one_add_one, hweight_add]
    ring
  have hweight_three : weight 3 = weight 1 ^ 3 := by
    rw [zmod_five_three_eq_two_add_one, hweight_add, hweight_two]
    ring
  have hweight_four : weight 4 = weight 1 ^ 4 := by
    rw [zmod_five_four_eq_two_add_two, hweight_add, hweight_two]
    ring
  have hweight_primitive : IsPrimitiveRoot (weight 1) 5 := by
    have hse :
        (1 : ZMod 5) * Cassels.excludedPhase 5 m ≠ 0 :=
      mul_ne_zero zmod_five_one_ne_zero
        (Cassels.excludedPhase_ne_zero 5 m hpm)
    have hcop :
        ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val.Coprime 5 := by
      apply Nat.Coprime.symm
      apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
      intro hdiv
      have hval :
          ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
      exact hse ((ZMod.val_eq_zero _).mp hval)
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact
      (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
        _ hcop
  have hphase (φ : K →+* ℂ) (q : ZMod 5) (hq : q ≠ 0) :
      ‖(φ (weight (q * 1)) + φ (weight (q * 4))) * φ d +
          φ (weight (q * 2)) * φ e +
          φ (weight (q * 3)) * φ ebar‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          (φ (weight (q * 1)) + φ (weight (q * 4))) * φ d +
            φ (weight (q * 2)) * φ e +
            φ (weight (q * 3)) * φ ebar := by
      calc
        φ (g β) =
            φ (g ((weight 1 + weight 4) * d +
              weight 2 * e + weight 3 * ebar)) := by rw [hformula]
        _ = _ := by
          simp only [map_add, map_mul]
          rw [hfix d hd_lower, hfix e he_lower, hfix ebar hebar_lower,
            hweight 1, hweight 4, hweight 2, hweight 3]
    have hnorm :=
      Helpers.embedding_norm_lt_of_house_lt hβ_upper
        (φ.comp g.toRingHom)
    change ‖φ (g β)‖ < (76 : ℝ) / 33 at hnorm
    rwa [hmap] at hnorm
  rcases Cassels.eq_one_or_neg_one_of_isOfFinOrder_of_real
      hd_real hd_root ι with hd | hd
  · let G := K ≃ₐ[ℚ] K
    let φ : G → K →+* ℂ := fun g => ι.comp g.toRingHom
    let y : G → ℂ := fun g => φ g (weight 1)
    let z : G → ℂ := fun g => φ g e
    let T : G → ℝ := fun g => (z g + star (z g)).re
    have hy (g : G) : IsPrimitiveRoot (y g) 5 :=
      hweight_primitive.map_of_injective (φ g).injective
    have hz (g : G) : Complex.normSq (z g) = 1 := by
      rw [Complex.normSq_eq_norm_sq,
        RootGeometry.embedding_norm_eq_one_of_isOfFinOrder (φ g) he_root]
      norm_num
    have hδmap (g : G) : ι (g δ) = z g - 1 := by
      dsimp only [z, φ]
      rw [hδ, map_sub, hd]
      simp
    have hδpoint (g : G) : ‖ι (g δ)‖ ^ 2 = 2 - T g := by
      rw [hδmap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hzg := hz g
      rw [Complex.normSq_apply] at hzg
      dsimp only [T, z, φ]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero, Complex.add_re, Complex.star_def,
        Complex.conj_re]
      nlinarith
    have hTmean : ∑ g : G, T g = 0 := by
      simp_rw [hδpoint] at hδ_moment
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hδ_moment
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      change (Fintype.card G : ℝ)⁻¹ *
        ((Fintype.card G : ℝ) * 2 - ∑ g : G, T g) = 2 at hδ_moment
      field_simp [hcard] at hδ_moment
      nlinarith
    have hηmap (g : G) : ι (g η) = z g - star (z g) := by
      change (φ g) η = (φ g) e - star ((φ g) e)
      rw [hη, map_sub, hebar_star (φ g)]
    have hskew :
        ∑ g : G, Complex.normSq (z g - star (z g)) =
          s * Fintype.card G := by
      have hm := hη_moment
      simp_rw [hηmap, ← Complex.normSq_eq_norm_sq] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      nlinarith
    have hskew_one (hs1 : s = 1) (g : G) :
        Complex.normSq (z g - star (z g)) = 1 := by
      rw [← hηmap, Complex.normSq_eq_norm_sq]
      change ‖(φ g) η‖ ^ 2 = 1
      rw [RootGeometry.embedding_norm_eq_one_of_isOfFinOrder
          (φ g) (hη_root hs1)]
      norm_num
    apply SmallFiveFourier.primitive_five_two_pair_family_contradiction
      1 s y z (by norm_num) hs hy hz hTmean hskew hskew_one
    · intro g
      have hq := hphase (φ g) 1 zmod_five_one_ne_zero
      simp only [one_mul, hd, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      exact hq
    · intro g
      have hq := hphase (φ g) 2 zmod_five_two_ne_zero
      rw [zmod_five_two_mul_one, zmod_five_two_mul_four,
        zmod_five_two_mul_two, zmod_five_two_mul_three] at hq
      simp only [hd, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      exact hq
    · intro g
      have hq := hphase (φ g) 3 zmod_five_three_ne_zero
      rw [zmod_five_three_mul_one, zmod_five_three_mul_four,
        zmod_five_three_mul_two, zmod_five_three_mul_three] at hq
      simp only [hd, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      exact hq
    · intro g
      have hq := hphase (φ g) 4 zmod_five_four_ne_zero
      rw [zmod_five_four_mul_one, zmod_five_four_mul_four,
        zmod_five_four_mul_two, zmod_five_four_mul_three] at hq
      simp only [hd, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      exact hq
  · let G := K ≃ₐ[ℚ] K
    let φ : G → K →+* ℂ := fun g => ι.comp g.toRingHom
    let y : G → ℂ := fun g => φ g (weight 1)
    let z : G → ℂ := fun g => φ g e
    let T : G → ℝ := fun g => (z g + star (z g)).re
    have hy (g : G) : IsPrimitiveRoot (y g) 5 :=
      hweight_primitive.map_of_injective (φ g).injective
    have hz (g : G) : Complex.normSq (z g) = 1 := by
      rw [Complex.normSq_eq_norm_sq,
        RootGeometry.embedding_norm_eq_one_of_isOfFinOrder (φ g) he_root]
      norm_num
    have hδmap (g : G) : ι (g δ) = z g + 1 := by
      dsimp only [z, φ]
      rw [hδ, map_sub, hd]
      simp
    have hδpoint (g : G) : ‖ι (g δ)‖ ^ 2 = 2 + T g := by
      rw [hδmap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hzg := hz g
      rw [Complex.normSq_apply] at hzg
      dsimp only [T, z, φ]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero, Complex.star_def, Complex.conj_re]
      nlinarith
    have hTmean : ∑ g : G, T g = 0 := by
      simp_rw [hδpoint] at hδ_moment
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hδ_moment
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      change (Fintype.card G : ℝ)⁻¹ *
        ((Fintype.card G : ℝ) * 2 + ∑ g : G, T g) = 2 at hδ_moment
      field_simp [hcard] at hδ_moment
      nlinarith
    have hηmap (g : G) : ι (g η) = z g - star (z g) := by
      change (φ g) η = (φ g) e - star ((φ g) e)
      rw [hη, map_sub, hebar_star (φ g)]
    have hskew :
        ∑ g : G, Complex.normSq (z g - star (z g)) =
          s * Fintype.card G := by
      have hm := hη_moment
      simp_rw [hηmap, ← Complex.normSq_eq_norm_sq] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      nlinarith
    have hskew_one (hs1 : s = 1) (g : G) :
        Complex.normSq (z g - star (z g)) = 1 := by
      rw [← hηmap, Complex.normSq_eq_norm_sq]
      change ‖(φ g) η‖ ^ 2 = 1
      rw [RootGeometry.embedding_norm_eq_one_of_isOfFinOrder
          (φ g) (hη_root hs1)]
      norm_num
    apply SmallFiveFourier.primitive_five_two_pair_family_contradiction
      (-1) s y z (by norm_num) hs hy hz hTmean hskew hskew_one
    · intro g
      have hq := hphase (φ g) 1 zmod_five_one_ne_zero
      simp only [one_mul, hd, map_neg, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      norm_num at hq ⊢
      exact hq
    · intro g
      have hq := hphase (φ g) 2 zmod_five_two_ne_zero
      rw [zmod_five_two_mul_one, zmod_five_two_mul_four,
        zmod_five_two_mul_two, zmod_five_two_mul_three] at hq
      simp only [hd, map_neg, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      norm_num at hq ⊢
      exact hq
    · intro g
      have hq := hphase (φ g) 3 zmod_five_three_ne_zero
      rw [zmod_five_three_mul_one, zmod_five_three_mul_four,
        zmod_five_three_mul_two, zmod_five_three_mul_three] at hq
      simp only [hd, map_neg, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      norm_num at hq ⊢
      exact hq
    · intro g
      have hq := hphase (φ g) 4 zmod_five_four_ne_zero
      rw [zmod_five_four_mul_one, zmod_five_four_mul_four,
        zmod_five_four_mul_two, zmod_five_four_mul_three] at hq
      simp only [hd, map_neg, map_one, hebar_star, hweight_two,
        hweight_three, hweight_four, y, z, φ, map_pow] at hq ⊢
      norm_num at hq ⊢
      exact hq

lemma no_one_stable_coefficient_pair_of_root_moments
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (h₁ : Cassels.squarefreeCoeff (K := K) 5 m f 4 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₀ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₁ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (he_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = 1)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g ((Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0) -
              (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
                Cassels.squarefreeCoeff (K := K) 5 m f 0)))‖ ^ 2 = 1) :
    False := by
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let d : K := coeff 1 - coeff 0
  let e : K := coeff 2 - coeff 0
  let ebar : K := coeff 3 - coeff 0
  let δ : K := e - d
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have he_int : IsIntegral ℤ e := by
    dsimp only [e, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hδ_int : IsIntegral ℤ δ := he_int.sub hd_int
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have he_lower :
      e ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [e, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hebar_lower :
      ebar ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [ebar, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 3)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have he_ne : e ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₀)
  have hδ_ne : δ ≠ 0 := by
    intro hzero
    apply h₂₁
    dsimp only [δ, e, d, coeff] at hzero
    linear_combination hzero
  have hd_real : d ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 1 0
    dsimp only [d, coeff]
    simpa only [zmod_five_neg_one, neg_zero, h₁] using hstar
  have hebarmap (φ : K →+* ℂ) : φ ebar = star (φ e) := by
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 2 0
    dsimp only [e, ebar, coeff]
    simpa only [zmod_five_neg_two, neg_zero] using hstar.symm
  have he_root : IsOfFinOrder e := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) he_int he_ne ι
    simpa only [e, coeff] using
      (show
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
                Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 <
            (3 : ℝ) / 2 by
          rw [he_moment]
          norm_num)
  have hδ_root : IsOfFinOrder δ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδ_int hδ_ne ι
    simpa only [δ, e, d, coeff] using
      (show
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g ((Cassels.squarefreeCoeff (K := K) 5 m f 2 -
                Cassels.squarefreeCoeff (K := K) 5 m f 0) -
                (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
                  Cassels.squarefreeCoeff (K := K) 5 m f 0)))‖ ^ 2 <
            (3 : ℝ) / 2 by
          rw [hδ_moment]
          norm_num)
  have hweighted : ∑ r : ZMod 5, weight r * coeff r = β := by
    calc
      ∑ r : ZMod 5, weight r * coeff r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hfull :
      β = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
    calc
      β = ∑ r : ZMod 5, weight r * coeff r := hweighted.symm
      _ = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul,
          Cassels.sum_squarefreeWeight_eq_zero (K := K) 5 m hpm,
          zero_mul, sub_zero]
  let ez : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have hez (r : Fin 5) : ez r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (ez r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r * (coeff r - coeff 0)) =
        ∑ r : Fin 5,
          weight (r.val : ZMod 5) *
            (coeff (r.val : ZMod 5) - coeff 0) := by
    symm
    apply Fintype.sum_equiv ez
    intro r
    rw [hez r]
  have hformula :
      β = (weight 1 + weight 4) * d +
        weight 2 * e + weight 3 * ebar := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ, h₁, d, e, ebar, coeff]
    ring
  exact no_one_stable_five_root_pair m hpm hβ_upper
    hd_int hd_ne hd_lower he_lower hebar_lower hd_real
    he_root hδ_root rfl hebarmap hformula

lemma no_one_stable_coefficient_pair_of_delta_skew_root_moments
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (h₁ : Cassels.squarefreeCoeff (K := K) 5 m f 4 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₁ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₂₃ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 3)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 1))‖ ^ 2 = 1)
    (hη_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 3))‖ ^ 2 = 1) :
    False := by
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let d : K := coeff 1 - coeff 0
  let δ : K := coeff 2 - coeff 1
  let δbar : K := coeff 3 - coeff 1
  let η : K := coeff 2 - coeff 3
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hδ_int : IsIntegral ℤ δ := by
    dsimp only [δ, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1)
  have hη_int : IsIntegral ℤ η := by
    dsimp only [η, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 3)
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hδ_lower :
      δ ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [δ, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
  have hδbar_lower :
      δbar ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [δbar, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 3)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have hδ_ne : δ ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₁)
  have hη_ne : η ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₃)
  have hd_real : d ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 1 0
    dsimp only [d, coeff]
    simpa only [zmod_five_neg_one, neg_zero, h₁] using hstar
  have hδbar_star (φ : K →+* ℂ) :
      φ δbar = star (φ δ) := by
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real φ 2 1
    dsimp only [δ, δbar, coeff]
    simpa only [zmod_five_neg_two, zmod_five_neg_one, h₁] using hstar.symm
  have hδ_root : IsOfFinOrder δ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδ_int hδ_ne ι
    simpa only [δ, coeff] using
      (show
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
                Cassels.squarefreeCoeff (K := K) 5 m f 1))‖ ^ 2 <
            (3 : ℝ) / 2 by
          rw [hδ_moment]
          norm_num)
  have hη_root : IsOfFinOrder η := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hη_int hη_ne ι
    simpa only [η, coeff] using
      (show
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K,
              ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
                Cassels.squarefreeCoeff (K := K) 5 m f 3))‖ ^ 2 <
            (3 : ℝ) / 2 by
          rw [hη_moment]
          norm_num)
  have hweighted : ∑ r : ZMod 5, weight r * coeff r = β := by
    calc
      ∑ r : ZMod 5, weight r * coeff r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hfull :
      β = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
    calc
      β = ∑ r : ZMod 5, weight r * coeff r := hweighted.symm
      _ = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul,
          Cassels.sum_squarefreeWeight_eq_zero (K := K) 5 m hpm,
          zero_mul, sub_zero]
  let ez : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have hez (r : Fin 5) : ez r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (ez r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r * (coeff r - coeff 0)) =
        ∑ r : Fin 5,
          weight (r.val : ZMod 5) *
            (coeff (r.val : ZMod 5) - coeff 0) := by
    symm
    apply Fintype.sum_equiv ez
    intro r
    rw [hez r]
  have hweight_sum :
      (weight 1 + weight 4) + (weight 2 + weight 3) = -1 := by
    simpa only [weight, zmod_five_neg_one, zmod_five_neg_two] using
      SmallFiveStable.five_squarefreeWeight_pair_sum m hpm
  have hformula :
      β = -d + weight 2 * δ + weight 3 * δbar := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ, h₁, d, δ, δbar, coeff]
    linear_combination d * hweight_sum
  exact no_one_stable_five_delta_skew_root_pair
    m hpm hβ_upper hd_int hd_ne hd_lower hδ_lower hδbar_lower hd_real
      hδ_root hη_root (by dsimp only [η, δ, δbar]; ring)
      hδbar_star hformula

end Submission.SmallFiveOnePair
