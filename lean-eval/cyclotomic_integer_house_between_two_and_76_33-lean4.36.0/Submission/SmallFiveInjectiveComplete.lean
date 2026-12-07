import Submission.SmallFiveInjective

namespace Submission.SmallFiveInjectiveComplete

open NumberField
open scoped ZMod

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

private lemma zmod_five_neg_three : (-3 : ZMod 5) = 2 := by decide

private lemma zmod_five_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_three_ne_zero : (3 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_four_ne_zero : (4 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_one_ne_four : (1 : ZMod 5) ≠ 4 := by decide

private lemma zmod_five_two_ne_three : (2 : ZMod 5) ≠ 3 := by decide

private lemma zmod_five_one_ne_two : (1 : ZMod 5) ≠ 2 := by decide

private lemma zmod_five_four_ne_three : (4 : ZMod 5) ≠ 3 := by decide

private lemma zmod_five_one_ne_three : (1 : ZMod 5) ≠ 3 := by decide

private lemma zmod_five_four_ne_two : (4 : ZMod 5) ≠ 2 := by decide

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

private lemma pairwise_moment_sum
    {K : Type*} [Field K]
    (moment : K → ℝ) (coeff : ZMod 5 → K)
    (hzero : moment 0 = 0)
    (hneg : ∀ x, moment (-x) = moment x)
    (h40 : moment (coeff 4 - coeff 0) =
      moment (coeff 1 - coeff 0))
    (h30 : moment (coeff 3 - coeff 0) =
      moment (coeff 2 - coeff 0))
    (h43 : moment (coeff 4 - coeff 3) =
      moment (coeff 1 - coeff 2))
    (h42 : moment (coeff 4 - coeff 2) =
      moment (coeff 1 - coeff 3)) :
    (∑ r : ZMod 5, ∑ s : ZMod 5,
        moment (coeff r - coeff s)) =
      4 * moment (coeff 1 - coeff 0) +
        4 * moment (coeff 2 - coeff 0) +
        2 * moment (coeff 1 - coeff 4) +
        2 * moment (coeff 2 - coeff 3) +
        4 * moment (coeff 1 - coeff 2) +
        4 * moment (coeff 1 - coeff 3) := by
  let ez : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have hez (r : Fin 5) : ez r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (ez r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, ∑ s : ZMod 5,
          moment (coeff r - coeff s)) =
        ∑ r : Fin 5, ∑ s : Fin 5,
          moment (coeff (r.val : ZMod 5) -
            coeff (s.val : ZMod 5)) := by
    symm
    apply Fintype.sum_equiv ez
    intro r
    apply Fintype.sum_equiv ez
    intro s
    rw [hez r, hez s]
  have hsymm (x y : K) :
      moment (x - y) = moment (y - x) := by
    rw [show x - y = -(y - x) by ring, hneg]
  rw [hconvert]
  norm_num [Fin.sum_univ_succ, hzero]
  rw [hsymm (coeff 0) (coeff 1),
    hsymm (coeff 0) (coeff 2),
    hsymm (coeff 0) (coeff 3),
    hsymm (coeff 0) (coeff 4),
    hsymm (coeff 2) (coeff 1),
    hsymm (coeff 3) (coeff 1),
    hsymm (coeff 4) (coeff 1),
    hsymm (coeff 3) (coeff 2),
    hsymm (coeff 4) (coeff 2),
    hsymm (coeff 4) (coeff 3),
    h40, h30,
    hsymm (coeff 3) (coeff 4), h43,
    hsymm (coeff 2) (coeff 4), h42]
  ring

private lemma skew_square_eq_neg_one
    (z : ℂ)
    (hz : Complex.normSq (z - star z) = 1) :
    (z - star z) ^ 2 = -1 := by
  have hstar : star (z - star z) = -(z - star z) := by
    rw [star_sub, star_star]
    ring
  have hmul : star (z - star z) * (z - star z) = 1 := by
    change (starRingEnd ℂ) (z - star z) * (z - star z) = 1
    rw [← Complex.normSq_eq_conj_mul_self, hz]
    norm_num
  rw [hstar] at hmul
  linear_combination -hmul

private lemma root_chord_forces_large_distances
    (x z : ℂ)
    (hx : Complex.normSq x = 1)
    (hz : Complex.normSq z = 1)
    (hz_skew : Complex.normSq (z - star z) = 1)
    (hcross : Complex.normSq (x - star z) = 1)
    (hne : x ≠ z) :
    Complex.normSq (x - star x) = 4 ∧
      Complex.normSq (x - z) = 3 := by
  have hx' : x.re ^ 2 + x.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hx
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hz
  have hz_skew' : 4 * z.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hz_skew
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hz_skew
    nlinarith
  have hcross' :
      (x.re - z.re) ^ 2 + (x.im + z.im) ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hcross
    simpa only [Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, sub_neg_eq_add, pow_two] using hcross
  have hz_re_sq : z.re ^ 2 = (3 : ℝ) / 4 := by nlinarith
  have hdot : z.re * x.re - z.im * x.im = (1 : ℝ) / 2 := by
    nlinarith
  have hsq :
      (z.re * x.re - (1 : ℝ) / 2) ^ 2 =
        (z.im * x.im) ^ 2 := by
    have heq :
        z.re * x.re - (1 : ℝ) / 2 = z.im * x.im := by
      linarith
    rw [heq]
  have hfactor : x.re * (x.re - z.re) = 0 := by
    nlinarith
  have hx_re_zero : x.re = 0 := by
    rcases mul_eq_zero.mp hfactor with hx0 | hxeq
    · exact hx0
    · exfalso
      apply hne
      apply Complex.ext
      · exact sub_eq_zero.mp hxeq
      · have hz_im_ne : z.im ≠ 0 := by
          intro hz0
          rw [hz0] at hz_skew'
          norm_num at hz_skew'
        have himprod : z.im * (x.im - z.im) = 0 := by
          rw [sub_eq_zero.mp hxeq] at hdot
          nlinarith
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp himprod).resolve_left hz_im_ne)
  constructor
  · rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith
  · rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith

private lemma two_skew_unit_pairs_force_seven
    (x z : ℂ)
    (hx : Complex.normSq x = 1)
    (hz : Complex.normSq z = 1)
    (hx_skew : Complex.normSq (x - star x) = 1)
    (hz_skew : Complex.normSq (z - star z) = 1)
    (hne : x ≠ z) (hne_star : x ≠ star z) :
    Complex.normSq (x - z) +
        Complex.normSq (x - star z) = 7 := by
  have hx' : x.re ^ 2 + x.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hx
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hz
  have hx_im_sq : 4 * x.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hx_skew
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hx_skew
    nlinarith
  have hz_im_sq : 4 * z.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hz_skew
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hz_skew
    nlinarith
  have hre_sq : x.re ^ 2 = z.re ^ 2 := by nlinarith
  have hre_sum : x.re + z.re = 0 := by
    have hfac : (x.re - z.re) * (x.re + z.re) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfac with heq | hsum
    · exfalso
      have hre : x.re = z.re := sub_eq_zero.mp heq
      have himfac : (x.im - z.im) * (x.im + z.im) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp himfac with him | himstar
      · apply hne
        exact Complex.ext hre (sub_eq_zero.mp him)
      · apply hne_star
        apply Complex.ext
        · simpa only [Complex.star_def, Complex.conj_re] using hre
        · simp only [Complex.star_def, Complex.conj_im]
          linarith
    · exact hsum
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
  nlinarith

private lemma bridge_root_is_real
    (z D : ℂ)
    (hz_skew : Complex.normSq (z - star z) = 1)
    (hD : Complex.normSq D = 1)
    (houter :
      Complex.normSq ((star z + D) - (z + star D)) = 1)
    (hne : star z + D ≠ z) :
    star D = D ∧ D ^ 2 = 1 := by
  have hz_im_sq : 4 * z.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hz_skew
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hz_skew
    nlinarith
  have hD' : D.re ^ 2 + D.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hD
  have houter' : 4 * (D.im - z.im) ^ 2 = 1 := by
    rw [Complex.normSq_apply] at houter
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im] at houter
    nlinarith
  have hfac : D.im * (D.im - 2 * z.im) = 0 := by
    nlinarith
  have hDim : D.im = 0 := by
    rcases mul_eq_zero.mp hfac with hzero | hdouble
    · exact hzero
    · exfalso
      apply hne
      apply Complex.ext
      · simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
        have hDre : D.re = 0 := by
          have hDim_sq : D.im ^ 2 = 1 := by
            rw [sub_eq_zero.mp hdouble]
            nlinarith
          nlinarith [sq_nonneg D.re]
        linarith
      · simp only [Complex.add_im, Complex.star_def, Complex.conj_im]
        linarith
  have hstar : star D = D := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
    · simp only [Complex.star_def, Complex.conj_im]
      linarith
  refine ⟨hstar, ?_⟩
  have hmul : star D * D = 1 := by
    change (starRingEnd ℂ) D * D = 1
    rw [← Complex.normSq_eq_conj_mul_self, hD]
    norm_num
  rw [hstar] at hmul
  simpa only [pow_two] using hmul

theorem five_squarefreeCoeff_not_injective
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂
            (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (g₁ g₂ g₃ g₄ : K ≃ₐ[ℚ] K)
    (hg₁ : g₁ β ≠ β)
    (hg₂ : g₂ β ≠ β) (hg₂₁ : g₂ β ≠ g₁ β)
    (hg₃ : g₃ β ≠ β) (hg₃₁ : g₃ β ≠ g₁ β)
    (hg₃₂ : g₃ β ≠ g₂ β)
    (hg₄ : g₄ β ≠ β) (hg₄₁ : g₄ β ≠ g₁ β)
    (hg₄₂ : g₄ β ≠ g₂ β) (hg₄₃ : g₄ β ≠ g₃ β) :
    ¬Function.Injective
      (Cassels.squarefreeCoeff (K := K) 5 m f) := by
  classical
  letI : IsGalois ℚ K :=
    IsCyclotomicExtension.isGalois {5 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let moment : K → ℝ := fun x =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g x)‖ ^ 2
  intro hinj
  have hMnormalized :=
    SmallFiveLog.normalized_second_moment_lt_15_div_4_of_five_images
      (5 * m) hβ_int hβ_real hβ_upper ι g₁ g₂ g₃ g₄
        hg₁ hg₂ hg₂₁ hg₃ hg₃₁ hg₃₂ hg₄ hg₄₁ hg₄₂ hg₄₃
  have hM : moment β < (15 : ℝ) / 4 := by
    dsimp only [moment, G]
    rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real
      (5 * m) hβ_real ι]
    exact hMnormalized
  have hzero : moment 0 = 0 := by simp [moment]
  have hneg (x : K) : moment (-x) = moment x := by
    simp only [moment, map_neg, norm_neg]
  have h40 :
      moment (coeff 4 - coeff 0) =
        moment (coeff 1 - coeff 0) := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 1 0
    simpa only [zmod_five_neg_one, neg_zero, moment, coeff, G] using h
  have h30 :
      moment (coeff 3 - coeff 0) =
        moment (coeff 2 - coeff 0) := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 2 0
    simpa only [zmod_five_neg_two, neg_zero, moment, coeff, G] using h
  have h43 :
      moment (coeff 4 - coeff 3) =
        moment (coeff 1 - coeff 2) := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 1 2
    simpa only [zmod_five_neg_one, zmod_five_neg_two,
      moment, coeff, G] using h
  have h42 :
      moment (coeff 4 - coeff 2) =
        moment (coeff 1 - coeff 3) := by
    have h :=
      Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
        5 m hpm f hβ hβ_real ι 1 3
    simpa only [zmod_five_neg_one, zmod_five_neg_three,
      moment, coeff, G] using h
  have hpair :
      (∑ r : ZMod 5, ∑ s : ZMod 5,
          moment (coeff r - coeff s)) =
        4 * moment (coeff 1 - coeff 0) +
          4 * moment (coeff 2 - coeff 0) +
          2 * moment (coeff 1 - coeff 4) +
          2 * moment (coeff 2 - coeff 3) +
          4 * moment (coeff 1 - coeff 2) +
          4 * moment (coeff 1 - coeff 3) :=
    pairwise_moment_sum moment coeff hzero hneg h40 h30 h43 h42
  have htotal :=
    Cassels.squarefree_absolute_moment_pairwise 5 m hpm f hβ ι
  have hmoment_budget :
      2 * moment (coeff 1 - coeff 0) +
          2 * moment (coeff 2 - coeff 0) +
          moment (coeff 1 - coeff 4) +
          moment (coeff 2 - coeff 3) +
          2 * moment (coeff 1 - coeff 2) +
          2 * moment (coeff 1 - coeff 3) < 15 := by
    change 2 * ((5 : ℝ) - 1) * moment β =
      ∑ r : ZMod 5, ∑ s : ZMod 5,
        moment (coeff r - coeff s) at htotal
    rw [hpair] at htotal
    nlinarith
  have hmoment_int (r s : ZMod 5) :
      ∃ z : ℤ, moment (coeff r - coeff s) = (z : ℝ) := by
    apply LowerBudget.integralMoment_of_mem_lower 5 m hm
    · dsimp only [coeff]
      exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f s)
    · dsimp only [coeff]
      exact sub_mem
        (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f r)
        (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f s)
  obtain ⟨a, ha⟩ := hmoment_int 1 0
  obtain ⟨b, hb⟩ := hmoment_int 2 0
  obtain ⟨c, hc⟩ := hmoment_int 1 4
  obtain ⟨d, hd⟩ := hmoment_int 2 3
  obtain ⟨e, he⟩ := hmoment_int 1 2
  obtain ⟨q, hq⟩ := hmoment_int 1 3
  have hmoment_one (r s : ZMod 5) (hrs : r ≠ s) :
      (1 : ℝ) ≤ moment (coeff r - coeff s) := by
    dsimp only [moment]
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f s))
      (sub_ne_zero.mpr (hinj.ne hrs)) ι
  have ha_one : (1 : ℤ) ≤ a := by
    have := hmoment_one 1 0 zmod_five_one_ne_zero
    rw [ha] at this
    exact_mod_cast this
  have hb_one : (1 : ℤ) ≤ b := by
    have := hmoment_one 2 0 zmod_five_two_ne_zero
    rw [hb] at this
    exact_mod_cast this
  have hc_one : (1 : ℤ) ≤ c := by
    have := hmoment_one 1 4 zmod_five_one_ne_four
    rw [hc] at this
    exact_mod_cast this
  have hd_one : (1 : ℤ) ≤ d := by
    have := hmoment_one 2 3 zmod_five_two_ne_three
    rw [hd] at this
    exact_mod_cast this
  have he_one : (1 : ℤ) ≤ e := by
    have := hmoment_one 1 2 zmod_five_one_ne_two
    rw [he] at this
    exact_mod_cast this
  have hq_one : (1 : ℤ) ≤ q := by
    have := hmoment_one 1 3 zmod_five_one_ne_three
    rw [hq] at this
    exact_mod_cast this
  have hbudget_real :
      2 * (a : ℝ) + 2 * (b : ℝ) + (c : ℝ) + (d : ℝ) +
          2 * (e : ℝ) + 2 * (q : ℝ) < 15 := by
    rw [← ha, ← hb, ← hc, ← hd, ← he, ← hq]
    exact hmoment_budget
  have hbudget :
      2 * a + 2 * b + c + d + 2 * e + 2 * q ≤ (14 : ℤ) := by
    have hint :
        2 * a + 2 * b + c + d + 2 * e + 2 * q < (15 : ℤ) := by
      exact_mod_cast hbudget_real
    omega
  have hroot (r s : ZMod 5) (hrs : r ≠ s)
      (hone : moment (coeff r - coeff s) = 1) :
      IsOfFinOrder (coeff r - coeff s) := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m)
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f s))
      (sub_ne_zero.mpr (hinj.ne hrs)) ι
    change moment (coeff r - coeff s) < (3 : ℝ) / 2
    rw [hone]
    norm_num
  have hroot_neg {x : K} (hx : IsOfFinOrder x) :
      IsOfFinOrder (-x) := by
    rw [show -x = (-1 : K) * x by ring]
    exact (Cassels.finOrder_neg_one (K := K)).mul hx
  have hreverse {r s : ZMod 5}
      (hrs : IsOfFinOrder (coeff r - coeff s)) :
      IsOfFinOrder (coeff s - coeff r) := by
    rw [show coeff s - coeff r = -(coeff r - coeff s) by ring]
    exact hroot_neg hrs
  have hra (ha1 : a = 1) :
      IsOfFinOrder (coeff 1 - coeff 0) :=
    hroot 1 0 zmod_five_one_ne_zero
      (by rw [ha, ha1]; norm_num)
  have hra' (ha1 : a = 1) :
      IsOfFinOrder (coeff 4 - coeff 0) :=
    hroot 4 0 zmod_five_four_ne_zero
      (by rw [h40, ha, ha1]; norm_num)
  have hrb (hb1 : b = 1) :
      IsOfFinOrder (coeff 2 - coeff 0) :=
    hroot 2 0 zmod_five_two_ne_zero
      (by rw [hb, hb1]; norm_num)
  have hrb' (hb1 : b = 1) :
      IsOfFinOrder (coeff 3 - coeff 0) :=
    hroot 3 0 zmod_five_three_ne_zero
      (by rw [h30, hb, hb1]; norm_num)
  have hrc (hc1 : c = 1) :
      IsOfFinOrder (coeff 1 - coeff 4) :=
    hroot 1 4 zmod_five_one_ne_four
      (by rw [hc, hc1]; norm_num)
  have hrd (hd1 : d = 1) :
      IsOfFinOrder (coeff 2 - coeff 3) :=
    hroot 2 3 zmod_five_two_ne_three
      (by rw [hd, hd1]; norm_num)
  have hre (he1 : e = 1) :
      IsOfFinOrder (coeff 1 - coeff 2) :=
    hroot 1 2 zmod_five_one_ne_two
      (by rw [he, he1]; norm_num)
  have hre' (he1 : e = 1) :
      IsOfFinOrder (coeff 4 - coeff 3) :=
    hroot 4 3 zmod_five_four_ne_three
      (by rw [h43, he, he1]; norm_num)
  have hrq (hq1 : q = 1) :
      IsOfFinOrder (coeff 1 - coeff 3) :=
    hroot 1 3 zmod_five_one_ne_three
      (by rw [hq, hq1]; norm_num)
  have hrq' (hq1 : q = 1) :
      IsOfFinOrder (coeff 4 - coeff 2) :=
    hroot 4 2 zmod_five_four_ne_two
      (by rw [h42, hq, hq1]; norm_num)
  have hK4 :
      2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ e ∨ 2 ≤ q := by
    by_contra h
    push Not at h
    have hc1 : c = 1 := by omega
    have hd1 : d = 1 := by omega
    have he1 : e = 1 := by omega
    have hq1 : q = 1 := by omega
    exact RootGeometry.no_four_pairwise_root_differences
      (coeff 1) (coeff 2) (coeff 3) (coeff 4)
      (hreverse (hre he1))
      (hreverse (hrq hq1))
      (hreverse (hrc hc1))
      (hrd hd1)
      (hreverse (hrq' hq1))
      (hreverse (hre' he1))
  have hK23a :
      2 ≤ a ∨ 2 ≤ e ∨ 2 ≤ q := by
    by_contra h
    push Not at h
    have ha1 : a = 1 := by omega
    have he1 : e = 1 := by omega
    have hq1 : q = 1 := by omega
    exact SmallFiveInjective.no_two_points_with_three_common_root_distances
      (coeff 1) (coeff 4) (coeff 0) (coeff 2) (coeff 3)
      (hinj.ne zmod_five_one_ne_four)
      (hinj.ne zmod_five_two_ne_zero.symm)
      (hinj.ne zmod_five_three_ne_zero.symm)
      (hinj.ne zmod_five_two_ne_three)
      (hreverse (hra ha1))
      (hreverse (hre he1))
      (hreverse (hrq hq1))
      (hreverse (hra' ha1))
      (hreverse (hrq' hq1))
      (hreverse (hre' he1))
  have hK23b :
      2 ≤ b ∨ 2 ≤ e ∨ 2 ≤ q := by
    by_contra h
    push Not at h
    have hb1 : b = 1 := by omega
    have he1 : e = 1 := by omega
    have hq1 : q = 1 := by omega
    exact SmallFiveInjective.no_two_points_with_three_common_root_distances
      (coeff 2) (coeff 3) (coeff 0) (coeff 1) (coeff 4)
      (hinj.ne zmod_five_two_ne_three)
      (hinj.ne zmod_five_one_ne_zero.symm)
      (hinj.ne zmod_five_four_ne_zero.symm)
      (hinj.ne zmod_five_one_ne_four)
      (hreverse (hrb hb1))
      (hre he1)
      (hrq' hq1)
      (hreverse (hrb' hb1))
      (hrq hq1)
      (hre' he1)
  have hK23e :
      2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ q := by
    by_contra h
    push Not at h
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hc1 : c = 1 := by omega
    have hd1 : d = 1 := by omega
    have hq1 : q = 1 := by omega
    exact SmallFiveInjective.no_two_points_with_three_common_root_distances
      (coeff 1) (coeff 2) (coeff 0) (coeff 3) (coeff 4)
      (hinj.ne zmod_five_one_ne_two)
      (hinj.ne zmod_five_three_ne_zero.symm)
      (hinj.ne zmod_five_four_ne_zero.symm)
      (hinj.ne zmod_five_four_ne_three.symm)
      (hreverse (hra ha1))
      (hreverse (hrq hq1))
      (hreverse (hrc hc1))
      (hreverse (hrb hb1))
      (hreverse (hrd hd1))
      (hrq' hq1)
  have hK23q :
      2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ e := by
    by_contra h
    push Not at h
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hc1 : c = 1 := by omega
    have hd1 : d = 1 := by omega
    have he1 : e = 1 := by omega
    exact SmallFiveInjective.no_two_points_with_three_common_root_distances
      (coeff 1) (coeff 3) (coeff 0) (coeff 2) (coeff 4)
      (hinj.ne zmod_five_one_ne_three)
      (hinj.ne zmod_five_two_ne_zero.symm)
      (hinj.ne zmod_five_four_ne_zero.symm)
      (hinj.ne zmod_five_four_ne_two.symm)
      (hreverse (hra ha1))
      (hreverse (hre he1))
      (hreverse (hrc hc1))
      (hreverse (hrb' hb1))
      (hrd hd1)
      (hre' he1)
  have hshape :=
    SmallFiveInjective.five_integer_root_graph_shape
      a b c d e q hc_one hd_one he_one hq_one hbudget
        hK4 hK23a hK23b hK23e hK23q
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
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
      β = weight 1 * (coeff 1 - coeff 0) +
        weight 2 * (coeff 2 - coeff 0) +
        weight 3 * (coeff 3 - coeff 0) +
        weight 4 * (coeff 4 - coeff 0) := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ]
    ring
  let phase : (K →+* ℂ) → ZMod 5 → ℂ := fun ψ r =>
    ψ (weight (r * 1)) * ψ (coeff 1 - coeff 0) +
      ψ (weight (r * 2)) * ψ (coeff 2 - coeff 0) +
      ψ (weight (r * 3)) * ψ (coeff 3 - coeff 0) +
      ψ (weight (r * 4)) * ψ (coeff 4 - coeff 0)
  have hphase (ψ : K →+* ℂ) (r : ZMod 5) (hr : r ≠ 0) :
      (phase ψ r).im = 0 ∧
        ‖phase ψ r‖ < (76 : ℝ) / 33 := by
    obtain ⟨aut, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm r hr
    have hmap : ψ (aut β) = phase ψ r := by
      calc
        ψ (aut β) = ψ (aut
            (weight 1 * (coeff 1 - coeff 0) +
              weight 2 * (coeff 2 - coeff 0) +
              weight 3 * (coeff 3 - coeff 0) +
              weight 4 * (coeff 4 - coeff 0))) := by rw [hformula]
        _ = _ := by
          dsimp only [phase]
          simp only [map_add, map_mul]
          rw [hfix (coeff 1 - coeff 0), hfix (coeff 2 - coeff 0),
            hfix (coeff 3 - coeff 0), hfix (coeff 4 - coeff 0),
            hweight 1, hweight 2, hweight 3, hweight 4]
          all_goals
            exact sub_mem
              (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f _)
              (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
    constructor
    · rw [← hmap]
      simpa using
        Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
          hβ_real (ψ.comp aut.toRingHom)
    · rw [← hmap]
      exact Helpers.embedding_norm_lt_of_house_lt hβ_upper
        (ψ.comp aut.toRingHom)
  let φ : G → K →+* ℂ := fun g => ι.comp g.toRingHom
  let y : G → ℂ := fun g => φ g (weight 1)
  let x : G → ℂ := fun g => φ g (coeff 1 - coeff 0)
  let z : G → ℂ := fun g => φ g (coeff 2 - coeff 0)
  let Z : G → ℂ := fun g => φ g (coeff 3 - coeff 0)
  let X : G → ℂ := fun g => φ g (coeff 4 - coeff 0)
  let A₁c : G → ℂ := fun g =>
    y g * x g + y g ^ 2 * z g + y g ^ 3 * Z g + y g ^ 4 * X g
  let A₂c : G → ℂ := fun g =>
    y g ^ 2 * x g + y g ^ 4 * z g + y g * Z g + y g ^ 3 * X g
  let A₃c : G → ℂ := fun g =>
    y g ^ 3 * x g + y g * z g + y g ^ 4 * Z g + y g ^ 2 * X g
  let A₄c : G → ℂ := fun g =>
    y g ^ 4 * x g + y g ^ 3 * z g + y g ^ 2 * Z g + y g * X g
  let A₁ : G → ℝ := fun g => (A₁c g).re
  let A₂ : G → ℝ := fun g => (A₂c g).re
  let A₃ : G → ℝ := fun g => (A₃c g).re
  let A₄ : G → ℝ := fun g => (A₄c g).re
  have hφ_apply (g : G) (u : K) : φ g u = ι (g u) := rfl
  have hy (g : G) : IsPrimitiveRoot (y g) 5 :=
    hweight_primitive.map_of_injective (φ g).injective
  have hy5 (g : G) : y g ^ 5 = 1 := (hy g).pow_eq_one
  have hysum (g : G) :
      1 + y g + y g ^ 2 + y g ^ 3 + y g ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      (hy g).geom_sum_eq_zero (by norm_num : 1 < 5)
  have hphase_values (g : G) :
      (A₁c g).im = 0 ∧ ‖A₁c g‖ < (76 : ℝ) / 33 ∧
      (A₂c g).im = 0 ∧ ‖A₂c g‖ < (76 : ℝ) / 33 ∧
      (A₃c g).im = 0 ∧ ‖A₃c g‖ < (76 : ℝ) / 33 ∧
      (A₄c g).im = 0 ∧ ‖A₄c g‖ < (76 : ℝ) / 33 := by
    have h₁ := hphase (φ g) 1 zmod_five_one_ne_zero
    have h₂ := hphase (φ g) 2 zmod_five_two_ne_zero
    have h₃ := hphase (φ g) 3 zmod_five_three_ne_zero
    have h₄ := hphase (φ g) 4 zmod_five_four_ne_zero
    dsimp only [phase] at h₁ h₂ h₃ h₄
    rw [zmod_five_two_mul_one, zmod_five_two_mul_two,
      zmod_five_two_mul_three, zmod_five_two_mul_four] at h₂
    rw [zmod_five_three_mul_one, zmod_five_three_mul_two,
      zmod_five_three_mul_three, zmod_five_three_mul_four] at h₃
    rw [zmod_five_four_mul_one, zmod_five_four_mul_two,
      zmod_five_four_mul_three, zmod_five_four_mul_four] at h₄
    simp only [one_mul, hweight_two, hweight_three, hweight_four, map_pow,
      φ] at h₁ h₂ h₃ h₄
    exact ⟨h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2⟩
  have hA₁eq (g : G) : A₁c g = ((A₁ g : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (hphase_values g).1
  have hA₂eq (g : G) : A₂c g = ((A₂ g : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (hphase_values g).2.2.1
  have hA₃eq (g : G) : A₃c g = ((A₃ g : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (hphase_values g).2.2.2.2.1
  have hA₄eq (g : G) : A₄c g = ((A₄ g : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (hphase_values g).2.2.2.2.2.2.1
  have hA₁bound (g : G) : |A₁ g| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm _).trans_lt (hphase_values g).2.1
  have hA₂bound (g : G) : |A₂ g| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm _).trans_lt (hphase_values g).2.2.2.1
  have hA₃bound (g : G) : |A₃ g| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm _).trans_lt (hphase_values g).2.2.2.2.2.1
  have hA₄bound (g : G) : |A₄ g| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm _).trans_lt (hphase_values g).2.2.2.2.2.2.2
  have hunit {u : K} (hu : IsOfFinOrder u) (g : G) :
      Complex.normSq (ι (g u)) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    change ‖(ι.comp g.toRingHom) u‖ ^ 2 = 1
    rw [RootGeometry.embedding_norm_eq_one_of_isOfFinOrder
      (ι.comp g.toRingHom) hu]
    norm_num
  have hstar1 (g : G) :
      ι (g (coeff 4 - coeff 0)) =
        star (ι (g (coeff 1 - coeff 0))) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real (ι.comp g.toRingHom) 1 0
    change (ι.comp g.toRingHom) (coeff 4 - coeff 0) =
      star ((ι.comp g.toRingHom) (coeff 1 - coeff 0))
    simpa only [zmod_five_neg_one, neg_zero, coeff] using h.symm
  have hstar2 (g : G) :
      ι (g (coeff 3 - coeff 0)) =
        star (ι (g (coeff 2 - coeff 0))) := by
    have h :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real (ι.comp g.toRingHom) 2 0
    change (ι.comp g.toRingHom) (coeff 3 - coeff 0) =
      star ((ι.comp g.toRingHom) (coeff 2 - coeff 0))
    simpa only [zmod_five_neg_two, neg_zero, coeff] using h.symm
  have hXstar (g : G) : X g = star (x g) := by
    dsimp only [X, x]
    rw [hφ_apply, hφ_apply]
    exact hstar1 g
  have hZstar (g : G) : Z g = star (z g) := by
    dsimp only [Z, z]
    rw [hφ_apply, hφ_apply]
    exact hstar2 g
  have hmoment_of_point (u : K) (t : ℝ)
      (hpoint : ∀ g : G, Complex.normSq (ι (g u)) = t) :
      moment u = t := by
    dsimp only [moment, G]
    simp_rw [← Complex.normSq_eq_norm_sq, hpoint]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by positivity
    field_simp
  have hmoment_add_of_point (u v : K) (t : ℝ)
      (hpoint : ∀ g : G,
        Complex.normSq (ι (g u)) + Complex.normSq (ι (g v)) = t) :
      moment u + moment v = t := by
    dsimp only [moment, G]
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [← Complex.normSq_eq_norm_sq, hpoint]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) ≠ 0 := by positivity
    field_simp
  have hforced_c (ha1 : a = 1) (hb1 : b = 1)
      (hd1 : d = 1) (hq1 : q = 1) :
      moment (coeff 1 - coeff 4) = 4 ∧
        moment (coeff 1 - coeff 2) = 3 := by
    have hpoint (g : G) :
        Complex.normSq
              (ι (g (coeff 1 - coeff 4))) = 4 ∧
          Complex.normSq
              (ι (g (coeff 1 - coeff 2))) = 3 := by
      let x : ℂ := ι (g (coeff 1 - coeff 0))
      let z : ℂ := ι (g (coeff 2 - coeff 0))
      have hx : Complex.normSq x = 1 := hunit (hra ha1) g
      have hz : Complex.normSq z = 1 := hunit (hrb hb1) g
      have hz_skew : Complex.normSq (z - star z) = 1 := by
        dsimp only [z]
        rw [← hstar2 g]
        convert hunit (hrd hd1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hcross : Complex.normSq (x - star z) = 1 := by
        dsimp only [x, z]
        rw [← hstar2 g]
        convert hunit (hrq hq1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hne : x ≠ z := by
        intro heq
        apply hinj.ne zmod_five_one_ne_two
        have h := (ι.comp g.toRingHom).injective heq
        exact sub_left_inj.mp h
      have hgeom :=
        root_chord_forces_large_distances x z hx hz hz_skew hcross hne
      dsimp only [x, z] at hgeom
      constructor
      · rw [← hstar1 g] at hgeom
        convert hgeom.1 using 1 <;> simp only [map_sub] <;> ring
      · convert hgeom.2 using 1 <;> simp only [map_sub] <;> ring
    exact ⟨
      hmoment_of_point _ 4 (fun g => (hpoint g).1),
      hmoment_of_point _ 3 (fun g => (hpoint g).2)⟩
  have hforced_d (ha1 : a = 1) (hb1 : b = 1)
      (hc1 : c = 1) (hq1 : q = 1) :
      moment (coeff 2 - coeff 3) = 4 ∧
        moment (coeff 1 - coeff 2) = 3 := by
    have hpoint (g : G) :
        Complex.normSq
              (ι (g (coeff 2 - coeff 3))) = 4 ∧
          Complex.normSq
              (ι (g (coeff 1 - coeff 2))) = 3 := by
      let z : ℂ := ι (g (coeff 2 - coeff 0))
      let x : ℂ := ι (g (coeff 1 - coeff 0))
      have hz : Complex.normSq z = 1 := hunit (hrb hb1) g
      have hx : Complex.normSq x = 1 := hunit (hra ha1) g
      have hx_skew : Complex.normSq (x - star x) = 1 := by
        dsimp only [x]
        rw [← hstar1 g]
        convert hunit (hrc hc1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hcross : Complex.normSq (z - star x) = 1 := by
        dsimp only [z, x]
        rw [← hstar1 g]
        convert hunit (hreverse (hrq' hq1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hne : z ≠ x := by
        intro heq
        apply hinj.ne zmod_five_one_ne_two
        have h := (ι.comp g.toRingHom).injective heq
        exact (sub_left_inj.mp h).symm
      have hgeom :=
        root_chord_forces_large_distances z x hz hx hx_skew hcross hne
      dsimp only [z, x] at hgeom
      constructor
      · rw [← hstar2 g] at hgeom
        convert hgeom.1 using 1 <;> simp only [map_sub] <;> ring
      · have heq :
            Complex.normSq (x - z) =
              Complex.normSq (z - x) := by
            rw [show x - z = -(z - x) by ring]
            simp only [Complex.normSq_neg]
        calc
          Complex.normSq (ι (g (coeff 1 - coeff 2))) =
              Complex.normSq (x - z) := by
                congr 1
                dsimp only [x, z]
                simp only [map_sub]
                ring
          _ = Complex.normSq (z - x) := heq
          _ = 3 := hgeom.2
    exact ⟨
      hmoment_of_point _ 4 (fun g => (hpoint g).1),
      hmoment_of_point _ 3 (fun g => (hpoint g).2)⟩
  have hforced_cross_sum (ha1 : a = 1) (hb1 : b = 1)
      (hc1 : c = 1) (hd1 : d = 1) :
      moment (coeff 1 - coeff 2) +
          moment (coeff 1 - coeff 3) = 7 := by
    apply hmoment_add_of_point
    intro g
    let x : ℂ := ι (g (coeff 1 - coeff 0))
    let z : ℂ := ι (g (coeff 2 - coeff 0))
    have hx : Complex.normSq x = 1 := hunit (hra ha1) g
    have hz : Complex.normSq z = 1 := hunit (hrb hb1) g
    have hx_skew : Complex.normSq (x - star x) = 1 := by
      dsimp only [x]
      rw [← hstar1 g]
      convert hunit (hrc hc1) g using 1 <;>
        simp only [map_sub] <;> ring
    have hz_skew : Complex.normSq (z - star z) = 1 := by
      dsimp only [z]
      rw [← hstar2 g]
      convert hunit (hrd hd1) g using 1 <;>
        simp only [map_sub] <;> ring
    have hne : x ≠ z := by
      intro heq
      apply hinj.ne zmod_five_one_ne_two
      have h := (ι.comp g.toRingHom).injective heq
      exact sub_left_inj.mp h
    have hne_star : x ≠ star z := by
      dsimp only [x, z]
      rw [← hstar2 g]
      intro heq
      apply hinj.ne zmod_five_one_ne_three
      have h := (ι.comp g.toRingHom).injective heq
      exact sub_left_inj.mp h
    have hgeom :=
      two_skew_unit_pairs_force_seven
        x z hx hz hx_skew hz_skew hne hne_star
    dsimp only [x, z] at hgeom
    rw [← hstar2 g] at hgeom
    convert hgeom using 1 <;> simp only [map_sub] <;> ring
  have hforced_c_q (ha1 : a = 1) (hb1 : b = 1)
      (hd1 : d = 1) (he1 : e = 1) :
      moment (coeff 1 - coeff 4) = 4 ∧
        moment (coeff 1 - coeff 3) = 3 := by
    have hpoint (g : G) :
        Complex.normSq (ι (g (coeff 1 - coeff 4))) = 4 ∧
          Complex.normSq (ι (g (coeff 1 - coeff 3))) = 3 := by
      have hx : Complex.normSq (x g) = 1 := by
        change Complex.normSq ((φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hra ha1) g
      have hZ : Complex.normSq (Z g) = 1 := by
        change Complex.normSq ((φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hrb' hb1) g
      have hZskew : Complex.normSq (Z g - star (Z g)) = 1 := by
        have hstarZ : star (Z g) = z g := by
          rw [hZstar g, star_star]
        rw [hstarZ]
        change Complex.normSq
          ((φ g) (coeff 3 - coeff 0) -
            (φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hrd hd1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hcross : Complex.normSq (x g - star (Z g)) = 1 := by
        have hstarZ : star (Z g) = z g := by
          rw [hZstar g, star_star]
        rw [hstarZ]
        change Complex.normSq
          ((φ g) (coeff 1 - coeff 0) -
            (φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hre he1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hne : x g ≠ Z g := by
        intro heq
        apply hinj.ne zmod_five_one_ne_three
        have hmap := (φ g).injective heq
        exact sub_left_inj.mp hmap
      have hgeom :=
        root_chord_forces_large_distances
          (x g) (Z g) hx hZ hZskew hcross hne
      constructor
      · rw [← hXstar g] at hgeom
        rw [← hφ_apply]
        convert hgeom.1 using 1 <;>
          simp only [x, X, map_sub] <;> ring
      · rw [← hφ_apply]
        convert hgeom.2 using 1 <;>
          simp only [x, Z, map_sub] <;> ring
    exact ⟨
      hmoment_of_point _ 4 (fun g => (hpoint g).1),
      hmoment_of_point _ 3 (fun g => (hpoint g).2)⟩
  have hforced_d_q (ha1 : a = 1) (hb1 : b = 1)
      (hc1 : c = 1) (he1 : e = 1) :
      moment (coeff 2 - coeff 3) = 4 ∧
        moment (coeff 1 - coeff 3) = 3 := by
    have hpoint (g : G) :
        Complex.normSq (ι (g (coeff 2 - coeff 3))) = 4 ∧
          Complex.normSq (ι (g (coeff 4 - coeff 2))) = 3 := by
      have hz : Complex.normSq (z g) = 1 := by
        change Complex.normSq ((φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hrb hb1) g
      have hX : Complex.normSq (X g) = 1 := by
        change Complex.normSq ((φ g) (coeff 4 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hra' ha1) g
      have hXskew : Complex.normSq (X g - star (X g)) = 1 := by
        have hstarX : star (X g) = x g := by
          rw [hXstar g, star_star]
        rw [hstarX]
        change Complex.normSq
          ((φ g) (coeff 4 - coeff 0) -
            (φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hrc hc1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hcross : Complex.normSq (z g - star (X g)) = 1 := by
        have hstarX : star (X g) = x g := by
          rw [hXstar g, star_star]
        rw [hstarX]
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hre he1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hne : z g ≠ X g := by
        intro heq
        apply hinj.ne zmod_five_four_ne_two.symm
        have hmap := (φ g).injective heq
        exact sub_left_inj.mp hmap
      have hgeom :=
        root_chord_forces_large_distances
          (z g) (X g) hz hX hXskew hcross hne
      constructor
      · rw [← hZstar g] at hgeom
        rw [← hφ_apply]
        convert hgeom.1 using 1 <;>
          simp only [z, Z, map_sub] <;> ring
      · rw [← hφ_apply]
        have heq :
            Complex.normSq (X g - z g) =
              Complex.normSq (z g - X g) := by
          rw [show X g - z g = -(z g - X g) by ring,
            Complex.normSq_neg]
        calc
          Complex.normSq ((φ g) (coeff 4 - coeff 2)) =
              Complex.normSq (X g - z g) := by
                congr 1
                simp only [X, z, map_sub]
                ring
          _ = Complex.normSq (z g - X g) := heq
          _ = 3 := hgeom.2
    constructor
    · exact hmoment_of_point _ 4 (fun g => (hpoint g).1)
    · rw [← h42]
      exact hmoment_of_point _ 3 (fun g => (hpoint g).2)
  have hleft_contra (ha2 : a = 2) (hb1 : b = 1)
      (hc1 : c = 1) (hd1 : d = 1) (he2 : e = 2)
      (hq1 : q = 1) : False := by
    let D : G → ℂ := fun g => x g - Z g
    let T : G → ℝ := fun g => Complex.normSq (x g) - 2
    have hgeometry (g : G) :
        z g * Z g = 1 ∧
        (z g - Z g) ^ 2 = -1 ∧
        star (D g) = D g ∧
        D g ^ 2 = 1 ∧
        x g = Z g + D g ∧
        X g = z g + D g := by
      have hz : Complex.normSq (z g) = 1 := by
        change Complex.normSq ((φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hrb hb1) g
      have hzZ : z g * Z g = 1 := by
        rw [hZstar g, mul_comm]
        change (starRingEnd ℂ) (z g) * z g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hz]
        norm_num
      have hskew_norm : Complex.normSq (z g - star (z g)) = 1 := by
        rw [← hZstar g]
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hrd hd1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hskew := skew_square_eq_neg_one (z g) hskew_norm
      rw [← hZstar g] at hskew
      have hDnorm : Complex.normSq (D g) = 1 := by
        dsimp only [D]
        change Complex.normSq
          ((φ g) (coeff 1 - coeff 0) -
            (φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hrq hq1) g using 1 <;>
          simp only [map_sub] <;> ring
      have houter :
          Complex.normSq
            ((star (z g) + D g) -
              (z g + star (D g))) = 1 := by
        have hcunit := hunit (hrc hc1) g
        have heq :
            (star (z g) + D g) -
                (z g + star (D g)) =
              x g - X g := by
          dsimp only [D]
          rw [star_sub, ← hXstar g, hZstar g, star_star]
          ring
        rw [heq]
        change Complex.normSq
          ((φ g) (coeff 1 - coeff 0) -
            (φ g) (coeff 4 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hcunit using 1 <;>
          simp only [map_sub] <;> ring
      have hne : star (z g) + D g ≠ z g := by
        intro heq
        have hxz : x g = z g := by
          rw [← hZstar g] at heq
          dsimp only [D] at heq
          linear_combination heq
        apply hinj.ne zmod_five_one_ne_two
        have hmap := (φ g).injective hxz
        exact sub_left_inj.mp hmap
      have hbridge :=
        bridge_root_is_real (z g) (D g) hskew_norm hDnorm houter hne
      have hxrep : x g = Z g + D g := by
        dsimp only [D]
        ring
      have hXrep : X g = z g + D g := by
        calc
          X g = star (x g) := hXstar g
          _ = star (Z g + D g) := by rw [hxrep]
          _ = z g + D g := by
            rw [star_add, hbridge.1, hZstar g, star_star]
      exact ⟨hzZ, hskew, hbridge.1, hbridge.2, hxrep, hXrep⟩
    have hTeq (g : G) :
        D g * (z g + Z g) = ((T g : ℝ) : ℂ) := by
      rcases hgeometry g with
        ⟨hzZ, _hskew, _hDstar, hDsq, hxrep, hXrep⟩
      have hnorm :
          ((Complex.normSq (x g) : ℝ) : ℂ) =
            2 + D g * (z g + Z g) := by
        calc
          ((Complex.normSq (x g) : ℝ) : ℂ) =
              star (x g) * x g :=
            Complex.normSq_eq_conj_mul_self
          _ = X g * x g := by rw [hXstar g]
          _ = 2 + D g * (z g + Z g) := by
            rw [hXrep, hxrep]
            calc
              (z g + D g) * (Z g + D g) =
                  z g * Z g + D g ^ 2 + D g * (z g + Z g) := by
                    ring
              _ = _ := by rw [hzZ, hDsq]; ring
      dsimp only [T]
      push_cast
      linear_combination -hnorm
    have hTsum : ∑ g : G, T g = 0 := by
      have hm := ha
      rw [ha2] at hm
      have hpoint (g : G) :
          ‖ι (g (coeff 1 - coeff 0))‖ ^ 2 = 2 + T g := by
        change ‖x g‖ ^ 2 = 2 + T g
        rw [← Complex.normSq_eq_norm_sq]
        dsimp only [T]
        ring
      dsimp only [moment, G] at hm
      simp_rw [hpoint] at hm
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      linarith
    have hpower (g : G) :
        A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
            14 + 2 * T g ∧
          A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
            152 + 64 * T g := by
      rcases hgeometry g with
        ⟨hzZ, hskew, _hDstar, hDsq, hxrep, hXrep⟩
      have hp :=
        SmallFiveInjectiveAlgebra.left_pattern_power_identities
          (y g) (z g) (Z g) (D g) (hy5 g) (hysum g)
            hzZ hskew hDsq
      dsimp only at hp
      rw [← hxrep, ← hXrep] at hp
      change
        A₁c g ^ 2 + A₂c g ^ 2 + A₃c g ^ 2 + A₄c g ^ 2 =
            14 + 2 * D g * (z g + Z g) ∧
          A₁c g ^ 4 + A₂c g ^ 4 + A₃c g ^ 4 + A₄c g ^ 4 =
            152 + 64 * D g * (z g + Z g) at hp
      rw [hA₁eq g, hA₂eq g, hA₃eq g, hA₄eq g] at hp
      have htwo :
          2 * D g * (z g + Z g) =
            2 * (D g * (z g + Z g)) := by ring
      have hsixtyfour :
          64 * D g * (z g + Z g) =
            64 * (D g * (z g + Z g)) := by ring
      rw [htwo, hsixtyfour, hTeq g] at hp
      exact_mod_cast hp
    exact
      SmallFiveInjectiveAverage.left_pattern_average_contradiction
        T A₁ A₂ A₃ A₄ hTsum
        (fun g => (hpower g).1) (fun g => (hpower g).2)
        hA₁bound hA₂bound hA₃bound hA₄bound
  have hright_contra (ha1 : a = 1) (hb2 : b = 2)
      (hc1 : c = 1) (hd1 : d = 1) (he2 : e = 2)
      (hq1 : q = 1) : False := by
    let D : G → ℂ := fun g => X g - z g
    let T : G → ℝ := fun g => 2 - Complex.normSq (z g)
    have hgeometry (g : G) :
        x g * X g = 1 ∧
        (x g - X g) ^ 2 = -1 ∧
        star (D g) = D g ∧
        D g ^ 2 = 1 ∧
        z g = X g - D g ∧
        Z g = x g - D g := by
      have hx : Complex.normSq (x g) = 1 := by
        change Complex.normSq ((φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hra ha1) g
      have hxX : x g * X g = 1 := by
        rw [hXstar g, mul_comm]
        change (starRingEnd ℂ) (x g) * x g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hx]
        norm_num
      have hskew_norm : Complex.normSq (x g - star (x g)) = 1 := by
        rw [← hXstar g]
        change Complex.normSq
          ((φ g) (coeff 1 - coeff 0) -
            (φ g) (coeff 4 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hrc hc1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hskew := skew_square_eq_neg_one (x g) hskew_norm
      rw [← hXstar g] at hskew
      have hDnorm : Complex.normSq (D g) = 1 := by
        dsimp only [D]
        change Complex.normSq
          ((φ g) (coeff 4 - coeff 0) -
            (φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hrq' hq1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hnegDnorm : Complex.normSq (-D g) = 1 := by
        rw [Complex.normSq_neg, hDnorm]
      have houter :
          Complex.normSq
            ((star (x g) + -D g) -
              (x g + star (-D g))) = 1 := by
        have hdunit := hunit (hrd hd1) g
        have heq :
            (star (x g) + -D g) -
                (x g + star (-D g)) =
              z g - Z g := by
          have hstarX : star (X g) = x g := by
            rw [hXstar g, star_star]
          dsimp only [D]
          rw [star_neg, star_sub, ← hXstar g, hstarX, ← hZstar g]
          ring
        rw [heq]
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hdunit using 1 <;>
          simp only [map_sub] <;> ring
      have hne : star (x g) + -D g ≠ x g := by
        intro heq
        have hzx : z g = x g := by
          rw [← hXstar g] at heq
          dsimp only [D] at heq
          linear_combination heq
        apply hinj.ne zmod_five_one_ne_two
        have hmap := (φ g).injective hzx
        exact (sub_left_inj.mp hmap).symm
      have hbridge :=
        bridge_root_is_real (x g) (-D g)
          hskew_norm hnegDnorm houter hne
      have hDstar : star (D g) = D g := by
        rw [star_neg] at hbridge
        exact neg_inj.mp hbridge.1
      have hDsq : D g ^ 2 = 1 := by
        have hsquare := hbridge.2
        ring_nf at hsquare
        exact hsquare
      have hzrep : z g = X g - D g := by
        dsimp only [D]
        ring
      have hZrep : Z g = x g - D g := by
        calc
          Z g = star (z g) := hZstar g
          _ = star (X g - D g) := by rw [hzrep]
          _ = x g - D g := by
            rw [star_sub, hDstar, hXstar g, star_star]
      exact ⟨hxX, hskew, hDstar, hDsq, hzrep, hZrep⟩
    have hTeq (g : G) :
        D g * (x g + X g) = ((T g : ℝ) : ℂ) := by
      rcases hgeometry g with
        ⟨hxX, _hskew, _hDstar, hDsq, hzrep, hZrep⟩
      have hnorm :
          ((Complex.normSq (z g) : ℝ) : ℂ) =
            2 - D g * (x g + X g) := by
        calc
          ((Complex.normSq (z g) : ℝ) : ℂ) =
              star (z g) * z g :=
            Complex.normSq_eq_conj_mul_self
          _ = Z g * z g := by rw [hZstar g]
          _ = 2 - D g * (x g + X g) := by
            rw [hZrep, hzrep]
            calc
              (x g - D g) * (X g - D g) =
                  x g * X g + D g ^ 2 - D g * (x g + X g) := by
                    ring
              _ = _ := by rw [hxX, hDsq]; ring
      dsimp only [T]
      push_cast
      linear_combination hnorm
    have hTsum : ∑ g : G, T g = 0 := by
      have hm := hb
      rw [hb2] at hm
      have hpoint (g : G) :
          ‖ι (g (coeff 2 - coeff 0))‖ ^ 2 = 2 - T g := by
        change ‖z g‖ ^ 2 = 2 - T g
        rw [← Complex.normSq_eq_norm_sq]
        dsimp only [T]
        ring
      dsimp only [moment, G] at hm
      simp_rw [hpoint] at hm
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      linarith
    have hpower (g : G) :
        A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
            14 - 2 * T g ∧
          A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
            92 - 4 * T g := by
      rcases hgeometry g with
        ⟨hxX, hskew, _hDstar, hDsq, hzrep, hZrep⟩
      have hp :=
        SmallFiveInjectiveAlgebra.right_pattern_power_identities
          (y g) (x g) (X g) (D g) (hy5 g) (hysum g)
            hxX hskew hDsq
      dsimp only at hp
      rw [← hzrep, ← hZrep] at hp
      change
        A₁c g ^ 2 + A₂c g ^ 2 + A₃c g ^ 2 + A₄c g ^ 2 =
            14 - 2 * D g * (x g + X g) ∧
          A₁c g ^ 4 + A₂c g ^ 4 + A₃c g ^ 4 + A₄c g ^ 4 =
            92 - 4 * D g * (x g + X g) at hp
      rw [hA₁eq g, hA₂eq g, hA₃eq g, hA₄eq g] at hp
      have htwo :
          2 * D g * (x g + X g) =
            2 * (D g * (x g + X g)) := by ring
      have hfour :
          4 * D g * (x g + X g) =
            4 * (D g * (x g + X g)) := by ring
      rw [htwo, hfour, hTeq g] at hp
      exact_mod_cast hp
    exact
      SmallFiveInjectiveAverage.right_pattern_average_contradiction
        T A₁ A₂ A₃ A₄ hTsum
        (fun g => (hpower g).1) (fun g => (hpower g).2)
        hA₁bound hA₂bound hA₃bound hA₄bound
  have hleft_swap_contra (ha1 : a = 1) (hb2 : b = 2)
      (hc1 : c = 1) (hd1 : d = 1) (he1 : e = 1)
      (hq2 : q = 2) : False := by
    let D : G → ℂ := fun g => z g - x g
    let T : G → ℝ := fun g => Complex.normSq (z g) - 2
    have hgeometry (g : G) :
        X g * x g = 1 ∧
        (X g - x g) ^ 2 = -1 ∧
        star (D g) = D g ∧
        D g ^ 2 = 1 ∧
        z g = x g + D g ∧
        Z g = X g + D g := by
      have hx : Complex.normSq (x g) = 1 := by
        change Complex.normSq ((φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hra ha1) g
      have hXx : X g * x g = 1 := by
        rw [hXstar g]
        change (starRingEnd ℂ) (x g) * x g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hx]
        norm_num
      have hskew_norm : Complex.normSq (X g - star (X g)) = 1 := by
        have hstarX : star (X g) = x g := by
          rw [hXstar g, star_star]
        rw [hstarX]
        change Complex.normSq
          ((φ g) (coeff 4 - coeff 0) -
            (φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hrc hc1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hskew := skew_square_eq_neg_one (X g) hskew_norm
      have hstarX : star (X g) = x g := by
        rw [hXstar g, star_star]
      rw [hstarX] at hskew
      have hDnorm : Complex.normSq (D g) = 1 := by
        dsimp only [D]
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hre he1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have houter :
          Complex.normSq
            ((star (X g) + D g) -
              (X g + star (D g))) = 1 := by
        have hdunit := hunit (hrd hd1) g
        have heq :
            (star (X g) + D g) -
                (X g + star (D g)) =
              z g - Z g := by
          have hstarx : star (x g) = X g := (hXstar g).symm
          dsimp only [D]
          rw [star_sub, hstarX, hstarx, ← hZstar g]
          ring
        rw [heq]
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hdunit using 1 <;>
          simp only [map_sub] <;> ring
      have hne : star (X g) + D g ≠ X g := by
        intro heq
        have hzX : z g = X g := by
          rw [hstarX] at heq
          dsimp only [D] at heq
          linear_combination heq
        apply hinj.ne zmod_five_four_ne_two.symm
        have hmap := (φ g).injective hzX
        exact sub_left_inj.mp hmap
      have hbridge :=
        bridge_root_is_real (X g) (D g)
          hskew_norm hDnorm houter hne
      have hzrep : z g = x g + D g := by
        dsimp only [D]
        ring
      have hZrep : Z g = X g + D g := by
        calc
          Z g = star (z g) := hZstar g
          _ = star (x g + D g) := by rw [hzrep]
          _ = X g + D g := by
            rw [star_add, hbridge.1, ← hXstar g]
      exact ⟨hXx, hskew, hbridge.1, hbridge.2, hzrep, hZrep⟩
    have hTeq (g : G) :
        D g * (X g + x g) = ((T g : ℝ) : ℂ) := by
      rcases hgeometry g with
        ⟨hXx, _hskew, _hDstar, hDsq, hzrep, hZrep⟩
      have hnorm :
          ((Complex.normSq (z g) : ℝ) : ℂ) =
            2 + D g * (X g + x g) := by
        calc
          ((Complex.normSq (z g) : ℝ) : ℂ) =
              star (z g) * z g :=
            Complex.normSq_eq_conj_mul_self
          _ = Z g * z g := by rw [hZstar g]
          _ = 2 + D g * (X g + x g) := by
            rw [hZrep, hzrep]
            calc
              (X g + D g) * (x g + D g) =
                  X g * x g + D g ^ 2 + D g * (X g + x g) := by
                    ring
              _ = _ := by rw [hXx, hDsq]; ring
      dsimp only [T]
      push_cast
      linear_combination -hnorm
    have hTsum : ∑ g : G, T g = 0 := by
      have hm := hb
      rw [hb2] at hm
      have hpoint (g : G) :
          ‖ι (g (coeff 2 - coeff 0))‖ ^ 2 = 2 + T g := by
        change ‖z g‖ ^ 2 = 2 + T g
        rw [← Complex.normSq_eq_norm_sq]
        dsimp only [T]
        ring
      dsimp only [moment, G] at hm
      simp_rw [hpoint] at hm
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      linarith
    have hpower (g : G) :
        A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
            14 + 2 * T g ∧
          A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
            152 + 64 * T g := by
      rcases hgeometry g with
        ⟨hXx, hskew, _hDstar, hDsq, hzrep, hZrep⟩
      have hp :=
        SmallFiveInjectiveAlgebra.left_pattern_power_identities
          (y g) (X g) (x g) (D g) (hy5 g) (hysum g)
            hXx hskew hDsq
      dsimp only at hp
      rw [← hzrep, ← hZrep] at hp
      have hp' :
          A₃c g ^ 2 + A₁c g ^ 2 + A₄c g ^ 2 + A₂c g ^ 2 =
              14 + 2 * D g * (X g + x g) ∧
            A₃c g ^ 4 + A₁c g ^ 4 + A₄c g ^ 4 + A₂c g ^ 4 =
              152 + 64 * D g * (X g + x g) := by
        convert hp using 1 <;>
          dsimp only [A₁c, A₂c, A₃c, A₄c] <;> ring
      rw [hA₁eq g, hA₂eq g, hA₃eq g, hA₄eq g] at hp'
      have htwo :
          2 * D g * (X g + x g) =
            2 * (D g * (X g + x g)) := by ring
      have hsixtyfour :
          64 * D g * (X g + x g) =
            64 * (D g * (X g + x g)) := by ring
      rw [htwo, hsixtyfour, hTeq g] at hp'
      have hpR :
          A₃ g ^ 2 + A₁ g ^ 2 + A₄ g ^ 2 + A₂ g ^ 2 =
              14 + 2 * T g ∧
            A₃ g ^ 4 + A₁ g ^ 4 + A₄ g ^ 4 + A₂ g ^ 4 =
              152 + 64 * T g := by
        exact_mod_cast hp'
      constructor
      · linear_combination hpR.1
      · linear_combination hpR.2
    exact
      SmallFiveInjectiveAverage.left_pattern_average_contradiction
        T A₁ A₂ A₃ A₄ hTsum
        (fun g => (hpower g).1) (fun g => (hpower g).2)
        hA₁bound hA₂bound hA₃bound hA₄bound
  have hright_swap_contra (ha2 : a = 2) (hb1 : b = 1)
      (hc1 : c = 1) (hd1 : d = 1) (he1 : e = 1)
      (hq2 : q = 2) : False := by
    let D : G → ℂ := fun g => Z g - X g
    let T : G → ℝ := fun g => 2 - Complex.normSq (X g)
    have hgeometry (g : G) :
        z g * Z g = 1 ∧
        (z g - Z g) ^ 2 = -1 ∧
        star (D g) = D g ∧
        D g ^ 2 = 1 ∧
        X g = Z g - D g ∧
        x g = z g - D g := by
      have hz : Complex.normSq (z g) = 1 := by
        change Complex.normSq ((φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hrb hb1) g
      have hzZ : z g * Z g = 1 := by
        rw [hZstar g, mul_comm]
        change (starRingEnd ℂ) (z g) * z g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hz]
        norm_num
      have hskew_norm : Complex.normSq (z g - star (z g)) = 1 := by
        rw [← hZstar g]
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hrd hd1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hskew := skew_square_eq_neg_one (z g) hskew_norm
      rw [← hZstar g] at hskew
      have hDnorm : Complex.normSq (D g) = 1 := by
        dsimp only [D]
        change Complex.normSq
          ((φ g) (coeff 3 - coeff 0) -
            (φ g) (coeff 4 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hre' he1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hnegDnorm : Complex.normSq (-D g) = 1 := by
        rw [Complex.normSq_neg, hDnorm]
      have houter :
          Complex.normSq
            ((star (z g) + -D g) -
              (z g + star (-D g))) = 1 := by
        have hcunit := hunit (hreverse (hrc hc1)) g
        have heq :
            (star (z g) + -D g) -
                (z g + star (-D g)) =
              X g - x g := by
          have hstarZ : star (Z g) = z g := by
            rw [hZstar g, star_star]
          have hstarX : star (X g) = x g := by
            rw [hXstar g, star_star]
          dsimp only [D]
          rw [star_neg, star_sub, ← hZstar g, hstarZ, hstarX]
          ring
        rw [heq]
        change Complex.normSq
          ((φ g) (coeff 4 - coeff 0) -
            (φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hcunit using 1 <;>
          simp only [map_sub] <;> ring
      have hne : star (z g) + -D g ≠ z g := by
        intro heq
        have hXz : X g = z g := by
          rw [← hZstar g] at heq
          dsimp only [D] at heq
          linear_combination heq
        apply hinj.ne zmod_five_four_ne_two
        have hmap := (φ g).injective hXz
        exact sub_left_inj.mp hmap
      have hbridge :=
        bridge_root_is_real (z g) (-D g)
          hskew_norm hnegDnorm houter hne
      have hDstar : star (D g) = D g := by
        rw [star_neg] at hbridge
        exact neg_inj.mp hbridge.1
      have hDsq : D g ^ 2 = 1 := by
        have hsquare := hbridge.2
        ring_nf at hsquare
        exact hsquare
      have hXrep : X g = Z g - D g := by
        dsimp only [D]
        ring
      have hxrep : x g = z g - D g := by
        calc
          x g = star (X g) := by rw [hXstar g, star_star]
          _ = star (Z g - D g) := by rw [hXrep]
          _ = z g - D g := by
            rw [star_sub, hDstar, hZstar g, star_star]
      exact ⟨hzZ, hskew, hDstar, hDsq, hXrep, hxrep⟩
    have hTeq (g : G) :
        D g * (z g + Z g) = ((T g : ℝ) : ℂ) := by
      rcases hgeometry g with
        ⟨hzZ, _hskew, _hDstar, hDsq, hXrep, hxrep⟩
      have hnorm :
          ((Complex.normSq (X g) : ℝ) : ℂ) =
            2 - D g * (z g + Z g) := by
        calc
          ((Complex.normSq (X g) : ℝ) : ℂ) =
              star (X g) * X g :=
            Complex.normSq_eq_conj_mul_self
          _ = x g * X g := by rw [hXstar g, star_star]
          _ = 2 - D g * (z g + Z g) := by
            rw [hxrep, hXrep]
            calc
              (z g - D g) * (Z g - D g) =
                  z g * Z g + D g ^ 2 - D g * (z g + Z g) := by
                    ring
              _ = _ := by rw [hzZ, hDsq]; ring
      dsimp only [T]
      push_cast
      linear_combination hnorm
    have hTsum : ∑ g : G, T g = 0 := by
      have hm : moment (coeff 4 - coeff 0) = 2 := by
        rw [h40, ha, ha2]
        norm_num
      have hpoint (g : G) :
          ‖ι (g (coeff 4 - coeff 0))‖ ^ 2 = 2 - T g := by
        change ‖X g‖ ^ 2 = 2 - T g
        rw [← Complex.normSq_eq_norm_sq]
        dsimp only [T]
        ring
      dsimp only [moment, G] at hm
      simp_rw [hpoint] at hm
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      linarith
    have hpower (g : G) :
        A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
            14 - 2 * T g ∧
          A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
            92 - 4 * T g := by
      rcases hgeometry g with
        ⟨hzZ, hskew, _hDstar, hDsq, hXrep, hxrep⟩
      have hp :=
        SmallFiveInjectiveAlgebra.right_pattern_power_identities
          (y g) (z g) (Z g) (D g) (hy5 g) (hysum g)
            hzZ hskew hDsq
      dsimp only at hp
      rw [← hXrep, ← hxrep] at hp
      have hp' :
          A₃c g ^ 2 + A₁c g ^ 2 + A₄c g ^ 2 + A₂c g ^ 2 =
              14 - 2 * D g * (z g + Z g) ∧
            A₃c g ^ 4 + A₁c g ^ 4 + A₄c g ^ 4 + A₂c g ^ 4 =
              92 - 4 * D g * (z g + Z g) := by
        convert hp using 1 <;>
          dsimp only [A₁c, A₂c, A₃c, A₄c] <;> ring
      rw [hA₁eq g, hA₂eq g, hA₃eq g, hA₄eq g] at hp'
      have htwo :
          2 * D g * (z g + Z g) =
            2 * (D g * (z g + Z g)) := by ring
      have hfour :
          4 * D g * (z g + Z g) =
            4 * (D g * (z g + Z g)) := by ring
      rw [htwo, hfour, hTeq g] at hp'
      have hpR :
          A₃ g ^ 2 + A₁ g ^ 2 + A₄ g ^ 2 + A₂ g ^ 2 =
              14 - 2 * T g ∧
            A₃ g ^ 4 + A₁ g ^ 4 + A₄ g ^ 4 + A₂ g ^ 4 =
              92 - 4 * T g := by
        exact_mod_cast hp'
      constructor
      · linear_combination hpR.1
      · linear_combination hpR.2
    exact
      SmallFiveInjectiveAverage.right_pattern_average_contradiction
        T A₁ A₂ A₃ A₄ hTsum
        (fun g => (hpower g).1) (fun g => (hpower g).2)
        hA₁bound hA₂bound hA₃bound hA₄bound
  have hfour_root_contra (ha1 : a = 1) (hb1 : b = 1)
      (hc2 : c = 2) (hd2 : d = 2) (he2 : e = 2)
      (hq1 : q = 1) : False := by
    let U : G → ℝ := fun g => (x g + X g).re
    let T : G → ℝ := fun g => (z g + Z g).re
    have hgeometry (g : G) :
        x g * X g = 1 ∧ z g * Z g = 1 ∧
          x g * z g + X g * Z g = 1 ∧
          x g + X g = ((U g : ℝ) : ℂ) ∧
          z g + Z g = ((T g : ℝ) : ℂ) := by
      have hx : Complex.normSq (x g) = 1 := by
        change Complex.normSq ((φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hra ha1) g
      have hz : Complex.normSq (z g) = 1 := by
        change Complex.normSq ((φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hrb hb1) g
      have hxX : x g * X g = 1 := by
        rw [hXstar g, mul_comm]
        change (starRingEnd ℂ) (x g) * x g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hx]
        norm_num
      have hzZ : z g * Z g = 1 := by
        rw [hZstar g, mul_comm]
        change (starRingEnd ℂ) (z g) * z g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hz]
        norm_num
      have hqnorm : Complex.normSq (x g - Z g) = 1 := by
        change Complex.normSq
          ((φ g) (coeff 1 - coeff 0) -
            (φ g) (coeff 3 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hrq hq1) g using 1 <;>
          simp only [map_sub] <;> ring
      have hconj :
          star (x g - Z g) = X g - z g := by
        rw [star_sub, ← hXstar g, hZstar g, star_star]
      have hmul : (X g - z g) * (x g - Z g) = 1 := by
        rw [← hconj]
        change (starRingEnd ℂ) (x g - Z g) * (x g - Z g) = 1
        rw [← Complex.normSq_eq_conj_mul_self, hqnorm]
        norm_num
      have hcross : x g * z g + X g * Z g = 1 := by
        linear_combination -hmul + hxX + hzZ
      have hUeq : x g + X g = ((U g : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · dsimp only [U]
          rw [hXstar g]
          simp only [Complex.add_im, Complex.ofReal_im,
            Complex.star_def, Complex.conj_im]
          ring
      have hTeq : z g + Z g = ((T g : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · dsimp only [T]
          rw [hZstar g]
          simp only [Complex.add_im, Complex.ofReal_im,
            Complex.star_def, Complex.conj_im]
          ring
      exact ⟨hxX, hzZ, hcross, hUeq, hTeq⟩
    have hrel (g : G) :
        U g ^ 2 + T g ^ 2 - U g * T g = 3 := by
      rcases hgeometry g with ⟨hxX, hzZ, hcross, hUeq, hTeq⟩
      have hr :=
        SmallFiveInjectiveAlgebra.four_root_trace_relation
          (x g) (X g) (z g) (Z g) hxX hzZ hcross
      rw [hUeq, hTeq] at hr
      exact_mod_cast hr
    have hUpoint (g : G) :
        ‖ι (g (coeff 1 - coeff 4))‖ ^ 2 =
          4 - U g ^ 2 := by
      rcases hgeometry g with ⟨hxX, _hzZ, _hcross, hUeq, _hTeq⟩
      have hstarX : star (X g) = x g := by
        rw [hXstar g, star_star]
      have hnorm :
          Complex.normSq (x g - X g) = 4 - U g ^ 2 := by
        have hcast :
            ((Complex.normSq (x g - X g) : ℝ) : ℂ) =
              ((4 - U g ^ 2 : ℝ) : ℂ) := by
          calc
            ((Complex.normSq (x g - X g) : ℝ) : ℂ) =
                star (x g - X g) * (x g - X g) :=
              Complex.normSq_eq_conj_mul_self
            _ = (X g - x g) * (x g - X g) := by
              rw [star_sub, ← hXstar g, hstarX]
            _ = 4 * (x g * X g) - (x g + X g) ^ 2 := by ring
            _ = ((4 - U g ^ 2 : ℝ) : ℂ) := by
              rw [hxX, hUeq]
              push_cast
              ring
        exact_mod_cast hcast
      rw [← Complex.normSq_eq_norm_sq]
      rw [← hφ_apply]
      change Complex.normSq
        ((φ g) (coeff 1 - coeff 4)) = 4 - U g ^ 2
      convert hnorm using 1 <;>
        simp only [x, X, map_sub] <;> ring
    have hTpoint (g : G) :
        ‖ι (g (coeff 2 - coeff 3))‖ ^ 2 =
          4 - T g ^ 2 := by
      rcases hgeometry g with ⟨_hxX, hzZ, _hcross, _hUeq, hTeq⟩
      have hstarZ : star (Z g) = z g := by
        rw [hZstar g, star_star]
      have hnorm :
          Complex.normSq (z g - Z g) = 4 - T g ^ 2 := by
        have hcast :
            ((Complex.normSq (z g - Z g) : ℝ) : ℂ) =
              ((4 - T g ^ 2 : ℝ) : ℂ) := by
          calc
            ((Complex.normSq (z g - Z g) : ℝ) : ℂ) =
                star (z g - Z g) * (z g - Z g) :=
              Complex.normSq_eq_conj_mul_self
            _ = (Z g - z g) * (z g - Z g) := by
              rw [star_sub, ← hZstar g, hstarZ]
            _ = 4 * (z g * Z g) - (z g + Z g) ^ 2 := by ring
            _ = ((4 - T g ^ 2 : ℝ) : ℂ) := by
              rw [hzZ, hTeq]
              push_cast
              ring
        exact_mod_cast hcast
      rw [← Complex.normSq_eq_norm_sq]
      rw [← hφ_apply]
      change Complex.normSq
        ((φ g) (coeff 2 - coeff 3)) = 4 - T g ^ 2
      convert hnorm using 1 <;>
        simp only [z, Z, map_sub] <;> ring
    have hUsq : ∑ g : G, U g ^ 2 = 2 * Fintype.card G := by
      have hm := hc
      rw [hc2] at hm
      dsimp only [moment, G] at hm
      simp_rw [hUpoint] at hm
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      nlinarith
    have hTsq : ∑ g : G, T g ^ 2 = 2 * Fintype.card G := by
      have hm := hd
      rw [hd2] at hm
      dsimp only [moment, G] at hm
      simp_rw [hTpoint] at hm
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      nlinarith
    have hpower (g : G) :
        A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
            20 - (U g + T g) ^ 2 ∧
          A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
            111 + 11 * (U g * T g) ^ 2 - 38 * (U g * T g) +
              20 * (2 - U g * T g) * U g ^ 2 := by
      rcases hgeometry g with ⟨hxX, hzZ, hcross, hUeq, hTeq⟩
      have hp :=
        SmallFiveInjectiveAlgebra.four_root_pattern_power_identities
          (y g) (x g) (X g) (z g) (Z g)
            (hy5 g) (hysum g) hxX hzZ
      dsimp only at hp
      have hrewrite :=
        SmallFiveInjectiveAlgebra.four_root_fourth_rewrite
          (x g) (X g) (z g) (Z g) hxX hzZ hcross
      rw [hrewrite] at hp
      have hsum :
          x g + X g + z g + Z g =
            (((U g + T g : ℝ) : ℂ)) := by
        rw [show x g + X g + z g + Z g =
          (x g + X g) + (z g + Z g) by ring, hUeq, hTeq]
        norm_num
      have hp' :
          A₁c g ^ 2 + A₂c g ^ 2 + A₃c g ^ 2 + A₄c g ^ 2 =
              20 - (x g + X g + z g + Z g) ^ 2 ∧
            A₁c g ^ 4 + A₂c g ^ 4 + A₃c g ^ 4 + A₄c g ^ 4 =
              111 + 11 * ((x g + X g) * (z g + Z g)) ^ 2 -
                38 * ((x g + X g) * (z g + Z g)) +
                  20 * (2 - (x g + X g) * (z g + Z g)) *
                    (x g + X g) ^ 2 := by
        convert hp using 1 <;>
          dsimp only [A₁c, A₂c, A₃c, A₄c] <;> ring
      rw [hA₁eq g, hA₂eq g, hA₃eq g, hA₄eq g,
        hsum, hUeq, hTeq] at hp'
      exact_mod_cast hp'
    exact
      SmallFiveInjectiveAverage.four_root_average_contradiction
        U T A₁ A₂ A₃ A₄ hrel hUsq hTsq
        (fun g => (hpower g).1) (fun g => (hpower g).2)
        hA₁bound hA₂bound hA₃bound hA₄bound
  have hfour_root_swap_contra (ha1 : a = 1) (hb1 : b = 1)
      (hc2 : c = 2) (hd2 : d = 2) (he1 : e = 1)
      (hq2 : q = 2) : False := by
    let U : G → ℝ := fun g => (z g + Z g).re
    let T : G → ℝ := fun g => (X g + x g).re
    have hgeometry (g : G) :
        z g * Z g = 1 ∧ X g * x g = 1 ∧
          z g * X g + Z g * x g = 1 ∧
          z g + Z g = ((U g : ℝ) : ℂ) ∧
          X g + x g = ((T g : ℝ) : ℂ) := by
      have hz : Complex.normSq (z g) = 1 := by
        change Complex.normSq ((φ g) (coeff 2 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hrb hb1) g
      have hx : Complex.normSq (x g) = 1 := by
        change Complex.normSq ((φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply]
        exact hunit (hra ha1) g
      have hzZ : z g * Z g = 1 := by
        rw [hZstar g, mul_comm]
        change (starRingEnd ℂ) (z g) * z g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hz]
        norm_num
      have hXx : X g * x g = 1 := by
        rw [hXstar g]
        change (starRingEnd ℂ) (x g) * x g = 1
        rw [← Complex.normSq_eq_conj_mul_self, hx]
        norm_num
      have henorm : Complex.normSq (z g - x g) = 1 := by
        change Complex.normSq
          ((φ g) (coeff 2 - coeff 0) -
            (φ g) (coeff 1 - coeff 0)) = 1
        rw [hφ_apply, hφ_apply]
        convert hunit (hreverse (hre he1)) g using 1 <;>
          simp only [map_sub] <;> ring
      have hconj :
          star (z g - x g) = Z g - X g := by
        rw [star_sub, ← hZstar g, ← hXstar g]
      have hmul : (Z g - X g) * (z g - x g) = 1 := by
        rw [← hconj]
        change (starRingEnd ℂ) (z g - x g) * (z g - x g) = 1
        rw [← Complex.normSq_eq_conj_mul_self, henorm]
        norm_num
      have hcross : z g * X g + Z g * x g = 1 := by
        linear_combination -hmul + hzZ + hXx
      have hUeq : z g + Z g = ((U g : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · dsimp only [U]
          rw [hZstar g]
          simp only [Complex.add_im, Complex.ofReal_im,
            Complex.star_def, Complex.conj_im]
          ring
      have hTeq : X g + x g = ((T g : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · dsimp only [T]
          rw [hXstar g]
          simp only [Complex.add_im, Complex.ofReal_im,
            Complex.star_def, Complex.conj_im]
          ring
      exact ⟨hzZ, hXx, hcross, hUeq, hTeq⟩
    have hrel (g : G) :
        U g ^ 2 + T g ^ 2 - U g * T g = 3 := by
      rcases hgeometry g with ⟨hzZ, hXx, hcross, hUeq, hTeq⟩
      have hr :=
        SmallFiveInjectiveAlgebra.four_root_trace_relation
          (z g) (Z g) (X g) (x g) hzZ hXx hcross
      rw [hUeq, hTeq] at hr
      exact_mod_cast hr
    have hUpoint (g : G) :
        ‖ι (g (coeff 2 - coeff 3))‖ ^ 2 =
          4 - U g ^ 2 := by
      rcases hgeometry g with ⟨hzZ, _hXx, _hcross, hUeq, _hTeq⟩
      have hstarZ : star (Z g) = z g := by
        rw [hZstar g, star_star]
      have hnorm :
          Complex.normSq (z g - Z g) = 4 - U g ^ 2 := by
        have hcast :
            ((Complex.normSq (z g - Z g) : ℝ) : ℂ) =
              ((4 - U g ^ 2 : ℝ) : ℂ) := by
          calc
            ((Complex.normSq (z g - Z g) : ℝ) : ℂ) =
                star (z g - Z g) * (z g - Z g) :=
              Complex.normSq_eq_conj_mul_self
            _ = (Z g - z g) * (z g - Z g) := by
              rw [star_sub, ← hZstar g, hstarZ]
            _ = 4 * (z g * Z g) - (z g + Z g) ^ 2 := by ring
            _ = ((4 - U g ^ 2 : ℝ) : ℂ) := by
              rw [hzZ, hUeq]
              push_cast
              ring
        exact_mod_cast hcast
      rw [← Complex.normSq_eq_norm_sq, ← hφ_apply]
      change Complex.normSq
        ((φ g) (coeff 2 - coeff 3)) = 4 - U g ^ 2
      convert hnorm using 1 <;>
        simp only [z, Z, map_sub] <;> ring
    have hTpoint (g : G) :
        ‖ι (g (coeff 1 - coeff 4))‖ ^ 2 =
          4 - T g ^ 2 := by
      rcases hgeometry g with ⟨_hzZ, hXx, _hcross, _hUeq, hTeq⟩
      have hstarX : star (X g) = x g := by
        rw [hXstar g, star_star]
      have hnorm :
          Complex.normSq (X g - x g) = 4 - T g ^ 2 := by
        have hcast :
            ((Complex.normSq (X g - x g) : ℝ) : ℂ) =
              ((4 - T g ^ 2 : ℝ) : ℂ) := by
          calc
            ((Complex.normSq (X g - x g) : ℝ) : ℂ) =
                star (X g - x g) * (X g - x g) :=
              Complex.normSq_eq_conj_mul_self
            _ = (x g - X g) * (X g - x g) := by
              rw [star_sub, hstarX, ← hXstar g]
            _ = 4 * (X g * x g) - (X g + x g) ^ 2 := by ring
            _ = ((4 - T g ^ 2 : ℝ) : ℂ) := by
              rw [hXx, hTeq]
              push_cast
              ring
        exact_mod_cast hcast
      rw [← Complex.normSq_eq_norm_sq, ← hφ_apply]
      change Complex.normSq
        ((φ g) (coeff 1 - coeff 4)) = 4 - T g ^ 2
      have heq :
          Complex.normSq (x g - X g) =
            Complex.normSq (X g - x g) := by
        rw [show x g - X g = -(X g - x g) by ring,
          Complex.normSq_neg]
      calc
        Complex.normSq ((φ g) (coeff 1 - coeff 4)) =
            Complex.normSq (x g - X g) := by
              congr 1
              simp only [x, X, map_sub]
              ring
        _ = Complex.normSq (X g - x g) := heq
        _ = 4 - T g ^ 2 := hnorm
    have hUsq : ∑ g : G, U g ^ 2 = 2 * Fintype.card G := by
      have hm := hd
      rw [hd2] at hm
      dsimp only [moment, G] at hm
      simp_rw [hUpoint] at hm
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      nlinarith
    have hTsq : ∑ g : G, T g ^ 2 = 2 * Fintype.card G := by
      have hm := hc
      rw [hc2] at hm
      dsimp only [moment, G] at hm
      simp_rw [hTpoint] at hm
      simp only [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hm
      have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp [hcard] at hm
      norm_num at hm
      nlinarith
    have hpower (g : G) :
        A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
            20 - (U g + T g) ^ 2 ∧
          A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
            111 + 11 * (U g * T g) ^ 2 - 38 * (U g * T g) +
              20 * (2 - U g * T g) * U g ^ 2 := by
      rcases hgeometry g with ⟨hzZ, hXx, hcross, hUeq, hTeq⟩
      have hp :=
        SmallFiveInjectiveAlgebra.four_root_pattern_power_identities
          (y g) (z g) (Z g) (X g) (x g)
            (hy5 g) (hysum g) hzZ hXx
      dsimp only at hp
      have hrewrite :=
        SmallFiveInjectiveAlgebra.four_root_fourth_rewrite
          (z g) (Z g) (X g) (x g) hzZ hXx hcross
      rw [hrewrite] at hp
      have hsum :
          z g + Z g + X g + x g =
            (((U g + T g : ℝ) : ℂ)) := by
        rw [show z g + Z g + X g + x g =
          (z g + Z g) + (X g + x g) by ring, hUeq, hTeq]
        norm_num
      have hp' :
          A₃c g ^ 2 + A₁c g ^ 2 + A₄c g ^ 2 + A₂c g ^ 2 =
              20 - (z g + Z g + X g + x g) ^ 2 ∧
            A₃c g ^ 4 + A₁c g ^ 4 + A₄c g ^ 4 + A₂c g ^ 4 =
              111 + 11 * ((z g + Z g) * (X g + x g)) ^ 2 -
                38 * ((z g + Z g) * (X g + x g)) +
                  20 * (2 - (z g + Z g) * (X g + x g)) *
                    (z g + Z g) ^ 2 := by
        convert hp using 1 <;>
          dsimp only [A₁c, A₂c, A₃c, A₄c] <;> ring
      rw [hA₁eq g, hA₂eq g, hA₃eq g, hA₄eq g,
        hsum, hUeq, hTeq] at hp'
      have hpR :
          A₃ g ^ 2 + A₁ g ^ 2 + A₄ g ^ 2 + A₂ g ^ 2 =
              20 - (U g + T g) ^ 2 ∧
            A₃ g ^ 4 + A₁ g ^ 4 + A₄ g ^ 4 + A₂ g ^ 4 =
              111 + 11 * (U g * T g) ^ 2 - 38 * (U g * T g) +
                20 * (2 - U g * T g) * U g ^ 2 := by
        exact_mod_cast hp'
      constructor
      · linear_combination hpR.1
      · linear_combination hpR.2
    exact
      SmallFiveInjectiveAverage.four_root_average_contradiction
        U T A₁ A₂ A₃ A₄ hrel hUsq hTsq
        (fun g => (hpower g).1) (fun g => (hpower g).2)
        hA₁bound hA₂bound hA₃bound hA₄bound
  rcases hshape with ⟨he2, hother⟩ | ⟨hq2, hother⟩
  · rcases hother with ha2 | hb2 | hc2 | hd2 | hq2
    · exact hleft_contra (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · exact hright_contra (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · by_cases hd2 : 2 ≤ d
      · exact hfour_root_contra (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · have hforce := hforced_c (by omega) (by omega) (by omega) (by omega)
        rw [hc, he] at hforce
        have hc4 : c = 4 := by exact_mod_cast hforce.1
        have he3 : e = 3 := by exact_mod_cast hforce.2
        omega
    · by_cases hc2 : 2 ≤ c
      · exact hfour_root_contra (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · have hforce := hforced_d (by omega) (by omega) (by omega) (by omega)
        rw [hd, he] at hforce
        have hd4 : d = 4 := by exact_mod_cast hforce.1
        have he3 : e = 3 := by exact_mod_cast hforce.2
        omega
    · have hforce := hforced_cross_sum
        (by omega) (by omega) (by omega) (by omega)
      rw [he, hq] at hforce
      have heq7 : e + q = 7 := by exact_mod_cast hforce
      omega
  · rcases hother with ha2 | hb2 | hc2 | hd2 | he2
    · exact hright_swap_contra (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · exact hleft_swap_contra (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    · by_cases hd2 : 2 ≤ d
      · exact hfour_root_swap_contra (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · have hforce := hforced_c_q
          (by omega) (by omega) (by omega) (by omega)
        rw [hc, hq] at hforce
        have hc4 : c = 4 := by exact_mod_cast hforce.1
        have hq3 : q = 3 := by exact_mod_cast hforce.2
        omega
    · by_cases hc2 : 2 ≤ c
      · exact hfour_root_swap_contra (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · have hforce := hforced_d_q
          (by omega) (by omega) (by omega) (by omega)
        rw [hd, hq] at hforce
        have hd4 : d = 4 := by exact_mod_cast hforce.1
        have hq3 : q = 3 := by exact_mod_cast hforce.2
        omega
    · have hforce := hforced_cross_sum
        (by omega) (by omega) (by omega) (by omega)
      rw [he, hq] at hforce
      have heq7 : e + q = 7 := by exact_mod_cast hforce
      omega

end Submission.SmallFiveInjectiveComplete
