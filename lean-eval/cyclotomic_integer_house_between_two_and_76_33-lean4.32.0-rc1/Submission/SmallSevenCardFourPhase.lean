import Submission.SmallSevenFull
import Submission.PolynomialCases

namespace Submission.SmallSevenCardFourPhase

open scoped ZMod

set_option maxHeartbeats 1000000

local instance : NeZero 7 := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private lemma standardSevenRoot_power_add_star_re (k : ℕ) :
    let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
    (η ^ k + star (η ^ k)).re =
      2 * Real.cos (2 * Real.pi * k / 7) := by
  dsimp only
  have hpow :
      Complex.exp (2 * Real.pi * Complex.I / 7) ^ k =
        Complex.exp ((((2 * Real.pi * k / 7 : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow]
  have hadd := congrArg Complex.re
    (Complex.add_conj
      (Complex.exp ((((2 * Real.pi * k / 7 : ℝ) : ℂ)) * Complex.I)))
  simp only [Complex.ofReal_re] at hadd
  change (Complex.exp ((((2 * Real.pi * k / 7 : ℝ) : ℂ)) * Complex.I) +
      (starRingEnd ℂ)
        (Complex.exp ((((2 * Real.pi * k / 7 : ℝ) : ℂ)) * Complex.I))).re = _
  rw [hadd, Complex.exp_ofReal_mul_I_re]

private lemma zmodChar_eq_targetSeven {ω : ℂ}
    (hω : IsPrimitiveRoot ω 7) (a k : ℕ) (hk : k < 7)
    (haω : Complex.exp (2 * Real.pi * Complex.I / 7) ^ a = ω)
    (r q : ZMod 7)
    (htarget : (a : ZMod 7) * (-(r * q)) = (k : ZMod 7)) :
    AddChar.zmodChar 7 hω.pow_eq_one (-(r * q)) =
      Complex.exp (2 * Real.pi * Complex.I / 7) ^ k := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hη : IsPrimitiveRoot η 7 :=
    Complex.isPrimitiveRoot_exp 7 (by norm_num)
  let χ : AddChar (ZMod 7) ℂ := AddChar.zmodChar 7 hω.pow_eq_one
  let ψ : AddChar (ZMod 7) ℂ := AddChar.zmodChar 7 hη.pow_eq_one
  let e : ZMod 7 := -(r * q)
  have hchar : χ e = ψ ((a : ZMod 7) * e) := by
    dsimp only [χ, ψ]
    rw [AddChar.zmodChar_apply, AddChar.zmodChar_apply, ← haω, ← pow_mul]
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hη
    push_cast
    rw [ZMod.natCast_zmod_val e]
    exact (ZMod.natCast_zmod_val ((a : ZMod 7) * e)).symm
  have hψk : ψ (k : ZMod 7) = η ^ k := by
    dsimp only [ψ]
    rw [AddChar.zmodChar_apply, ZMod.val_natCast_of_lt hk]
  have hu : χ e = η ^ k := by
    calc
      χ e = ψ ((a : ZMod 7) * e) := hchar
      _ = ψ (k : ZMod 7) := congrArg ψ htarget
      _ = η ^ k := hψk
  exact hu

private lemma zmodChar_pair_re_of_targetSeven {ω : ℂ}
    (hω : IsPrimitiveRoot ω 7) (a k : ℕ) (hk : k < 7)
    (haω : Complex.exp (2 * Real.pi * Complex.I / 7) ^ a = ω)
    (r q : ZMod 7)
    (htarget : (a : ZMod 7) * (-(r * q)) = (k : ZMod 7)) :
    (AddChar.zmodChar 7 hω.pow_eq_one (-(r * q)) +
        star (AddChar.zmodChar 7 hω.pow_eq_one (-(r * q)))).re =
      2 * Real.cos (2 * Real.pi * k / 7) := by
  have hu :=
    zmodChar_eq_targetSeven hω a k hk haω r q htarget
  let χ : AddChar (ZMod 7) ℂ := AddChar.zmodChar 7 hω.pow_eq_one
  let e : ZMod 7 := -(r * q)
  change (χ e + star (χ e)).re = _
  rw [hu]
  exact standardSevenRoot_power_add_star_re k

private lemma exists_three_two_target (a r : ZMod 7)
    (ha : a ≠ 0) (hr : r ≠ 0) :
    ∃ q : ZMod 7, q ≠ 0 ∧
      a * (-(r * q)) = 3 ∧
      a * (-((r + r + r) * q)) = 2 := by
  revert a r
  decide

private lemma exists_one_three_target (a r : ZMod 7)
    (ha : a ≠ 0) (hr : r ≠ 0) :
    ∃ q : ZMod 7, q ≠ 0 ∧
      a * (-(r * q)) = 1 ∧
      a * (-((r + r + r) * q)) = 3 := by
  revert a r
  decide

private lemma sum_two_pair_sq_three_general
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0) :
    ∑ q : ZMod 7,
        (PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) w q) ^ 2 =
      14 * (Complex.normSq z + Complex.normSq w) := by
  let s : ZMod 7 := r + r + r
  have hs : s = r + r + r := rfl
  have hmul (k : ZMod 7) (hk : k ≠ 0) : k * r ≠ 0 :=
    mul_ne_zero hk hr0
  have h2r : r + r ≠ 0 := by
    intro h
    exact hmul 2 (by decide) (by linear_combination h)
  have hs0 : s ≠ 0 := by
    intro h
    exact hmul 3 (by decide) (by rw [hs] at h; linear_combination h)
  have h2s : s + s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hs0
      (by linear_combination h)
  have hplus : r + s ≠ 0 := by
    intro h
    exact hmul 4 (by decide) (by rw [hs] at h; linear_combination h)
  have hminus : r - s ≠ 0 := by
    intro h
    apply h2r
    rw [hs] at h
    linear_combination -h
  change (∑ q : ZMod 7,
    (PhaseFour.pair hω r z q + PhaseFour.pair hω s w q) ^ 2) = _
  simp_rw [show ∀ q : ZMod 7,
      (PhaseFour.pair hω r z q + PhaseFour.pair hω s w q) ^ 2 =
        PhaseFour.pair hω r z q ^ 2 +
          2 * (PhaseFour.pair hω r z q *
            PhaseFour.pair hω s w q) +
          PhaseFour.pair hω s w q ^ 2 by
            intro q
            ring]
  simp only [Finset.sum_add_distrib]
  rw [← Finset.mul_sum,
    PhaseFour.sum_pair_sq_general hω r z h2r,
    PhaseFour.sum_pair_mul_pair hω r s z w hplus hminus,
    PhaseFour.sum_pair_sq_general hω s w h2s]
  norm_num
  ring

private lemma second_moment_nonzero_lt
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    14 * (Complex.normSq z + Complex.normSq w) -
        4 * (z.re + w.re) ^ 2 <
      6 * ((76 : ℝ) / 33) ^ 2 := by
  let F : ZMod 7 → ℂ := fun q =>
    PhaseFour.pair hω r z q +
      PhaseFour.pair hω (r + r + r) w q
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hEcard : E.card = 6 := by simp [E]
  have hFreal (q : ZMod 7) : star (F q) = F q := by
    simp only [F, star_add, PhaseFour.star_pair]
  have hFnorm (q : ZMod 7) : ‖F q‖ = |(F q).re| := by
    have hreal : F q = (((F q).re : ℝ) : ℂ) := by
      exact (Complex.conj_eq_iff_re.mp (hFreal q)).symm
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hpoint (q : ZMod 7) (hq : q ∈ E) :
      (F q).re ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hnorm := hupper q hq0
    change ‖F q‖ < (76 : ℝ) / 33 at hnorm
    rw [hFnorm] at hnorm
    have hH : (0 : ℝ) < 76 / 33 := by norm_num
    have hsquare :=
      (sq_lt_sq₀ (abs_nonneg (F q).re) hH.le).mpr hnorm
    simpa only [sq_abs] using hsquare
  have hsum_lt :
      (∑ q ∈ E, (F q).re ^ 2) <
        6 * ((76 : ℝ) / 33) ^ 2 := by
    calc
      (∑ q ∈ E, (F q).re ^ 2) <
          ∑ _q ∈ E, ((76 : ℝ) / 33) ^ 2 := by
            apply Finset.sum_lt_sum_of_nonempty
            · refine ⟨1, ?_⟩
              simp [E]
            · exact hpoint
      _ = 6 * ((76 : ℝ) / 33) ^ 2 := by simp [hEcard]
  have hsum_all :
      ∑ q : ZMod 7, (F q).re ^ 2 =
        14 * (Complex.normSq z + Complex.normSq w) := by
    have h :=
      congrArg Complex.re
        (sum_two_pair_sq_three_general hω r z w hr0)
    rw [Complex.re_sum] at h
    norm_num at h
    change (∑ q : ZMod 7, (F q ^ 2).re) =
      14 * (Complex.normSq z + Complex.normSq w) at h
    have him : ∀ q : ZMod 7, (F q).im = 0 := by
      intro q
      have him' := congrArg Complex.im (hFreal q)
      simp only [Complex.star_def, Complex.conj_im] at him'
      linarith
    calc
      ∑ q : ZMod 7, (F q).re ^ 2 =
          ∑ q : ZMod 7, (F q ^ 2).re := by
            apply Finset.sum_congr rfl
            intro q _
            simp only [pow_two, Complex.mul_re, him q, mul_zero, sub_zero]
      _ = 14 * (Complex.normSq z + Complex.normSq w) := h
  have hFzero : (F 0).re = 2 * (z.re + w.re) := by
    simp [F, PhaseFour.pair, PhaseFour.phase]
    ring
  have hsplit :
      ∑ q : ZMod 7, (F q).re ^ 2 =
        (F 0).re ^ 2 + ∑ q ∈ E, (F q).re ^ 2 := by
    have h := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => (F q).re ^ 2) (Finset.mem_univ (0 : ZMod 7))
    change (∑ q ∈ E, (F q).re ^ 2) + (F 0).re ^ 2 =
      ∑ q : ZMod 7, (F q).re ^ 2 at h
    linarith
  rw [hsum_all, hFzero] at hsplit
  nlinarith

private lemma exists_three_two_average
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    ∃ q : ZMod 7, q ≠ 0 ∧
      |2 * Real.cos (6 * Real.pi / 7) * z.re +
          2 * Real.cos (4 * Real.pi / 7) * w.re| <
        (76 : ℝ) / 33 := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hη : IsPrimitiveRoot η 7 :=
    Complex.isPrimitiveRoot_exp 7 (by norm_num)
  obtain ⟨a, ha_lt, haω⟩ := hη.eq_pow_of_pow_eq_one hω.pow_eq_one
  have ha0 : (a : ZMod 7) ≠ 0 := by
    intro ha
    have hpows : η ^ a = η ^ 0 :=
      PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hη a 0
        (by simpa using ha)
    apply hω.ne_one (by norm_num : 1 < 7)
    rw [← haω, hpows, pow_zero]
  obtain ⟨q, hq0, hrTarget, hsTarget⟩ :=
    exists_three_two_target (a : ZMod 7) r ha0 hr0
  refine ⟨q, hq0, ?_⟩
  have havg :=
    PhaseFour.averaged_two_pair_re_lt hω r (r + r + r) z w
      q hq0 hupper
  have hstar_re (u : ℂ) : (star u).re = u.re := by
    change ((starRingEnd ℂ) u).re = u.re
    exact Complex.conj_re u
  have hrpair :
      (PhaseFour.pair hω r z q +
          PhaseFour.pair hω r z (-q)).re =
        4 * Real.cos (6 * Real.pi / 7) * z.re := by
    rw [PhaseFour.pair_add_neg_re,
      zmodChar_pair_re_of_targetSeven hω a 3 (by norm_num) haω
        r q hrTarget]
    simp only [Complex.add_re, hstar_re]
    ring
  have hspair :
      (PhaseFour.pair hω (r + r + r) w q +
          PhaseFour.pair hω (r + r + r) w (-q)).re =
        4 * Real.cos (4 * Real.pi / 7) * w.re := by
    rw [PhaseFour.pair_add_neg_re,
      zmodChar_pair_re_of_targetSeven hω a 2 (by norm_num) haω
        (r + r + r) q hsTarget]
    simp only [Complex.add_re, hstar_re]
    ring
  convert havg using 1
  rw [show
      (PhaseFour.pair hω r z q +
            PhaseFour.pair hω (r + r + r) w q) +
          (PhaseFour.pair hω r z (-q) +
            PhaseFour.pair hω (r + r + r) w (-q)) =
        (PhaseFour.pair hω r z q +
            PhaseFour.pair hω r z (-q)) +
          (PhaseFour.pair hω (r + r + r) w q +
            PhaseFour.pair hω (r + r + r) w (-q)) by ring,
    Complex.add_re, hrpair, hspair]
  ring

private lemma eight_hundred_ninety_nine_thousandths_lt_cos_pi_div_seven :
    (899 : ℝ) / 1000 < Real.cos (Real.pi / 7) := by
  have hx_ne : (Real.pi / 7 : ℝ) ≠ 0 := by positivity
  have hcos := Real.one_sub_sq_div_two_lt_cos hx_ne
  have hpi := Real.pi_lt_d4
  have hpi' : Real.pi < (3927 : ℝ) / 1250 := by
    norm_num at hpi ⊢
    exact hpi
  have hsq : Real.pi ^ 2 < ((3927 : ℝ) / 1250) ^ 2 := by
    have hprod :
        0 < ((3927 : ℝ) / 1250 - Real.pi) *
          ((3927 : ℝ) / 1250 + Real.pi) :=
      mul_pos (sub_pos.mpr hpi') (by positivity)
    nlinarith
  nlinarith

private lemma cos_six_pi_div_seven_lt :
    Real.cos (6 * Real.pi / 7) < -(899 : ℝ) / 1000 := by
  rw [show 6 * Real.pi / 7 = Real.pi - Real.pi / 7 by ring,
    Real.cos_pi_sub]
  linarith [eight_hundred_ninety_nine_thousandths_lt_cos_pi_div_seven]

private lemma two_hundred_twenty_one_thousandths_lt_sin_pi_div_fourteen :
    (221 : ℝ) / 1000 < Real.sin (Real.pi / 14) := by
  let x : ℝ := Real.pi / 14
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < (9 : ℝ) / 40 := by
    dsimp only [x]
    nlinarith [Real.pi_lt_d2]
  have hsin := Real.sin_gt_sub_cube hx_pos
  have hx_lower : (6283 : ℝ) / 28000 < x := by
    dsimp only [x]
    nlinarith [Real.pi_gt_d4]
  have hfactor :
      0 < ((9 : ℝ) / 40 - x) *
        (((9 : ℝ) / 40) ^ 2 + (9 : ℝ) / 40 * x + x ^ 2) := by
    apply mul_pos (sub_pos.mpr hx_lt)
    positivity
  have hcube : x ^ 3 < ((9 : ℝ) / 40) ^ 3 := by
    nlinarith
  dsimp only [x] at hsin ⊢
  dsimp only [x] at hx_lower hcube
  nlinarith

private lemma cos_four_pi_div_seven_lt :
    Real.cos (4 * Real.pi / 7) < -(221 : ℝ) / 1000 := by
  rw [show 4 * Real.pi / 7 = Real.pi / 2 + Real.pi / 14 by ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num
  linarith [two_hundred_twenty_one_thousandths_lt_sin_pi_div_fourteen]

private lemma neg_one_fourth_lt_cos_four_pi_div_seven :
    -(1 : ℝ) / 4 < Real.cos (4 * Real.pi / 7) := by
  have hx : Real.pi / 14 < (1 : ℝ) / 4 := by
    nlinarith [Real.pi_lt_d2]
  have hsin : Real.sin (Real.pi / 14) < Real.pi / 14 :=
    Real.sin_lt (by positivity)
  rw [show 4 * Real.pi / 7 = Real.pi / 2 + Real.pi / 14 by ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num
  linarith

private lemma cos_two_pi_div_seven_lt_five_eighths :
    Real.cos (2 * Real.pi / 7) < (5 : ℝ) / 8 := by
  let c : ℝ := Real.cos (2 * Real.pi / 7)
  have hc_lower : (29 : ℝ) / 50 < c := by
    simpa only [c] using
      SmallSevenFull.twenty_nine_fiftieths_lt_cos_two_pi_div_seven
  have htarget := PolynomialCases.cosine_target_polynomial
  dsimp only at htarget
  have hpoly : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    dsimp only [c]
    nlinarith [htarget]
  by_contra hc
  push Not at hc
  let b : ℝ :=
    8 * (c ^ 2 + c * ((5 : ℝ) / 8) + ((5 : ℝ) / 8) ^ 2) +
      4 * (c + (5 : ℝ) / 8) - 4
  have hb : 0 < b := by
    dsimp only [b]
    nlinarith [sq_nonneg c]
  have hprod : 0 ≤ (c - (5 : ℝ) / 8) * b :=
    mul_nonneg (sub_nonneg.mpr hc) hb.le
  have hfactor :
      8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 =
        (8 * ((5 : ℝ) / 8) ^ 3 +
            4 * ((5 : ℝ) / 8) ^ 2 -
            4 * ((5 : ℝ) / 8) - 1) +
          (c - (5 : ℝ) / 8) * b := by
    dsimp only [b]
    ring
  rw [hpoly] at hfactor
  norm_num at hfactor
  nlinarith

private lemma three_fourths_lt_sin_two_pi_div_seven :
    (3 : ℝ) / 4 < Real.sin (2 * Real.pi / 7) := by
  let θ : ℝ := 2 * Real.pi / 7
  let c : ℝ := Real.cos θ
  let s : ℝ := Real.sin θ
  have hc_lower : (29 : ℝ) / 50 < c := by
    simpa only [θ, c] using
      SmallSevenFull.twenty_nine_fiftieths_lt_cos_two_pi_div_seven
  have hc_upper : c < (5 : ℝ) / 8 := by
    simpa only [θ, c] using cos_two_pi_div_seven_lt_five_eighths
  have hc_sq : c ^ 2 < ((5 : ℝ) / 8) ^ 2 := by
    nlinarith [sq_nonneg (c - (5 : ℝ) / 8)]
  have hθpos : 0 < θ := by
    dsimp only [θ]
    positivity
  have hθpi : θ < Real.pi := by
    dsimp only [θ]
    nlinarith [Real.pi_pos]
  have hspos : 0 < s := by
    dsimp only [s]
    exact Real.sin_pos_of_pos_of_lt_pi hθpos hθpi
  have htrig : s ^ 2 + c ^ 2 = 1 := by
    dsimp only [s, c]
    exact Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma pair_re_of_targetSeven {ω : ℂ}
    (hω : IsPrimitiveRoot ω 7) (a k : ℕ) (hk : k < 7)
    (haω : Complex.exp (2 * Real.pi * Complex.I / 7) ^ a = ω)
    (r q : ZMod 7)
    (htarget : (a : ZMod 7) * (-(r * q)) = (k : ZMod 7))
    (z : ℂ) :
    (PhaseFour.pair hω r z q).re =
      2 * Real.cos (2 * Real.pi * k / 7) * z.re -
        2 * Real.sin (2 * Real.pi * k / 7) * z.im := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hu :
      AddChar.zmodChar 7 hω.pow_eq_one (-(r * q)) = η ^ k :=
    zmodChar_eq_targetSeven hω a k hk haω r q htarget
  have hphase :
      PhaseFour.phase hω r z q = η ^ k * z := by
    dsimp only [PhaseFour.phase]
    rw [hu]
  rw [PhaseFour.pair, ← PhaseFour.star_phase, hphase, star_mul]
  have hη :
      η ^ k =
        Complex.exp ((((2 * Real.pi * k / 7 : ℝ) : ℂ)) * Complex.I) := by
    dsimp only [η]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hη, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma real_sq_eq_normSq_of_star_eq
    {z : ℂ} (hzstar : star z = z) :
    z.re ^ 2 = Complex.normSq z := by
  have him := congrArg Complex.im hzstar
  simp only [Complex.star_def, Complex.conj_im] at him
  rw [Complex.normSq_apply]
  nlinarith

private lemma unit_alignment_gt
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33)
    (hzstar : star z = z) (hzunit : Complex.normSq z = 1)
    (hwlarge : (13 : ℝ) / 5 ≤ Complex.normSq w) :
    (23 : ℝ) / 20 < z.re * w.re := by
  have hsecond :=
    second_moment_nonzero_lt hω r z w hr0 hupper
  have hzsq : z.re ^ 2 = 1 := by
    rw [real_sq_eq_normSq_of_star_eq hzstar, hzunit]
  have hwre_sq : w.re ^ 2 ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg w.im]
  let x : ℝ := z.re * w.re
  have hxsq : x ^ 2 = w.re ^ 2 := by
    dsimp only [x]
    rw [mul_pow, hzsq, one_mul]
  by_contra hx
  push Not at hx
  by_cases hxneg : x < -1
  · have hsum_sq : (z.re + w.re) ^ 2 < Complex.normSq w := by
      have hrewrite :
          (z.re + w.re) ^ 2 = (1 + x) ^ 2 := by
        dsimp only [x]
        nlinarith
      rw [hrewrite]
      rw [← hxsq] at hwre_sq
      nlinarith
    nlinarith
  · push Not at hxneg
    have hsum_sq : (z.re + w.re) ^ 2 ≤ ((43 : ℝ) / 20) ^ 2 := by
      have hrewrite :
          (z.re + w.re) ^ 2 = (1 + x) ^ 2 := by
        dsimp only [x]
        nlinarith
      rw [hrewrite]
      nlinarith
    nlinarith

theorem normSq_right_lt_of_left_unit
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hzstar : star z = z) (hzunit : Complex.normSq z = 1)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq w < (13 : ℝ) / 5 := by
  by_contra hw
  push Not at hw
  have halign :=
    unit_alignment_gt hω r z w hr0 hupper hzstar hzunit hw
  obtain ⟨q, hq0, havg⟩ :=
    exists_three_two_average hω r z w hr0 hupper
  have hzsq : z.re ^ 2 = 1 := by
    rw [real_sq_eq_normSq_of_star_eq hzstar, hzunit]
  let x : ℝ := z.re * w.re
  have hwre : w.re = z.re * x := by
    calc
      w.re = 1 * w.re := by ring
      _ = z.re ^ 2 * w.re := by rw [hzsq]
      _ = z.re * x := by dsimp only [x]; ring
  let c₃ : ℝ := Real.cos (6 * Real.pi / 7)
  let c₂ : ℝ := Real.cos (4 * Real.pi / 7)
  have hc₃ : c₃ < -(899 : ℝ) / 1000 := cos_six_pi_div_seven_lt
  have hc₂ : c₂ < -(221 : ℝ) / 1000 := cos_four_pi_div_seven_lt
  have hc₂x :
      c₂ * x < (-(221 : ℝ) / 1000) * ((23 : ℝ) / 20) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hc₂ (by
      dsimp only [x]
      linarith)) (mul_le_mul_of_nonpos_left halign.le (by norm_num))
  have hnegative :
      c₃ + c₂ * x <
        -(899 : ℝ) / 1000 +
          (-(221 : ℝ) / 1000) * ((23 : ℝ) / 20) := by
    linarith
  have hsq_large :
      ((76 : ℝ) / 33) ^ 2 <
        (2 * c₃ * z.re + 2 * c₂ * w.re) ^ 2 := by
    rw [hwre]
    have hfactor :
        2 * c₃ * z.re + 2 * c₂ * (z.re * x) =
          2 * z.re * (c₃ + c₂ * x) := by ring
    rw [hfactor]
    rw [show (2 * z.re * (c₃ + c₂ * x)) ^ 2 =
      4 * z.re ^ 2 * (c₃ + c₂ * x) ^ 2 by ring, hzsq]
    nlinarith
  have hsq_small :
      (2 * c₃ * z.re + 2 * c₂ * w.re) ^ 2 <
        ((76 : ℝ) / 33) ^ 2 := by
    have hH : (0 : ℝ) < 76 / 33 := by norm_num
    have hsquare :=
      (sq_lt_sq₀
        (abs_nonneg (2 * c₃ * z.re + 2 * c₂ * w.re)) hH.le).mpr
          (by simpa only [c₃, c₂] using havg)
    simpa only [sq_abs] using hsquare
  linarith

theorem normSq_right_lt_of_left_unit_arbitrary
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hzunit : Complex.normSq z = 1) (hwstar : star w = w)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq w < (13 : ℝ) / 5 := by
  by_contra hwsmall
  push Not at hwsmall
  have hwre_sq : w.re ^ 2 = Complex.normSq w :=
    real_sq_eq_normSq_of_star_eq hwstar
  have hwabs : (8 : ℝ) / 5 < |w.re| := by
    nlinarith [sq_abs w.re, abs_nonneg w.re]
  have hzcoords : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hzunit
  have hwim : w.im = 0 := by
    have h := congrArg Complex.im hwstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hη : IsPrimitiveRoot η 7 :=
    Complex.isPrimitiveRoot_exp 7 (by norm_num)
  obtain ⟨a, ha_lt, haω⟩ := hη.eq_pow_of_pow_eq_one hω.pow_eq_one
  have ha0 : (a : ZMod 7) ≠ 0 := by
    intro ha
    have hpows : η ^ a = η ^ 0 :=
      PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hη a 0
        (by simpa using ha)
    apply hω.ne_one (by norm_num : 1 < 7)
    rw [← haω, hpows, pow_zero]
  obtain ⟨q, hq0, hrTarget, hsTarget⟩ :=
    exists_one_three_target (a : ZMod 7) r ha0 hr0
  let c₁ : ℝ := Real.cos (2 * Real.pi / 7)
  let s₁ : ℝ := Real.sin (2 * Real.pi / 7)
  let c₃ : ℝ := Real.cos (6 * Real.pi / 7)
  let c₂ : ℝ := Real.cos (4 * Real.pi / 7)
  have hc₁pos : (29 : ℝ) / 50 < c₁ := by
    simpa only [c₁] using
      SmallSevenFull.twenty_nine_fiftieths_lt_cos_two_pi_div_seven
  have hc₁upper : c₁ < (5 : ℝ) / 8 := by
    simpa only [c₁] using cos_two_pi_div_seven_lt_five_eighths
  have hs₁lower : (3 : ℝ) / 4 < s₁ := by
    simpa only [s₁] using three_fourths_lt_sin_two_pi_div_seven
  have hc₃ : c₃ < -(899 : ℝ) / 1000 := by
    simpa only [c₃] using cos_six_pi_div_seven_lt
  have hc₂ : c₂ < -(221 : ℝ) / 1000 := by
    simpa only [c₂] using cos_four_pi_div_seven_lt
  have hzq :
      (PhaseFour.pair hω r z q).re =
        2 * c₁ * z.re - 2 * s₁ * z.im := by
    simpa only [c₁, s₁, Nat.cast_one, mul_one] using
      pair_re_of_targetSeven hω a 1 (by norm_num) haω r q hrTarget z
  have hwq :
      (PhaseFour.pair hω (r + r + r) w q).re =
        2 * c₃ * w.re := by
    have h :=
      pair_re_of_targetSeven hω a 3 (by norm_num) haω
        (r + r + r) q hsTarget w
    rw [hwim] at h
    dsimp only [c₃]
    convert h using 1
    ring
  have hFq :
      (PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) w q).re =
        2 * c₁ * z.re + 2 * c₃ * w.re -
          2 * s₁ * z.im := by
    rw [Complex.add_re, hzq, hwq]
    ring
  have hzsum :
      (PhaseFour.pair hω r z q +
          PhaseFour.pair hω r z (-q)).re =
        4 * c₁ * z.re := by
    rw [PhaseFour.pair_add_neg_re,
      zmodChar_pair_re_of_targetSeven hω a 1 (by norm_num) haω
        r q hrTarget]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    dsimp only [c₁]
    ring
  have hwsum :
      (PhaseFour.pair hω (r + r + r) w q +
          PhaseFour.pair hω (r + r + r) w (-q)).re =
        4 * c₃ * w.re := by
    rw [PhaseFour.pair_add_neg_re,
      zmodChar_pair_re_of_targetSeven hω a 3 (by norm_num) haω
        (r + r + r) q hsTarget]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    dsimp only [c₃]
    ring
  have hFneg :
      (PhaseFour.pair hω r z (-q) +
          PhaseFour.pair hω (r + r + r) w (-q)).re =
        2 * c₁ * z.re + 2 * c₃ * w.re +
          2 * s₁ * z.im := by
    rw [Complex.add_re] at hzsum hwsum ⊢
    rw [Complex.add_re] at hFq
    nlinarith
  have hqbound :
      |(PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) w q).re| <
        (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm _).trans_lt (hupper q hq0)
  have hnegbound :
      |(PhaseFour.pair hω r z (-q) +
          PhaseFour.pair hω (r + r + r) w (-q)).re| <
        (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm _).trans_lt
      (hupper (-q) (neg_ne_zero.mpr hq0))
  have havg_one_three :
      |2 * c₁ * z.re + 2 * c₃ * w.re| < (76 : ℝ) / 33 := by
    have havg :=
      PhaseFour.averaged_two_pair_re_lt hω r (r + r + r) z w
        q hq0 hupper
    convert havg using 1
    rw [show
        (PhaseFour.pair hω r z q +
              PhaseFour.pair hω (r + r + r) w q) +
            (PhaseFour.pair hω r z (-q) +
              PhaseFour.pair hω (r + r + r) w (-q)) =
          (PhaseFour.pair hω r z q +
              PhaseFour.pair hω r z (-q)) +
            (PhaseFour.pair hω (r + r + r) w q +
              PhaseFour.pair hω (r + r + r) w (-q)) by ring,
      Complex.add_re, hzsum, hwsum]
    ring
  obtain ⟨_q₃, _hq₃, havg_three_two⟩ :=
    exists_three_two_average hω r z w hr0 hupper
  have hlarge_im (hzre_nonneg : 0 ≤ z.re)
      (hzre_upper : z.re ≤ (9 : ℝ) / 10) :
      (43 : ℝ) / 100 < |z.im| := by
    nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hwrene : w.re ≠ 0 := by
    intro hwzero
    rw [hwzero, abs_zero] at hwabs
    norm_num at hwabs
  rcases lt_or_gt_of_ne hwrene with hwneg | hwpos
  · have hwlarge : w.re < -(8 : ℝ) / 5 := by
      rw [abs_of_neg hwneg] at hwabs
      linarith
    have hzneg : z.re < 0 := by
      by_contra hz
      push Not at hz
      have hlarge :
          (76 : ℝ) / 33 <
            2 * c₁ * z.re + 2 * c₃ * w.re := by
        nlinarith
      have habs := le_abs_self (2 * c₁ * z.re + 2 * c₃ * w.re)
      nlinarith
    by_cases hzlarge : z.re < -(9 : ℝ) / 10
    · have hlarge :
          (76 : ℝ) / 33 <
            2 * c₃ * z.re + 2 * c₂ * w.re := by
        nlinarith
      have habs := le_abs_self (2 * c₃ * z.re + 2 * c₂ * w.re)
      have hsmall : |2 * c₃ * z.re + 2 * c₂ * w.re| <
          (76 : ℝ) / 33 := by
        simpa only [c₃, c₂] using havg_three_two
      nlinarith
    · push Not at hzlarge
      have himlarge : (43 : ℝ) / 100 < |z.im| := by
        nlinarith [sq_abs z.im, abs_nonneg z.im]
      by_cases him : 0 ≤ z.im
      · rw [hFneg] at hnegbound
        rw [abs_of_pos (by
          rw [abs_of_nonneg him] at himlarge
          nlinarith)] at hnegbound
        rw [abs_of_nonneg him] at himlarge
        nlinarith
      · push Not at him
        rw [hFq] at hqbound
        rw [abs_of_pos (by
          rw [abs_of_neg him] at himlarge
          nlinarith)] at hqbound
        rw [abs_of_neg him] at himlarge
        nlinarith
  · have hwlarge : (8 : ℝ) / 5 < w.re := by
      rw [abs_of_pos hwpos] at hwabs
      exact hwabs
    have hzpos : 0 < z.re := by
      by_contra hz
      push Not at hz
      have hlarge :
          2 * c₁ * z.re + 2 * c₃ * w.re <
            -(76 : ℝ) / 33 := by
        nlinarith
      have habs := neg_le_abs (2 * c₁ * z.re + 2 * c₃ * w.re)
      nlinarith
    by_cases hzlarge : (9 : ℝ) / 10 < z.re
    · have hlarge :
          2 * c₃ * z.re + 2 * c₂ * w.re <
            -(76 : ℝ) / 33 := by
        nlinarith
      have habs := neg_le_abs
        (2 * c₃ * z.re + 2 * c₂ * w.re)
      have hsmall : |2 * c₃ * z.re + 2 * c₂ * w.re| <
          (76 : ℝ) / 33 := by
        simpa only [c₃, c₂] using havg_three_two
      nlinarith
    · push Not at hzlarge
      have himlarge := hlarge_im hzpos.le hzlarge
      by_cases him : 0 ≤ z.im
      · rw [hFq] at hqbound
        rw [abs_of_neg (by
          rw [abs_of_nonneg him] at himlarge
          nlinarith)] at hqbound
        rw [abs_of_nonneg him] at himlarge
        nlinarith
      · push Not at him
        rw [hFneg] at hnegbound
        rw [abs_of_neg (by
          rw [abs_of_neg him] at himlarge
          nlinarith)] at hnegbound
        rw [abs_of_neg him] at himlarge
        nlinarith

theorem normSq_left_lt_of_right_unit_arbitrary
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hzstar : star z = z) (hwunit : Complex.normSq w = 1)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq z < (13 : ℝ) / 5 := by
  by_contra hzsmall
  push Not at hzsmall
  have hzre_sq : z.re ^ 2 = Complex.normSq z :=
    real_sq_eq_normSq_of_star_eq hzstar
  have hzabs : (8 : ℝ) / 5 < |z.re| := by
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hwnorm : ‖w‖ = 1 := by
    have hsquare : ‖w‖ ^ 2 = 1 := by
      simpa only [Complex.normSq_eq_norm_sq] using hwunit
    nlinarith [norm_nonneg w]
  have hwabs : |w.re| ≤ 1 := by
    simpa only [hwnorm] using Complex.abs_re_le_norm w
  obtain ⟨_q, _hq, havg⟩ :=
    exists_three_two_average hω r z w hr0 hupper
  let c₃ : ℝ := Real.cos (6 * Real.pi / 7)
  let c₂ : ℝ := Real.cos (4 * Real.pi / 7)
  have hc₃ : c₃ < -(899 : ℝ) / 1000 := by
    simpa only [c₃] using cos_six_pi_div_seven_lt
  have hc₂neg : c₂ < 0 := by
    have := cos_four_pi_div_seven_lt
    dsimp only [c₂]
    linarith
  have hc₂lower : -(1 : ℝ) / 4 < c₂ := by
    simpa only [c₂] using neg_one_fourth_lt_cos_four_pi_div_seven
  have hc₂abs : |c₂| < (1 : ℝ) / 4 := by
    rw [abs_of_neg hc₂neg]
    linarith
  have hprod : |c₂ * w.re| < (1 : ℝ) / 4 := by
    rw [abs_mul]
    have hnonneg : 0 ≤ |c₂| := abs_nonneg c₂
    nlinarith
  by_cases hzpos : 0 ≤ z.re
  · rw [abs_of_nonneg hzpos] at hzabs
    have hneg :
        2 * c₃ * z.re + 2 * c₂ * w.re <
          -(76 : ℝ) / 33 := by
      have hupper_prod : c₂ * w.re ≤ |c₂ * w.re| :=
        le_abs_self _
      nlinarith
    have hsmall :
        |2 * c₃ * z.re + 2 * c₂ * w.re| <
          (76 : ℝ) / 33 := by
      simpa only [c₃, c₂] using havg
    rw [abs_of_neg (hneg.trans (by norm_num))] at hsmall
    linarith
  · have hzneg : z.re < 0 := lt_of_not_ge hzpos
    rw [abs_of_neg hzneg] at hzabs
    have hpos :
        (76 : ℝ) / 33 <
          2 * c₃ * z.re + 2 * c₂ * w.re := by
      have hlower_prod : -|c₂ * w.re| ≤ c₂ * w.re :=
        neg_abs_le _
      nlinarith
    have hsmall :
        |2 * c₃ * z.re + 2 * c₂ * w.re| <
          (76 : ℝ) / 33 := by
      simpa only [c₃, c₂] using havg
    rw [abs_of_pos (by linarith)] at hsmall
    linarith

theorem normSq_left_lt_of_right_unit
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hwstar : star w = w) (hwunit : Complex.normSq w = 1)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq z < (13 : ℝ) / 5 := by
  by_contra hz
  push Not at hz
  have halign :
      (23 : ℝ) / 20 < w.re * z.re := by
    have hsecond :=
      second_moment_nonzero_lt hω r z w hr0 hupper
    have hwsq : w.re ^ 2 = 1 := by
      rw [real_sq_eq_normSq_of_star_eq hwstar, hwunit]
    have hzre_sq : z.re ^ 2 ≤ Complex.normSq z := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg z.im]
    let x : ℝ := w.re * z.re
    have hxsq : x ^ 2 = z.re ^ 2 := by
      dsimp only [x]
      rw [mul_pow, hwsq, one_mul]
    by_contra hx
    push Not at hx
    by_cases hxneg : x < -1
    · have hsum_sq : (z.re + w.re) ^ 2 < Complex.normSq z := by
        have hrewrite :
            (z.re + w.re) ^ 2 = (1 + x) ^ 2 := by
          dsimp only [x]
          nlinarith
        rw [hrewrite]
        rw [← hxsq] at hzre_sq
        nlinarith
      nlinarith
    · push Not at hxneg
      have hsum_sq :
          (z.re + w.re) ^ 2 ≤ ((43 : ℝ) / 20) ^ 2 := by
        have hrewrite :
            (z.re + w.re) ^ 2 = (1 + x) ^ 2 := by
          dsimp only [x]
          nlinarith
        rw [hrewrite]
        nlinarith
      nlinarith
  obtain ⟨q, hq0, havg⟩ :=
    exists_three_two_average hω r z w hr0 hupper
  have hwsq : w.re ^ 2 = 1 := by
    rw [real_sq_eq_normSq_of_star_eq hwstar, hwunit]
  let x : ℝ := w.re * z.re
  have hzre : z.re = w.re * x := by
    calc
      z.re = 1 * z.re := by ring
      _ = w.re ^ 2 * z.re := by rw [hwsq]
      _ = w.re * x := by dsimp only [x]; ring
  let c₃ : ℝ := Real.cos (6 * Real.pi / 7)
  let c₂ : ℝ := Real.cos (4 * Real.pi / 7)
  have hc₃ : c₃ < -(899 : ℝ) / 1000 := cos_six_pi_div_seven_lt
  have hc₂ : c₂ < -(221 : ℝ) / 1000 := cos_four_pi_div_seven_lt
  have hc₃x :
      c₃ * x < (-(899 : ℝ) / 1000) * ((23 : ℝ) / 20) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hc₃ (by
      dsimp only [x]
      linarith)) (mul_le_mul_of_nonpos_left halign.le (by norm_num))
  have hnegative :
      c₃ * x + c₂ <
        (-(899 : ℝ) / 1000) * ((23 : ℝ) / 20) -
          (221 : ℝ) / 1000 := by
    linarith
  have hsq_large :
      ((76 : ℝ) / 33) ^ 2 <
        (2 * c₃ * z.re + 2 * c₂ * w.re) ^ 2 := by
    rw [hzre]
    have hfactor :
        2 * c₃ * (w.re * x) + 2 * c₂ * w.re =
          2 * w.re * (c₃ * x + c₂) := by ring
    rw [hfactor]
    rw [show (2 * w.re * (c₃ * x + c₂)) ^ 2 =
      4 * w.re ^ 2 * (c₃ * x + c₂) ^ 2 by ring, hwsq]
    nlinarith
  have hsq_small :
      (2 * c₃ * z.re + 2 * c₂ * w.re) ^ 2 <
        ((76 : ℝ) / 33) ^ 2 := by
    have hH : (0 : ℝ) < 76 / 33 := by norm_num
    have hsquare :=
      (sq_lt_sq₀
        (abs_nonneg (2 * c₃ * z.re + 2 * c₂ * w.re)) hH.le).mpr
          (by simpa only [c₃, c₂] using havg)
    simpa only [sq_abs] using hsquare
  linarith

theorem normSq_left_lt_of_real_unit_difference
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hzstar : star z = z) (hwstar : star w = w)
    (hdiff : Complex.normSq (z - w) = 1)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq z < (13 : ℝ) / 5 := by
  by_contra hz
  push Not at hz
  have hzsq : z.re ^ 2 = Complex.normSq z :=
    real_sq_eq_normSq_of_star_eq hzstar
  have hwsq : w.re ^ 2 = Complex.normSq w :=
    real_sq_eq_normSq_of_star_eq hwstar
  have hdiffre : (z.re - w.re) ^ 2 = 1 := by
    have himz := congrArg Complex.im hzstar
    have himw := congrArg Complex.im hwstar
    simp only [Complex.star_def, Complex.conj_im] at himz himw
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hdiff
    nlinarith
  obtain ⟨q, hq0, havg⟩ :=
    exists_three_two_average hω r z w hr0 hupper
  let c₃ : ℝ := Real.cos (6 * Real.pi / 7)
  let c₂ : ℝ := Real.cos (4 * Real.pi / 7)
  have hc₃ : c₃ < -(899 : ℝ) / 1000 := cos_six_pi_div_seven_lt
  have hc₂ : c₂ < -(221 : ℝ) / 1000 := cos_four_pi_div_seven_lt
  have hzabs : (8 : ℝ) / 5 < |z.re| := by
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hsame : 0 < z.re * w.re := by
    have hdiff_cases : z.re - w.re = 1 ∨ z.re - w.re = -1 := by
      have hprod :
          (z.re - w.re - 1) * (z.re - w.re + 1) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hprod with hprod | hprod
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hdiff_cases with hdiff_cases | hdiff_cases
    · rw [show w.re = z.re - 1 by linarith]
      by_cases hznonneg : 0 ≤ z.re
      · rw [abs_of_nonneg hznonneg] at hzabs
        nlinarith
      · rw [abs_of_neg (lt_of_not_ge hznonneg)] at hzabs
        nlinarith
    · rw [show w.re = z.re + 1 by linarith]
      by_cases hznonneg : 0 ≤ z.re
      · rw [abs_of_nonneg hznonneg] at hzabs
        nlinarith
      · rw [abs_of_neg (lt_of_not_ge hznonneg)] at hzabs
        nlinarith
  have hwabs : (3 : ℝ) / 5 < |w.re| := by
    have hdiff_abs : |z.re| ≤ |w.re| + 1 := by
      calc
        |z.re| = |(z.re - w.re) + w.re| := by
          congr 1
          ring
        _ ≤ |z.re - w.re| + |w.re| := abs_add_le _ _
        _ = |w.re| + 1 := by
          have : |z.re - w.re| = 1 := by
            nlinarith [sq_abs (z.re - w.re), abs_nonneg (z.re - w.re)]
          rw [this]
          ring
    linarith
  have hlarge :
      (76 : ℝ) / 33 <
        |2 * c₃ * z.re + 2 * c₂ * w.re| := by
    by_cases hznonneg : 0 ≤ z.re
    · rw [abs_of_nonneg hznonneg] at hzabs
      have hzpos : 0 < z.re := by linarith
      have hwpos : 0 < w.re :=
        pos_of_mul_pos_left (by simpa [mul_comm] using hsame) hzpos.le
      rw [abs_of_pos hwpos] at hwabs
      have hc₃z :
          c₃ * z.re <
            (-(899 : ℝ) / 1000) * ((8 : ℝ) / 5) := by
        have h₁ := mul_lt_mul_of_pos_right hc₃ hzpos
        have h₂ := mul_lt_mul_of_neg_left hzabs (by norm_num :
          (-(899 : ℝ) / 1000) < 0)
        nlinarith
      have hc₂w :
          c₂ * w.re <
            (-(221 : ℝ) / 1000) * ((3 : ℝ) / 5) := by
        have h₁ := mul_lt_mul_of_pos_right hc₂ hwpos
        have h₂ := mul_lt_mul_of_neg_left hwabs (by norm_num :
          (-(221 : ℝ) / 1000) < 0)
        nlinarith
      have hneg :
          2 * c₃ * z.re + 2 * c₂ * w.re <
            -(76 : ℝ) / 33 := by
        nlinarith
      rw [abs_of_neg (hneg.trans (by norm_num))]
      linarith
    · have hzneg : z.re < 0 := lt_of_not_ge hznonneg
      rw [abs_of_neg hzneg] at hzabs
      have hwneg : w.re < 0 :=
        neg_of_mul_pos_left (by simpa [mul_comm] using hsame) hzneg.le
      rw [abs_of_neg hwneg] at hwabs
      have hc₃z :
          (899 : ℝ) / 1000 * ((8 : ℝ) / 5) <
            c₃ * z.re := by
        have h₁ := mul_lt_mul_of_neg_right hc₃ hzneg
        have h₂ := mul_lt_mul_of_pos_left (by linarith :
            (8 : ℝ) / 5 < -z.re) (by norm_num :
              0 < (899 : ℝ) / 1000)
        nlinarith
      have hc₂w :
          (221 : ℝ) / 1000 * ((3 : ℝ) / 5) <
            c₂ * w.re := by
        have h₁ := mul_lt_mul_of_neg_right hc₂ hwneg
        have h₂ := mul_lt_mul_of_pos_left (by linarith :
            (3 : ℝ) / 5 < -w.re) (by norm_num :
              0 < (221 : ℝ) / 1000)
        nlinarith
      have hpos :
          (76 : ℝ) / 33 <
            2 * c₃ * z.re + 2 * c₂ * w.re := by
        nlinarith
      rw [abs_of_pos (by linarith)]
      exact hpos
  have := hlarge.trans havg
  linarith

theorem normSq_lt_of_equal_real
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ) (hr0 : r ≠ 0)
    (hzstar : star z = z)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) z q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq z < (13 : ℝ) / 5 := by
  by_contra hzsmall
  push Not at hzsmall
  have hzsq : z.re ^ 2 = Complex.normSq z :=
    real_sq_eq_normSq_of_star_eq hzstar
  have hzabs : (8 : ℝ) / 5 < |z.re| := by
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  obtain ⟨_q, _hq, havg⟩ :=
    exists_three_two_average hω r z z hr0 hupper
  let c₃ : ℝ := Real.cos (6 * Real.pi / 7)
  let c₂ : ℝ := Real.cos (4 * Real.pi / 7)
  have hc₃ : c₃ < -(899 : ℝ) / 1000 := by
    simpa only [c₃] using cos_six_pi_div_seven_lt
  have hc₂ : c₂ < -(221 : ℝ) / 1000 := by
    simpa only [c₂] using cos_four_pi_div_seven_lt
  have hsmall :
      |2 * c₃ * z.re + 2 * c₂ * z.re| <
        (76 : ℝ) / 33 := by
    simpa only [c₃, c₂] using havg
  by_cases hzpos : 0 ≤ z.re
  · rw [abs_of_nonneg hzpos] at hzabs
    have hneg :
        2 * c₃ * z.re + 2 * c₂ * z.re <
          -(76 : ℝ) / 33 := by
      nlinarith
    rw [abs_of_neg (hneg.trans (by norm_num))] at hsmall
    linarith
  · have hzneg : z.re < 0 := lt_of_not_ge hzpos
    rw [abs_of_neg hzneg] at hzabs
    have hpos :
        (76 : ℝ) / 33 <
          2 * c₃ * z.re + 2 * c₂ * z.re := by
      nlinarith
    rw [abs_of_pos (by linarith)] at hsmall
    linarith

theorem normSq_lt_of_equal_or_star_and_unit_chord
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ) (hr0 : r ≠ 0)
    (hw : w = z ∨ w = star z)
    (hchord : Complex.normSq (z - star z) = 1)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ <
          (76 : ℝ) / 33) :
    Complex.normSq z < (13 : ℝ) / 5 := by
  by_contra hz
  push Not at hz
  have hsecond :=
    second_moment_nonzero_lt hω r z w hr0 hupper
  have hnormw : Complex.normSq w = Complex.normSq z := by
    rcases hw with rfl | rfl
    · rfl
    · rw [Complex.normSq_eq_norm_sq, norm_star,
        ← Complex.normSq_eq_norm_sq]
  have hwsum : (z.re + w.re) ^ 2 = 4 * z.re ^ 2 := by
    rcases hw with rfl | rfl
    · ring
    · simp only [Complex.star_def, Complex.conj_re]
      ring
  have him : z.im ^ 2 = (1 : ℝ) / 4 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hchord
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at hchord
    nlinarith
  rw [hnormw, hwsum, Complex.normSq_apply] at hsecond
  rw [Complex.normSq_apply] at hz
  nlinarith

end Submission.SmallSevenCardFourPhase
