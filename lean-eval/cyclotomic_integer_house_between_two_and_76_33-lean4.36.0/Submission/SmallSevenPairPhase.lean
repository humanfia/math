import Submission.SevenPhase

namespace Submission.SmallSevenPairPhase

open scoped ZMod

set_option maxHeartbeats 1000000

private lemma shifted_fourth_moment_contradiction
    (x : ZMod 7 → ℝ) (t a : ℝ)
    (ht : t ^ 2 = 3)
    (ha : a ^ 2 = 1 ∨ a ^ 2 = 3)
    (hfirst : ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q = -2 * t)
    (hsecond :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 2 = 16)
    (hthird :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 3 = -3 * t)
    (hfourth :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 4 = 80)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      |x q + a| < (76 : ℝ) / 33) :
    False := by
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hEcard : E.card = 6 := by simp [E]
  have hsecond_shift :
      ∑ q ∈ E, (x q + a) ^ 2 =
        16 - 4 * a * t + 6 * a ^ 2 := by
    simp_rw [show ∀ q : ZMod 7,
      (x q + a) ^ 2 = x q ^ 2 + 2 * a * x q + a ^ 2 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [show (∑ q ∈ E, x q) = -2 * t by simpa only [E] using hfirst,
      show (∑ q ∈ E, x q ^ 2) = 16 by simpa only [E] using hsecond]
    simp [hEcard]
    ring
  have hfourth_shift :
      ∑ q ∈ E, (x q + a) ^ 4 =
        80 - 12 * a * t + 96 * a ^ 2 -
          8 * a ^ 3 * t + 6 * a ^ 4 := by
    simp_rw [show ∀ q : ZMod 7,
      (x q + a) ^ 4 =
        x q ^ 4 + 4 * a * x q ^ 3 + 6 * a ^ 2 * x q ^ 2 +
          4 * a ^ 3 * x q + a ^ 4 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [show (∑ q ∈ E, x q) = -2 * t by simpa only [E] using hfirst,
      show (∑ q ∈ E, x q ^ 2) = 16 by simpa only [E] using hsecond,
      show (∑ q ∈ E, x q ^ 3) = -3 * t by
        simpa only [E] using hthird,
      show (∑ q ∈ E, x q ^ 4) = 80 by
        simpa only [E] using hfourth]
    simp [hEcard]
    ring
  have hterm (q : ZMod 7) (hq : q ∈ E) :
      (x q + a) ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 * (x q + a) ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have habs := hupper q hq0
    have hsq :
        (x q + a) ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      have hH : (0 : ℝ) ≤ 76 / 33 := by norm_num
      have hsquare :=
        (sq_lt_sq₀ (abs_nonneg (x q + a)) hH).mpr habs
      simpa only [sq_abs] using hsquare.le
    have hnonneg : 0 ≤ (x q + a) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_upper :
      (∑ q ∈ E, (x q + a) ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, (x q + a) ^ 2 := by
    calc
      (∑ q ∈ E, (x q + a) ^ 4) ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * (x q + a) ^ 2 :=
        Finset.sum_le_sum fun q hq => hterm q hq
      _ = ((76 : ℝ) / 33) ^ 2 *
          ∑ q ∈ E, (x q + a) ^ 2 := by rw [Finset.mul_sum]
  rw [hsecond_shift, hfourth_shift] at hsum_upper
  rcases ha with ha | ha
  · have hat : (a * t) ^ 2 = 3 := by
      rw [mul_pow, ha, ht, one_mul]
    have hat_lower : -2 < a * t := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t + 2)]
    have hat_upper : a * t < 2 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t - 2)]
    have ha3 : a ^ 3 = a := by
      calc
        a ^ 3 = a * a ^ 2 := by ring
        _ = a := by rw [ha, mul_one]
    have ha4 : a ^ 4 = 1 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]; norm_num
    rw [ha, ha3, ha4] at hsum_upper
    norm_num at hsum_upper
    nlinarith
  · have hat : (a * t) ^ 2 = 9 := by
      rw [mul_pow, ha, ht]
      norm_num
    have hat_lower : -4 < a * t := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t + 4)]
    have hat_upper : a * t < 4 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t - 4)]
    have ha3 : a ^ 3 = 3 * a := by
      rw [show a ^ 3 = a * a ^ 2 by ring, ha]
      ring
    have ha4 : a ^ 4 = 9 := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
      norm_num
    rw [ha, ha3, ha4] at hsum_upper
    norm_num at hsum_upper
    nlinarith

private lemma same_coefficient_shifted_fourth_bound
    (x : ZMod 7 → ℝ) (t a : ℝ)
    (hfirst : ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q = -2 * t)
    (hsecond :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 2 = 16)
    (hthird :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 3 = -24 * t)
    (hfourth :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 4 = 136)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      |x q + a| < (76 : ℝ) / 33) :
    136 - 96 * a * t + 96 * a ^ 2 -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (16 - 4 * a * t + 6 * a ^ 2) := by
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hEcard : E.card = 6 := by simp [E]
  have hsecond_shift :
      ∑ q ∈ E, (x q + a) ^ 2 =
        16 - 4 * a * t + 6 * a ^ 2 := by
    simp_rw [show ∀ q : ZMod 7,
      (x q + a) ^ 2 = x q ^ 2 + 2 * a * x q + a ^ 2 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [show (∑ q ∈ E, x q) = -2 * t by simpa only [E] using hfirst,
      show (∑ q ∈ E, x q ^ 2) = 16 by simpa only [E] using hsecond]
    simp [hEcard]
    ring
  have hfourth_shift :
      ∑ q ∈ E, (x q + a) ^ 4 =
        136 - 96 * a * t + 96 * a ^ 2 -
          8 * a ^ 3 * t + 6 * a ^ 4 := by
    simp_rw [show ∀ q : ZMod 7,
      (x q + a) ^ 4 =
        x q ^ 4 + 4 * a * x q ^ 3 + 6 * a ^ 2 * x q ^ 2 +
          4 * a ^ 3 * x q + a ^ 4 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [show (∑ q ∈ E, x q) = -2 * t by simpa only [E] using hfirst,
      show (∑ q ∈ E, x q ^ 2) = 16 by simpa only [E] using hsecond,
      show (∑ q ∈ E, x q ^ 3) = -24 * t by
        simpa only [E] using hthird,
      show (∑ q ∈ E, x q ^ 4) = 136 by
        simpa only [E] using hfourth]
    simp [hEcard]
    ring
  have hterm (q : ZMod 7) (hq : q ∈ E) :
      (x q + a) ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 * (x q + a) ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have habs := hupper q hq0
    have hsq :
        (x q + a) ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      have hH : (0 : ℝ) ≤ 76 / 33 := by norm_num
      have hsquare :=
        (sq_lt_sq₀ (abs_nonneg (x q + a)) hH).mpr habs
      simpa only [sq_abs] using hsquare.le
    nlinarith [sq_nonneg (x q + a)]
  have hsum_upper :
      (∑ q ∈ E, (x q + a) ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, (x q + a) ^ 2 := by
    calc
      (∑ q ∈ E, (x q + a) ^ 4) ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * (x q + a) ^ 2 :=
        Finset.sum_le_sum fun q hq => hterm q hq
      _ = ((76 : ℝ) / 33) ^ 2 *
          ∑ q ∈ E, (x q + a) ^ 2 := by rw [Finset.mul_sum]
  rwa [hsecond_shift, hfourth_shift] at hsum_upper

private lemma shifted_fourth_bound
    (x : ZMod 7 → ℝ) (a s₁ s₂ s₃ s₄ : ℝ)
    (hfirst :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q = s₁)
    (hsecond :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 2 = s₂)
    (hthird :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 3 = s₃)
    (hfourth :
      ∑ q ∈ (Finset.univ.erase 0 : Finset (ZMod 7)), x q ^ 4 = s₄)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      |x q + a| < (76 : ℝ) / 33) :
    s₄ + 4 * a * s₃ + 6 * a ^ 2 * s₂ + 4 * a ^ 3 * s₁ +
          6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (s₂ + 2 * a * s₁ + 6 * a ^ 2) := by
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hEcard : E.card = 6 := by simp [E]
  have hsecond_shift :
      ∑ q ∈ E, (x q + a) ^ 2 =
        s₂ + 2 * a * s₁ + 6 * a ^ 2 := by
    simp_rw [show ∀ q : ZMod 7,
      (x q + a) ^ 2 = x q ^ 2 + 2 * a * x q + a ^ 2 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [show (∑ q ∈ E, x q) = s₁ by simpa only [E] using hfirst,
      show (∑ q ∈ E, x q ^ 2) = s₂ by simpa only [E] using hsecond]
    simp [hEcard]
  have hfourth_shift :
      ∑ q ∈ E, (x q + a) ^ 4 =
        s₄ + 4 * a * s₃ + 6 * a ^ 2 * s₂ + 4 * a ^ 3 * s₁ +
          6 * a ^ 4 := by
    simp_rw [show ∀ q : ZMod 7,
      (x q + a) ^ 4 =
        x q ^ 4 + 4 * a * x q ^ 3 + 6 * a ^ 2 * x q ^ 2 +
          4 * a ^ 3 * x q + a ^ 4 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [show (∑ q ∈ E, x q) = s₁ by simpa only [E] using hfirst,
      show (∑ q ∈ E, x q ^ 2) = s₂ by simpa only [E] using hsecond,
      show (∑ q ∈ E, x q ^ 3) = s₃ by
        simpa only [E] using hthird,
      show (∑ q ∈ E, x q ^ 4) = s₄ by
        simpa only [E] using hfourth]
    simp [hEcard]
  have hterm (q : ZMod 7) (hq : q ∈ E) :
      (x q + a) ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 * (x q + a) ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have habs := hupper q hq0
    have hsq :
        (x q + a) ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      have hH : (0 : ℝ) ≤ 76 / 33 := by norm_num
      have hsquare :=
        (sq_lt_sq₀ (abs_nonneg (x q + a)) hH).mpr habs
      simpa only [sq_abs] using hsquare.le
    nlinarith [sq_nonneg (x q + a)]
  have hsum_upper :
      (∑ q ∈ E, (x q + a) ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, (x q + a) ^ 2 := by
    calc
      (∑ q ∈ E, (x q + a) ^ 4) ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * (x q + a) ^ 2 :=
        Finset.sum_le_sum fun q hq => hterm q hq
      _ = ((76 : ℝ) / 33) ^ 2 *
          ∑ q ∈ E, (x q + a) ^ 2 := by rw [Finset.mul_sum]
  rwa [hsecond_shift, hfourth_shift] at hsum_upper

theorem one_lt_of_same_shifted_polynomial
    (x : ℝ) (hx_sq : x ^ 2 ≤ 4)
    (hpoly :
      -17424 * x ^ 4 + 56628 * x ^ 3 + 27460 * x ^ 2 -
          260036 * x + 206546 ≤ 0) :
    1 < x := by
  by_contra hx
  push Not at hx
  have hx_lower : -2 ≤ x := by
    nlinarith [sq_nonneg (x + 2)]
  let y : ℝ := (x + 2) / 3
  let u : ℝ := (1 - x) / 3
  have hy : 0 ≤ y := by
    dsimp only [y]
    linarith
  have hu : 0 ≤ u := by
    dsimp only [u]
    linarith
  have hnonneg :
      0 ≤ 91476 * u ^ 4 +
        4 * 741897 * y * u ^ 3 +
        6 * 296592 * y ^ 2 * u ^ 2 +
        4 * 78696 * y ^ 3 * u := by
    positivity
  have hid :
      (-17424 * x ^ 4 + 56628 * x ^ 3 + 27460 * x ^ 2 -
          260036 * x + 206546) - 13174 =
        91476 * u ^ 4 +
          4 * 741897 * y * u ^ 3 +
          6 * 296592 * y ^ 2 * u ^ 2 +
          4 * 78696 * y ^ 3 * u := by
    dsimp only [y, u]
    ring
  nlinarith

theorem one_lt_of_conjugate_shifted_polynomial
    (x : ℝ) (hx_sq : x ^ 2 ≤ 4)
    (hpoly :
      13068 * x ^ 4 - 34848 * x ^ 3 - 125000 * x ^ 2 +
          105868 * x + 328514 ≤ 0) :
    1 < x := by
  by_contra hx
  push Not at hx
  have hx_lower : -2 ≤ x := by
    nlinarith [sq_nonneg (x + 2)]
  by_cases hx_neg : x ≤ -1
  · let y : ℝ := x + 2
    let u : ℝ := -1 - x
    have hy : 0 ≤ y := by
      dsimp only [y]
      linarith
    have hu : 0 ≤ u := by
      dsimp only [u]
      linarith
    have hnonneg :
        0 ≤ 172863 * u ^ 4 +
          155982 * y ^ 2 * u ^ 2 +
          585240 * y ^ 3 * u +
          295599 * y ^ 4 := by
      positivity
    have hid :
        3 * ((13068 * x ^ 4 - 34848 * x ^ 3 - 125000 * x ^ 2 +
            105868 * x + 328514) - 47029) =
          172863 * u ^ 4 +
            155982 * y ^ 2 * u ^ 2 +
            585240 * y ^ 3 * u +
            295599 * y ^ 4 := by
      dsimp only [y, u]
      ring
    nlinarith
  · have hx_neg' : -1 ≤ x := by linarith
    let y : ℝ := (x + 1) / 2
    let u : ℝ := (1 - x) / 2
    have hy : 0 ≤ y := by
      dsimp only [y]
      linarith
    have hu : 0 ≤ u := by
      dsimp only [u]
      linarith
    have hnonneg :
        0 ≤ 1194312 * y * u ^ 3 +
          4278360 * y ^ 2 * u ^ 2 +
          2882904 * y ^ 3 * u +
          426120 * y ^ 4 := by
      positivity
    have hid :
        3 * ((13068 * x ^ 4 - 34848 * x ^ 3 - 125000 * x ^ 2 +
            105868 * x + 328514) - 145562) =
          1194312 * y * u ^ 3 +
            4278360 * y ^ 2 * u ^ 2 +
            2882904 * y ^ 3 * u +
            426120 * y ^ 4 := by
      dsimp only [y, u]
      ring
    nlinarith

theorem trace_product_mem_open_interval_of_same_shifted_polynomial
    (x : ℝ)
    (hpoly :
      2178 * x ^ 4 - 8712 * x ^ 3 + 69888 * x ^ 2 -
          244320 * x + 167064 ≤ 0) :
    0 < x ∧ x < 3 := by
  constructor
  · by_contra hx
    push Not at hx
    have hx_cube : x ^ 3 ≤ 0 := by
      have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx
      nlinarith
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  · by_contra hx
    push Not at hx
    let u : ℝ := x - 3
    have hu : 0 ≤ u := by
      dsimp only [u]
      linarith
    have hnonneg :
        0 ≤ 175008 * u + 109092 * u ^ 2 +
          17424 * u ^ 3 + 2178 * u ^ 4 := by
      positivity
    have hid :
        2178 * x ^ 4 - 8712 * x ^ 3 + 69888 * x ^ 2 -
            244320 * x + 167064 =
          4290 + 175008 * u + 109092 * u ^ 2 +
            17424 * u ^ 3 + 2178 * u ^ 4 := by
      dsimp only [u]
      ring
    nlinarith

theorem trace_product_sq_lt_three_of_conjugate_shifted_polynomial
    (x : ℝ)
    (hpoly :
      2178 * x ^ 4 - 8712 * x ^ 3 + 69888 * x ^ 2 +
          30108 * x - 15888 ≤ 0) :
    x ^ 2 < 3 := by
  by_contra hx
  push Not at hx
  have hfactor :
      2178 * x ^ 4 - 8712 * x ^ 3 + 69888 * x ^ 2 +
          30108 * x - 15888 =
        2178 * x ^ 2 * (x - 2) ^ 2 +
          61176 * x ^ 2 + 30108 * x - 15888 := by
    ring
  have hfactor_nonneg :
      0 ≤ 2178 * x ^ 2 * (x - 2) ^ 2 := by positivity
  by_cases hx_nonneg : 0 ≤ x
  · nlinarith
  · have hx_one : x ≤ -1 := by
      nlinarith [sq_nonneg (x + 1)]
    have hplus : 0 ≤ x ^ 2 + x := by
      have hx_nonpos : x ≤ 0 := le_of_not_ge hx_nonneg
      have hmul :=
        mul_nonneg_of_nonpos_of_nonpos hx_nonpos
          (by linarith : x + 1 ≤ 0)
      nlinarith
    nlinarith

theorem one_lt_mul_of_same_shifted_inequality
    (a t : ℝ) (ha : a ^ 2 = 1) (ht : t ^ 2 ≤ 4)
    (hineq :
      196 + 28 * t ^ 2 - 16 * t ^ 4 +
            4 * a * (13 * t ^ 3 - 63 * t) +
            6 * a ^ 2 * (28 - 4 * t ^ 2) -
            8 * a ^ 3 * t + 6 * a ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 *
          (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2)) :
    1 < a * t := by
  let w : ℝ := a * t
  have ha3 : a ^ 3 = a := by
    rw [show a ^ 3 = a * a ^ 2 by ring, ha, mul_one]
  have ha4 : a ^ 4 = 1 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
    norm_num
  have hw2 : w ^ 2 = t ^ 2 := by
    dsimp only [w]
    rw [mul_pow, ha, one_mul]
  have hw3 : w ^ 3 = a * t ^ 3 := by
    dsimp only [w]
    rw [mul_pow, ha3]
  have hw4 : w ^ 4 = t ^ 4 := by
    dsimp only [w]
    rw [mul_pow, ha4, one_mul]
  let L : ℝ :=
    196 + 28 * t ^ 2 - 16 * t ^ 4 +
      4 * a * (13 * t ^ 3 - 63 * t) +
      6 * a ^ 2 * (28 - 4 * t ^ 2) -
      8 * a ^ 3 * t + 6 * a ^ 4
  let Q : ℝ := 28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2
  have hscaled : 1089 * L ≤ 5776 * Q := by
    calc
      1089 * L ≤ 1089 * (((76 : ℝ) / 33) ^ 2 * Q) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [L, Q] using hineq) (by norm_num)
      _ = 5776 * Q := by ring
  have hid :
      -17424 * w ^ 4 + 56628 * w ^ 3 + 27460 * w ^ 2 -
          260036 * w + 206546 = 1089 * L - 5776 * Q := by
    dsimp only [L, Q]
    rw [hw2, hw3, hw4, ha, ha3, ha4]
    ring
  apply one_lt_of_same_shifted_polynomial w
  · nlinarith [hw2]
  · rw [hid]
    exact sub_nonpos.mpr hscaled

theorem one_lt_mul_of_conjugate_shifted_inequality
    (a t : ℝ) (ha : a ^ 2 = 1) (ht : t ^ 2 ≤ 4)
    (hineq :
      308 - 112 * t ^ 2 + 12 * t ^ 4 +
            4 * a * (21 * t - 8 * t ^ 3) +
            6 * a ^ 2 * (28 - 4 * t ^ 2) -
            8 * a ^ 3 * t + 6 * a ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 *
          (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2)) :
    1 < a * t := by
  let w : ℝ := a * t
  have ha3 : a ^ 3 = a := by
    rw [show a ^ 3 = a * a ^ 2 by ring, ha, mul_one]
  have ha4 : a ^ 4 = 1 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
    norm_num
  have hw2 : w ^ 2 = t ^ 2 := by
    dsimp only [w]
    rw [mul_pow, ha, one_mul]
  have hw3 : w ^ 3 = a * t ^ 3 := by
    dsimp only [w]
    rw [mul_pow, ha3]
  have hw4 : w ^ 4 = t ^ 4 := by
    dsimp only [w]
    rw [mul_pow, ha4, one_mul]
  let L : ℝ :=
    308 - 112 * t ^ 2 + 12 * t ^ 4 +
      4 * a * (21 * t - 8 * t ^ 3) +
      6 * a ^ 2 * (28 - 4 * t ^ 2) -
      8 * a ^ 3 * t + 6 * a ^ 4
  let Q : ℝ := 28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2
  have hscaled : 1089 * L ≤ 5776 * Q := by
    calc
      1089 * L ≤ 1089 * (((76 : ℝ) / 33) ^ 2 * Q) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [L, Q] using hineq) (by norm_num)
      _ = 5776 * Q := by ring
  have hid :
      13068 * w ^ 4 - 34848 * w ^ 3 - 125000 * w ^ 2 +
          105868 * w + 328514 = 1089 * L - 5776 * Q := by
    dsimp only [L, Q]
    rw [hw2, hw3, hw4, ha, ha3, ha4]
    ring
  apply one_lt_of_conjugate_shifted_polynomial w
  · nlinarith [hw2]
  · rw [hid]
    exact sub_nonpos.mpr hscaled

theorem mul_trace_mem_open_interval_of_same_shifted_inequality
    (a t : ℝ) (ht : t ^ 2 = 3)
    (hineq :
      196 + 28 * t ^ 2 - 16 * t ^ 4 +
            4 * a * (13 * t ^ 3 - 63 * t) +
            6 * a ^ 2 * (28 - 4 * t ^ 2) -
            8 * a ^ 3 * t + 6 * a ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 *
          (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2)) :
    0 < a * t ∧ a * t < 3 := by
  let w : ℝ := a * t
  have ht3 : t ^ 3 = 3 * t := by
    rw [show t ^ 3 = t * t ^ 2 by ring, ht]
    ring
  have ht4 : t ^ 4 = 9 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]
    norm_num
  have hw2 : w ^ 2 = 3 * a ^ 2 := by
    dsimp only [w]
    rw [mul_pow, ht]
    ring
  have hw3 : w ^ 3 = 3 * a ^ 3 * t := by
    dsimp only [w]
    rw [mul_pow, ht3]
    ring
  have hw4 : w ^ 4 = 9 * a ^ 4 := by
    dsimp only [w]
    rw [mul_pow, ht4]
    ring
  let L : ℝ :=
    196 + 28 * t ^ 2 - 16 * t ^ 4 +
      4 * a * (13 * t ^ 3 - 63 * t) +
      6 * a ^ 2 * (28 - 4 * t ^ 2) -
      8 * a ^ 3 * t + 6 * a ^ 4
  let Q : ℝ := 28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2
  have hscaled : 3 * (1089 * L - 5776 * Q) ≤ 0 := by
    have hle : 1089 * L ≤ 5776 * Q := by
      calc
        1089 * L ≤ 1089 * (((76 : ℝ) / 33) ^ 2 * Q) :=
          mul_le_mul_of_nonneg_left
            (by simpa only [L, Q] using hineq) (by norm_num)
        _ = 5776 * Q := by ring
    nlinarith
  have hid :
      2178 * w ^ 4 - 8712 * w ^ 3 + 69888 * w ^ 2 -
          244320 * w + 167064 = 3 * (1089 * L - 5776 * Q) := by
    dsimp only [L, Q]
    rw [hw2, hw3, hw4, ht, ht3, ht4]
    ring
  apply trace_product_mem_open_interval_of_same_shifted_polynomial w
  rwa [hid]

theorem mul_trace_sq_lt_three_of_conjugate_shifted_inequality
    (a t : ℝ) (ht : t ^ 2 = 3)
    (hineq :
      308 - 112 * t ^ 2 + 12 * t ^ 4 +
            4 * a * (21 * t - 8 * t ^ 3) +
            6 * a ^ 2 * (28 - 4 * t ^ 2) -
            8 * a ^ 3 * t + 6 * a ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 *
          (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2)) :
    (a * t) ^ 2 < 3 := by
  let w : ℝ := a * t
  have ht3 : t ^ 3 = 3 * t := by
    rw [show t ^ 3 = t * t ^ 2 by ring, ht]
    ring
  have ht4 : t ^ 4 = 9 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]
    norm_num
  have hw2 : w ^ 2 = 3 * a ^ 2 := by
    dsimp only [w]
    rw [mul_pow, ht]
    ring
  have hw3 : w ^ 3 = 3 * a ^ 3 * t := by
    dsimp only [w]
    rw [mul_pow, ht3]
    ring
  have hw4 : w ^ 4 = 9 * a ^ 4 := by
    dsimp only [w]
    rw [mul_pow, ht4]
    ring
  let L : ℝ :=
    308 - 112 * t ^ 2 + 12 * t ^ 4 +
      4 * a * (21 * t - 8 * t ^ 3) +
      6 * a ^ 2 * (28 - 4 * t ^ 2) -
      8 * a ^ 3 * t + 6 * a ^ 4
  let Q : ℝ := 28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2
  have hscaled : 3 * (1089 * L - 5776 * Q) ≤ 0 := by
    have hle : 1089 * L ≤ 5776 * Q := by
      calc
        1089 * L ≤ 1089 * (((76 : ℝ) / 33) ^ 2 * Q) :=
          mul_le_mul_of_nonneg_left
            (by simpa only [L, Q] using hineq) (by norm_num)
        _ = 5776 * Q := by ring
    nlinarith
  have hid :
      2178 * w ^ 4 - 8712 * w ^ 3 + 69888 * w ^ 2 +
          30108 * w - 15888 = 3 * (1089 * L - 5776 * Q) := by
    dsimp only [L, Q]
    rw [hw2, hw3, hw4, ht, ht3, ht4]
    ring
  have hw_lt :=
    trace_product_sq_lt_three_of_conjugate_shifted_polynomial w
      (by rwa [hid])
  simpa only [w] using hw_lt

private lemma sum_two_pair_cube_three
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0) :
    ∑ q : ZMod 7,
        (PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) w q) ^ 3 =
      21 * (z * w ^ 2 + star z * (star w) ^ 2) := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let s : ZMod 7 := r + r + r
  have hs : s = r + r + r := rfl
  have hmul (k : ZMod 7) (hk : k ≠ 0) : k * r ≠ 0 :=
    mul_ne_zero hk hr0
  have h2r : r + r ≠ 0 := by
    intro h
    exact hmul 2 (by decide) (by linear_combination h)
  have h3r : r + r + r ≠ 0 := by
    intro h
    exact hmul 3 (by decide) (by linear_combination h)
  have h5r : r + r + r + r + r ≠ 0 := by
    intro h
    exact hmul 5 (by decide) (by linear_combination h)
  have hs0 : s ≠ 0 := by simpa only [hs] using h3r
  have h2s : s + s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hs0
      (by linear_combination h)
  have h3s : s + s + s ≠ 0 := by
    intro h
    apply h2r
    rw [hs] at h
    have h7 : (7 : ZMod 7) * r = 0 := by
      rw [show (7 : ZMod 7) = 0 by decide, zero_mul]
    linear_combination h - h7
  have hcube_r :
      (∑ q : ZMod 7, PhaseFour.pair hω r z q ^ 3) = 0 := by
    simp_rw [PhaseFour.pair_cube hω r z hz]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [PhaseFour.sum_phase, PhaseFour.sum_phase, PhaseFour.sum_phase,
      PhaseFour.sum_phase]
    rw [if_neg h3r, if_neg hr0, if_neg (neg_ne_zero.mpr hr0),
      if_neg (neg_ne_zero.mpr h3r)]
    ring
  have hcube_s :
      (∑ q : ZMod 7, PhaseFour.pair hω s w q ^ 3) = 0 := by
    simp_rw [PhaseFour.pair_cube hω s w hw]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [PhaseFour.sum_phase, PhaseFour.sum_phase, PhaseFour.sum_phase,
      PhaseFour.sum_phase]
    rw [if_neg h3s, if_neg hs0, if_neg (neg_ne_zero.mpr hs0),
      if_neg (neg_ne_zero.mpr h3s)]
    ring
  have hsq_mul :
      (∑ q : ZMod 7,
          PhaseFour.pair hω r z q ^ 2 *
            PhaseFour.pair hω s w q) = 0 := by
    have hpoint (q : ZMod 7) :
        PhaseFour.pair hω r z q ^ 2 *
            PhaseFour.pair hω s w q =
          PhaseFour.phase hω (r + r + s) (z ^ 2 * w) q +
          PhaseFour.phase hω (r + r - s) (z ^ 2 * star w) q +
          2 * PhaseFour.phase hω s w q +
          2 * PhaseFour.phase hω (-s) (star w) q +
          PhaseFour.phase hω (-(r + r) + s)
            ((star z) ^ 2 * w) q +
          PhaseFour.phase hω (-(r + r) - s)
            ((star z) ^ 2 * star w) q := by
      rw [PhaseFour.pair_sq hω r z hz, PhaseFour.pair]
      calc
        (PhaseFour.phase hω (r + r) (z ^ 2) q + 2 +
              PhaseFour.phase hω (-(r + r)) ((star z) ^ 2) q) *
            (PhaseFour.phase hω s w q +
              PhaseFour.phase hω (-s) (star w) q) =
          PhaseFour.phase hω (r + r) (z ^ 2) q *
              PhaseFour.phase hω s w q +
            PhaseFour.phase hω (r + r) (z ^ 2) q *
              PhaseFour.phase hω (-s) (star w) q +
            2 * PhaseFour.phase hω s w q +
            2 * PhaseFour.phase hω (-s) (star w) q +
            PhaseFour.phase hω (-(r + r)) ((star z) ^ 2) q *
              PhaseFour.phase hω s w q +
            PhaseFour.phase hω (-(r + r)) ((star z) ^ 2) q *
              PhaseFour.phase hω (-s) (star w) q := by ring
        _ = _ := by
          rw [PhaseFour.phase_mul, PhaseFour.phase_mul,
            PhaseFour.phase_mul, PhaseFour.phase_mul]
          congr 2
          all_goals ring
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [PhaseFour.sum_phase, PhaseFour.sum_phase, PhaseFour.sum_phase,
      PhaseFour.sum_phase, PhaseFour.sum_phase, PhaseFour.sum_phase]
    have hA : r + r + s ≠ 0 := by
      intro h
      exact hmul 5 (by decide) (by rw [hs] at h; linear_combination h)
    have hB : r + r - s ≠ 0 := by
      intro h
      apply hr0
      rw [hs] at h
      linear_combination -h
    have hC : -(r + r) + s ≠ 0 := by
      intro h
      apply hr0
      rw [hs] at h
      linear_combination h
    have hD : -(r + r) - s ≠ 0 := by
      intro h
      apply h5r
      rw [hs] at h
      linear_combination -h
    rw [if_neg hA, if_neg hB, if_neg hs0,
      if_neg (neg_ne_zero.mpr hs0), if_neg hC, if_neg hD]
    ring
  have hmul_sq :
      (∑ q : ZMod 7,
          PhaseFour.pair hω r z q *
            PhaseFour.pair hω s w q ^ 2) =
        7 * (z * w ^ 2 + star z * (star w) ^ 2) := by
    have hpoint (q : ZMod 7) :
        PhaseFour.pair hω r z q *
            PhaseFour.pair hω s w q ^ 2 =
          PhaseFour.phase hω (r + (s + s)) (z * w ^ 2) q +
          2 * PhaseFour.phase hω r z q +
          PhaseFour.phase hω (r - (s + s))
            (z * (star w) ^ 2) q +
          PhaseFour.phase hω (-r + (s + s))
            (star z * w ^ 2) q +
          2 * PhaseFour.phase hω (-r) (star z) q +
          PhaseFour.phase hω (-r - (s + s))
            (star z * (star w) ^ 2) q := by
      rw [PhaseFour.pair, PhaseFour.pair_sq hω s w hw]
      calc
        (PhaseFour.phase hω r z q +
              PhaseFour.phase hω (-r) (star z) q) *
            (PhaseFour.phase hω (s + s) (w ^ 2) q + 2 +
              PhaseFour.phase hω (-(s + s)) ((star w) ^ 2) q) =
          PhaseFour.phase hω r z q *
              PhaseFour.phase hω (s + s) (w ^ 2) q +
            2 * PhaseFour.phase hω r z q +
            PhaseFour.phase hω r z q *
              PhaseFour.phase hω (-(s + s)) ((star w) ^ 2) q +
            PhaseFour.phase hω (-r) (star z) q *
              PhaseFour.phase hω (s + s) (w ^ 2) q +
            2 * PhaseFour.phase hω (-r) (star z) q +
            PhaseFour.phase hω (-r) (star z) q *
              PhaseFour.phase hω (-(s + s)) ((star w) ^ 2) q := by ring
        _ = _ := by
          rw [PhaseFour.phase_mul, PhaseFour.phase_mul,
            PhaseFour.phase_mul, PhaseFour.phase_mul]
          congr 2
          all_goals ring
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [PhaseFour.sum_phase, PhaseFour.sum_phase, PhaseFour.sum_phase,
      PhaseFour.sum_phase, PhaseFour.sum_phase, PhaseFour.sum_phase]
    have hA : r + (s + s) = 0 := by
      rw [hs]
      have h7 : (7 : ZMod 7) * r = 0 := by
        rw [show (7 : ZMod 7) = 0 by decide, zero_mul]
      linear_combination h7
    have hB : r - (s + s) ≠ 0 := by
      intro h
      apply h5r
      rw [hs] at h
      linear_combination -h
    have hC : -r + (s + s) ≠ 0 := by
      intro h
      apply h5r
      rw [hs] at h
      linear_combination h
    have hD : -r - (s + s) = 0 := by
      rw [hs]
      have h7 : (7 : ZMod 7) * r = 0 := by
        rw [show (7 : ZMod 7) = 0 by decide, zero_mul]
      linear_combination -h7
    rw [if_pos hA, if_neg hr0, if_neg hB, if_neg hC,
      if_neg (neg_ne_zero.mpr hr0), if_pos hD]
    ring
  change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s w q) ^ 3) = _
  simp_rw [show ∀ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s w q) ^ 3 =
      PhaseFour.pair hω r z q ^ 3 +
        3 * (PhaseFour.pair hω r z q ^ 2 *
          PhaseFour.pair hω s w q) +
        3 * (PhaseFour.pair hω r z q *
          PhaseFour.pair hω s w q ^ 2) +
        PhaseFour.pair hω s w q ^ 3 by
          intro q
          ring]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [hcube_r, hsq_mul, hmul_sq, hcube_s]
  ring

/-- Exact fourth-moment inequality for a ratio-three pair with the same
unit coefficient on both positive frequencies. -/
theorem same_coefficient_shifted_fourth_inequality_general
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0)
    (a : ℝ)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) z q + (a : ℂ)‖ <
        (76 : ℝ) / 33) :
    let t : ℝ := (z + star z).re
    196 + 28 * t ^ 2 - 16 * t ^ 4 +
          4 * a * (13 * t ^ 3 - 63 * t) +
          6 * a ^ 2 * (28 - 4 * t ^ 2) -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let s : ZMod 7 := r + r + r
  let X : ZMod 7 → ℂ := fun q =>
    PhaseFour.pair hω r z q + PhaseFour.pair hω s z q
  let x : ZMod 7 → ℝ := fun q => (X q).re
  let t : ℝ := (z + star z).re
  have hs : s = r + r + r := rfl
  have hs0 : s ≠ 0 := by
    intro h
    have hthree : (3 : ZMod 7) ≠ 0 := by decide
    exact hr0 ((mul_eq_zero.mp
      (show (3 : ZMod 7) * r = 0 by
        rw [hs] at h
        linear_combination h)).resolve_left hthree)
  have hXstar (q : ZMod 7) : star (X q) = X q := by
    dsimp only [X]
    rw [star_add, PhaseFour.star_pair, PhaseFour.star_pair]
  have hXeq (q : ZMod 7) : X q = ((x q : ℝ) : ℂ) := by
    have hstar := hXstar q
    change (starRingEnd ℂ) (X q) = X q at hstar
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have hpow_re (k : ℕ) (q : ZMod 7) :
      (X q ^ k).re = x q ^ k := by
    rw [hXeq]
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hsum_pow_re (k : ℕ) :
      (∑ q : ZMod 7, X q ^ k).re = ∑ q : ZMod 7, x q ^ k := by
    change Complex.reCLM (∑ q : ZMod 7, X q ^ k) =
      ∑ q : ZMod 7, x q ^ k
    rw [map_sum]
    simp only [Complex.reCLM_apply, hpow_re]
  have hsum_pair (u : ZMod 7) (v : ℂ) (hu : u ≠ 0) :
      ∑ q : ZMod 7, PhaseFour.pair hω u v q = 0 := by
    simp_rw [PhaseFour.pair]
    rw [Finset.sum_add_distrib, PhaseFour.sum_phase,
      PhaseFour.sum_phase, if_neg hu, if_neg (neg_ne_zero.mpr hu)]
    ring
  have hfirstC : ∑ q : ZMod 7, X q = 0 := by
    change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s z q)) = 0
    rw [Finset.sum_add_distrib, hsum_pair r z hr0,
      hsum_pair s z hs0]
    ring
  have hsecondC : ∑ q : ZMod 7, X q ^ 2 = 28 := by
    simpa only [X, s] using
      SevenPhase.sum_two_pair_sq_three hω r z z hz hz hr0
  have hprod : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hsum_sq :
      z ^ 2 + (star z) ^ 2 = (z + star z) ^ 2 - 2 := by
    calc
      z ^ 2 + (star z) ^ 2 =
          (z + star z) ^ 2 - 2 * (z * star z) := by ring
      _ = (z + star z) ^ 2 - 2 := by rw [hprod]; ring
  have hsum_cube :
      z ^ 3 + (star z) ^ 3 =
        (z + star z) ^ 3 - 3 * (z + star z) := by
    calc
      z ^ 3 + (star z) ^ 3 =
          (z + star z) ^ 3 -
            3 * (z * star z) * (z + star z) := by ring
      _ = (z + star z) ^ 3 - 3 * (z + star z) := by
        rw [hprod]
        ring
  have hthirdC : ∑ q : ZMod 7, X q ^ 3 =
      21 * ((z + star z) ^ 3 - 3 * (z + star z)) := by
    have h := sum_two_pair_cube_three hω r z z hz hz hr0
    change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s z q) ^ 3) =
          21 * ((z + star z) ^ 3 - 3 * (z + star z))
    rw [hs, h]
    rw [show z * z ^ 2 + star z * (star z) ^ 2 =
      z ^ 3 + (star z) ^ 3 by ring, hsum_cube]
  have hfourthC : ∑ q : ZMod 7, X q ^ 4 =
      196 + 28 * (z + star z) ^ 2 := by
    have h := SevenPhase.sum_two_pair_fourth_three
      hω r z z hz hz hr0
    change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s z q) ^ 4) =
          196 + 28 * (z + star z) ^ 2
    rw [hs, h]
    rw [show z ^ 3 * star z + (star z) ^ 3 * z =
      (z * star z) * (z ^ 2 + (star z) ^ 2) by ring,
      hprod, hsum_sq]
    ring
  have ht_real : z + star z = (t : ℂ) := by
    have hstar : star (z + star z) = z + star z := by
      rw [star_add, star_star]
      ring
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have ht_pow_re (k : ℕ) : (((t : ℂ) ^ k).re) = t ^ k := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hfirst_all : ∑ q : ZMod 7, x q = 0 := by
    calc
      ∑ q : ZMod 7, x q =
          (∑ q : ZMod 7, X q ^ 1).re := by
            simpa only [pow_one] using (hsum_pow_re 1).symm
      _ = (∑ q : ZMod 7, X q).re := by simp
      _ = 0 := by rw [hfirstC]; norm_num
  have hsecond_all : ∑ q : ZMod 7, x q ^ 2 = 28 := by
    calc
      ∑ q : ZMod 7, x q ^ 2 =
          (∑ q : ZMod 7, X q ^ 2).re := (hsum_pow_re 2).symm
      _ = (28 : ℂ).re := congrArg Complex.re hsecondC
      _ = 28 := by norm_num
  have hthird_all : ∑ q : ZMod 7, x q ^ 3 =
      21 * (t ^ 3 - 3 * t) := by
    calc
      ∑ q : ZMod 7, x q ^ 3 =
          (∑ q : ZMod 7, X q ^ 3).re := (hsum_pow_re 3).symm
      _ = (21 * ((z + star z) ^ 3 -
          3 * (z + star z)) : ℂ).re :=
        congrArg Complex.re hthirdC
      _ = 21 * (t ^ 3 - 3 * t) := by
        rw [ht_real]
        simp [Complex.mul_re, Complex.sub_re, ht_pow_re]
  have hfourth_all : ∑ q : ZMod 7, x q ^ 4 =
      196 + 28 * t ^ 2 := by
    calc
      ∑ q : ZMod 7, x q ^ 4 =
          (∑ q : ZMod 7, X q ^ 4).re := (hsum_pow_re 4).symm
      _ = (196 + 28 * (z + star z) ^ 2 : ℂ).re :=
        congrArg Complex.re hfourthC
      _ = 196 + 28 * t ^ 2 := by
        rw [ht_real]
        simp [Complex.add_re, Complex.mul_re, ht_pow_re]
  have hXzero : X 0 = 2 * (z + star z) := by
    simp [X, s, PhaseFour.pair, PhaseFour.phase]
    ring
  have hxzero : x 0 = 2 * t := by
    dsimp only [x]
    rw [hXzero, ht_real]
    norm_num
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hsplit (k : ℕ) :
      (∑ q ∈ E, x q ^ k) + x 0 ^ k =
        ∑ q : ZMod 7, x q ^ k := by
    simpa only [E] using Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ k) (Finset.mem_univ 0)
  have hfirst : ∑ q ∈ E, x q = -2 * t := by
    have h := hsplit 1
    simp only [pow_one, hxzero, hfirst_all] at h
    linarith
  have hsecond : ∑ q ∈ E, x q ^ 2 = 28 - 4 * t ^ 2 := by
    have h := hsplit 2
    rw [hxzero, hsecond_all] at h
    nlinarith
  have hthird : ∑ q ∈ E, x q ^ 3 =
      13 * t ^ 3 - 63 * t := by
    have h := hsplit 3
    rw [hxzero, hthird_all] at h
    nlinarith
  have hfourth : ∑ q ∈ E, x q ^ 4 =
      196 + 28 * t ^ 2 - 16 * t ^ 4 := by
    have h := hsplit 4
    rw [hxzero, hfourth_all] at h
    linarith
  have hupperR : ∀ q : ZMod 7, q ≠ 0 →
      |x q + a| < (76 : ℝ) / 33 := by
    intro q hq
    have h := hupper q hq
    change ‖X q + (a : ℂ)‖ < (76 : ℝ) / 33 at h
    rw [hXeq q] at h
    have hadd :
        ((x q : ℂ) + (a : ℂ)) = (((x q + a : ℝ) : ℂ)) := by norm_num
    rw [hadd, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hbound :=
    shifted_fourth_bound x a (-2 * t) (28 - 4 * t ^ 2)
      (13 * t ^ 3 - 63 * t) (196 + 28 * t ^ 2 - 16 * t ^ 4)
      (by simpa only [E] using hfirst)
      (by simpa only [E] using hsecond)
      (by simpa only [E] using hthird)
      (by simpa only [E] using hfourth) hupperR
  dsimp only
  convert hbound using 1 <;> ring

/-- The ratio-three fourth-moment inequality specialized to unit chord. -/
theorem same_coefficient_shifted_fourth_inequality
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0)
    (htrace : (z + star z) ^ 2 = 3)
    (a : ℝ)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) z q + (a : ℂ)‖ <
        (76 : ℝ) / 33) :
    let t : ℝ := (z + star z).re
    136 - 96 * a * t + 96 * a ^ 2 -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (16 - 4 * a * t + 6 * a ^ 2) := by
  let t : ℝ := (z + star z).re
  have hgen :=
    same_coefficient_shifted_fourth_inequality_general
      hω r z hz hr0 a hupper
  change
    196 + 28 * t ^ 2 - 16 * t ^ 4 +
          4 * a * (13 * t ^ 3 - 63 * t) +
          6 * a ^ 2 * (28 - 4 * t ^ 2) -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) at hgen
  have ht_real : z + star z = (t : ℂ) := by
    have hstar : star (z + star z) = z + star z := by
      rw [star_add, star_star]
      ring
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have ht_sq : t ^ 2 = 3 := by
    have htC : ((t : ℂ) : ℂ) ^ 2 = 3 := by
      rw [← ht_real]
      exact htrace
    have htRe := congrArg Complex.re htC
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at htRe
    norm_num at htRe
    simpa only [pow_two] using htRe
  have ht_cube : t ^ 3 = 3 * t := by
    rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]
    ring
  have ht_fourth : t ^ 4 = 9 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
    norm_num
  change
    136 - 96 * a * t + 96 * a ^ 2 -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (16 - 4 * a * t + 6 * a ^ 2)
  rw [ht_sq, ht_cube, ht_fourth] at hgen
  ring_nf at hgen ⊢
  exact hgen

/-- Exact fourth-moment inequality for a ratio-three pair whose second
coefficient is the conjugate of the first. -/
theorem conjugate_coefficient_shifted_fourth_inequality_general
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0)
    (a : ℝ)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) (star z) q + (a : ℂ)‖ <
        (76 : ℝ) / 33) :
    let t : ℝ := (z + star z).re
    308 - 112 * t ^ 2 + 12 * t ^ 4 +
          4 * a * (21 * t - 8 * t ^ 3) +
          6 * a ^ 2 * (28 - 4 * t ^ 2) -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let s : ZMod 7 := r + r + r
  let X : ZMod 7 → ℂ := fun q =>
    PhaseFour.pair hω r z q +
      PhaseFour.pair hω s (star z) q
  let x : ZMod 7 → ℝ := fun q => (X q).re
  let t : ℝ := (z + star z).re
  have hs : s = r + r + r := rfl
  have hs0 : s ≠ 0 := by
    intro h
    have hthree : (3 : ZMod 7) ≠ 0 := by decide
    exact hr0 ((mul_eq_zero.mp
      (show (3 : ZMod 7) * r = 0 by
        rw [hs] at h
        linear_combination h)).resolve_left hthree)
  have hXstar (q : ZMod 7) : star (X q) = X q := by
    dsimp only [X]
    rw [star_add, PhaseFour.star_pair, PhaseFour.star_pair]
  have hXeq (q : ZMod 7) : X q = ((x q : ℝ) : ℂ) := by
    have hstar := hXstar q
    change (starRingEnd ℂ) (X q) = X q at hstar
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have hpow_re (k : ℕ) (q : ZMod 7) :
      (X q ^ k).re = x q ^ k := by
    rw [hXeq]
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hsum_pow_re (k : ℕ) :
      (∑ q : ZMod 7, X q ^ k).re = ∑ q : ZMod 7, x q ^ k := by
    change Complex.reCLM (∑ q : ZMod 7, X q ^ k) =
      ∑ q : ZMod 7, x q ^ k
    rw [map_sum]
    simp only [Complex.reCLM_apply, hpow_re]
  have hsum_pair (u : ZMod 7) (v : ℂ) (hu : u ≠ 0) :
      ∑ q : ZMod 7, PhaseFour.pair hω u v q = 0 := by
    simp_rw [PhaseFour.pair]
    rw [Finset.sum_add_distrib, PhaseFour.sum_phase,
      PhaseFour.sum_phase, if_neg hu, if_neg (neg_ne_zero.mpr hu)]
    ring
  have hfirstC : ∑ q : ZMod 7, X q = 0 := by
    change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s (star z) q)) = 0
    rw [Finset.sum_add_distrib, hsum_pair r z hr0,
      hsum_pair s (star z) hs0]
    ring
  have hsecondC : ∑ q : ZMod 7, X q ^ 2 = 28 := by
    simpa only [X, s] using
      SevenPhase.sum_two_pair_sq_three hω r z (star z) hz
        (by
          rw [Complex.normSq_eq_norm_sq, norm_star,
            ← Complex.normSq_eq_norm_sq, hz])
        hr0
  have hthirdC : ∑ q : ZMod 7, X q ^ 3 =
      21 * (z + star z) := by
    simpa only [X, s] using
      SevenPhase.sum_two_pair_cube_three_star hω r z hz hr0
  have hprod : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hsum_sq :
      z ^ 2 + (star z) ^ 2 = (z + star z) ^ 2 - 2 := by
    calc
      z ^ 2 + (star z) ^ 2 =
          (z + star z) ^ 2 - 2 * (z * star z) := by ring
      _ = (z + star z) ^ 2 - 2 := by rw [hprod]; ring
  have hsum_fourth :
      z ^ 4 + (star z) ^ 4 =
        (z + star z) ^ 4 - 4 * (z + star z) ^ 2 + 2 := by
    calc
      z ^ 4 + (star z) ^ 4 =
          (z ^ 2 + (star z) ^ 2) ^ 2 -
            2 * (z * star z) ^ 2 := by ring
      _ = (z + star z) ^ 4 -
          4 * (z + star z) ^ 2 + 2 := by rw [hsum_sq, hprod]; ring
  have hfourthC : ∑ q : ZMod 7, X q ^ 4 =
      308 - 112 * (z + star z) ^ 2 +
        28 * (z + star z) ^ 4 := by
    have h := SevenPhase.sum_two_pair_fourth_three hω r z (star z) hz
      (by
        rw [Complex.normSq_eq_norm_sq, norm_star,
          ← Complex.normSq_eq_norm_sq, hz])
      hr0
    change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s (star z) q) ^ 4) =
          308 - 112 * (z + star z) ^ 2 +
            28 * (z + star z) ^ 4
    rw [hs, h]
    simp only [star_star]
    rw [show z ^ 3 * z + (star z) ^ 3 * star z =
      z ^ 4 + (star z) ^ 4 by ring, hsum_fourth]
    ring
  have ht_real : z + star z = (t : ℂ) := by
    have hstar : star (z + star z) = z + star z := by
      rw [star_add, star_star]
      ring
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have ht_pow_re (k : ℕ) : (((t : ℂ) ^ k).re) = t ^ k := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hfirst_all : ∑ q : ZMod 7, x q = 0 := by
    calc
      ∑ q : ZMod 7, x q =
          (∑ q : ZMod 7, X q ^ 1).re := by
            simpa only [pow_one] using (hsum_pow_re 1).symm
      _ = (∑ q : ZMod 7, X q).re := by simp
      _ = 0 := by rw [hfirstC]; norm_num
  have hsecond_all : ∑ q : ZMod 7, x q ^ 2 = 28 := by
    calc
      ∑ q : ZMod 7, x q ^ 2 =
          (∑ q : ZMod 7, X q ^ 2).re := (hsum_pow_re 2).symm
      _ = (28 : ℂ).re := congrArg Complex.re hsecondC
      _ = 28 := by norm_num
  have hthird_all : ∑ q : ZMod 7, x q ^ 3 = 21 * t := by
    calc
      ∑ q : ZMod 7, x q ^ 3 =
          (∑ q : ZMod 7, X q ^ 3).re := (hsum_pow_re 3).symm
      _ = (21 * (z + star z) : ℂ).re :=
        congrArg Complex.re hthirdC
      _ = 21 * t := by rw [ht_real]; norm_num
  have hfourth_all : ∑ q : ZMod 7, x q ^ 4 =
      308 - 112 * t ^ 2 + 28 * t ^ 4 := by
    calc
      ∑ q : ZMod 7, x q ^ 4 =
          (∑ q : ZMod 7, X q ^ 4).re := (hsum_pow_re 4).symm
      _ = (308 - 112 * (z + star z) ^ 2 +
          28 * (z + star z) ^ 4 : ℂ).re :=
        congrArg Complex.re hfourthC
      _ = 308 - 112 * t ^ 2 + 28 * t ^ 4 := by
        rw [ht_real]
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re, ht_pow_re]
  have hXzero : X 0 = 2 * (z + star z) := by
    simp [X, s, PhaseFour.pair, PhaseFour.phase]
    ring
  have hxzero : x 0 = 2 * t := by
    dsimp only [x]
    rw [hXzero, ht_real]
    norm_num
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hsplit (k : ℕ) :
      (∑ q ∈ E, x q ^ k) + x 0 ^ k =
        ∑ q : ZMod 7, x q ^ k := by
    simpa only [E] using Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ k) (Finset.mem_univ 0)
  have hfirst : ∑ q ∈ E, x q = -2 * t := by
    have h := hsplit 1
    simp only [pow_one, hxzero, hfirst_all] at h
    linarith
  have hsecond : ∑ q ∈ E, x q ^ 2 = 28 - 4 * t ^ 2 := by
    have h := hsplit 2
    rw [hxzero, hsecond_all] at h
    nlinarith
  have hthird : ∑ q ∈ E, x q ^ 3 = 21 * t - 8 * t ^ 3 := by
    have h := hsplit 3
    rw [hxzero, hthird_all] at h
    linarith
  have hfourth : ∑ q ∈ E, x q ^ 4 =
      308 - 112 * t ^ 2 + 12 * t ^ 4 := by
    have h := hsplit 4
    rw [hxzero, hfourth_all] at h
    linarith
  have hupperR : ∀ q : ZMod 7, q ≠ 0 →
      |x q + a| < (76 : ℝ) / 33 := by
    intro q hq
    have h := hupper q hq
    change ‖X q + (a : ℂ)‖ < (76 : ℝ) / 33 at h
    rw [hXeq q] at h
    have hadd :
        ((x q : ℂ) + (a : ℂ)) = (((x q + a : ℝ) : ℂ)) := by norm_num
    rw [hadd, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hbound :=
    shifted_fourth_bound x a (-2 * t) (28 - 4 * t ^ 2)
      (21 * t - 8 * t ^ 3) (308 - 112 * t ^ 2 + 12 * t ^ 4)
      (by simpa only [E] using hfirst)
      (by simpa only [E] using hsecond)
      (by simpa only [E] using hthird)
      (by simpa only [E] using hfourth) hupperR
  dsimp only
  convert hbound using 1 <;> ring

/-- A real translate of the exceptional two-pair seven-frequency pattern
cannot have all six nonzero Fourier values below the target house bound. -/
theorem no_shifted_three_frequency_bounds_of_trace_sq_three
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0)
    (a : ℝ) (htrace : (z + star z) ^ 2 = 3)
    (ha : a ^ 2 = 1 ∨ a ^ 2 = 3)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) (star z) q + (a : ℂ)‖ <
        (76 : ℝ) / 33) :
    False := by
  let t : ℝ := (z + star z).re
  have hgen :=
    conjugate_coefficient_shifted_fourth_inequality_general
      hω r z hz hr0 a hupper
  change
    308 - 112 * t ^ 2 + 12 * t ^ 4 +
          4 * a * (21 * t - 8 * t ^ 3) +
          6 * a ^ 2 * (28 - 4 * t ^ 2) -
          8 * a ^ 3 * t + 6 * a ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (28 - 4 * t ^ 2 - 4 * a * t + 6 * a ^ 2) at hgen
  have ht_real : z + star z = (t : ℂ) := by
    have hstar : star (z + star z) = z + star z := by
      rw [star_add, star_star]
      ring
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have ht_sq : t ^ 2 = 3 := by
    have htC : ((t : ℂ) : ℂ) ^ 2 = 3 := by
      rw [← ht_real]
      exact htrace
    have htRe := congrArg Complex.re htC
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at htRe
    norm_num at htRe
    simpa only [pow_two] using htRe
  have ht_cube : t ^ 3 = 3 * t := by
    rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]
    ring
  have ht_fourth : t ^ 4 = 9 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
    norm_num
  rw [ht_sq, ht_cube, ht_fourth] at hgen
  have hineq :
      80 - 12 * a * t + 96 * a ^ 2 -
            8 * a ^ 3 * t + 6 * a ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 *
          (16 - 4 * a * t + 6 * a ^ 2) := by
    ring_nf at hgen ⊢
    exact hgen
  rcases ha with ha | ha
  · have hat : (a * t) ^ 2 = 3 := by
      rw [mul_pow, ha, ht_sq, one_mul]
    have hat_lower : -2 < a * t := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t + 2)]
    have hat_upper : a * t < 2 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t - 2)]
    have ha3 : a ^ 3 = a := by
      rw [show a ^ 3 = a * a ^ 2 by ring, ha, mul_one]
    have ha4 : a ^ 4 = 1 := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
      norm_num
    rw [ha, ha3, ha4] at hineq
    norm_num at hineq
    nlinarith
  · have hat : (a * t) ^ 2 = 9 := by
      rw [mul_pow, ha, ht_sq]
      norm_num
    have hat_lower : -4 < a * t := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t + 4)]
    have hat_upper : a * t < 4 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (a * t - 4)]
    have ha3 : a ^ 3 = 3 * a := by
      rw [show a ^ 3 = a * a ^ 2 by ring, ha]
      ring
    have ha4 : a ^ 4 = 9 := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
      norm_num
    rw [ha, ha3, ha4] at hineq
    norm_num at hineq
    nlinarith

end Submission.SmallSevenPairPhase
