import Submission.PhaseFour

namespace Submission.SevenPhase

open scoped ZMod

set_option maxHeartbeats 1000000

private lemma algebraic_fourth_gap
    (q r U u C : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ (3 : ℝ) / 4)
    (hU : U = 8 * q ^ 2 - 8 * q + 1)
    (hu : u = 2 * r - 1)
    (hC : -1 + (U + u) ^ 2 / 2 ≤ C) :
    0 < 77 + 42 * C + 64 * (q * r) - 192 * (q * r) ^ 2 := by
  let t : ℝ := q * r
  have ht₀ : 0 ≤ t := mul_nonneg hq₀ hr₀
  have ht₁ : t ≤ (3 : ℝ) / 4 := by
    calc
      t = q * r := rfl
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hq₁ hr₀
      _ ≤ (3 : ℝ) / 4 := by simpa using hr₁
  have hlower :
      35 + 21 * (U + u) ^ 2 + 64 * t - 192 * t ^ 2 ≤
        77 + 42 * C + 64 * t - 192 * t ^ 2 := by
    nlinarith
  by_cases ht : t < (5 : ℝ) / 8
  · have hplus : 0 < t + (7 : ℝ) / 24 := by positivity
    have hbase : 0 < 35 + 64 * t - 192 * t ^ 2 := by
      have hprod :
          (t - (5 : ℝ) / 8) * (t + (7 : ℝ) / 24) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr ht) hplus
      nlinarith
    nlinarith [sq_nonneg (U + u)]
  · push Not at ht
    have hq : (5 : ℝ) / 6 ≤ q := by
      have hqr :
          q * r ≤ q * ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hr₁ hq₀
      dsimp only [t] at ht
      nlinarith
    let δ : ℝ := t - (5 : ℝ) / 8
    let L : ℝ := (7 : ℝ) / 18 + (64 : ℝ) / 9 * δ
    have hδ₀ : 0 ≤ δ := by
      dsimp only [δ]
      linarith
    have hcoeff : 36 - 128 * q ≤ 0 := by nlinarith
    have hrect :
        0 ≤ 144 * q ^ 2 - 144 * q + 36 * r - 128 * q * r + 73 := by
      have hmul :
          (36 - 128 * q) * ((3 : ℝ) / 4) ≤
            (36 - 128 * q) * r :=
        mul_le_mul_of_nonpos_left hr₁ hcoeff
      nlinarith [sq_nonneg (6 * q - 5)]
    have hUL : L ≤ U + u := by
      dsimp only [L, δ, t]
      rw [hU, hu]
      nlinarith
    have hL₀ : 0 < L := by
      dsimp only [L]
      positivity
    have hUL₀ : 0 < U + u := hL₀.trans_le hUL
    have hsq : L ^ 2 ≤ (U + u) ^ 2 := by nlinarith
    have hquadratic :
        0 < 114688 * δ ^ 2 - 9056 * δ + 343 := by
      nlinarith [sq_nonneg (114688 * δ - 4528)]
    have hL :
        200 * δ < 21 * L ^ 2 := by
      dsimp only [L]
      nlinarith
    have hfactor :
        192 * δ * (t + (7 : ℝ) / 24) ≤ 200 * δ := by
      have hsum : t + (7 : ℝ) / 24 ≤ (25 : ℝ) / 24 := by
        linarith
      nlinarith
    have hbase :
        35 + 64 * t - 192 * t ^ 2 =
          -192 * δ * (t + (7 : ℝ) / 24) := by
      dsimp only [δ]
      ring
    have hleft :
        35 + 21 * (U + u) ^ 2 + 64 * t - 192 * t ^ 2 =
          21 * (U + u) ^ 2 + (35 + 64 * t - 192 * t ^ 2) := by
      ring
    rw [hleft, hbase] at hlower
    change 0 < 77 + 42 * C + 64 * t - 192 * t ^ 2
    nlinarith

lemma two_cos_fourth_gap_of_cos_sq_half_le
    (a b : ℝ)
    (hD : Real.cos ((a - b) / 2) ^ 2 ≤ (3 : ℝ) / 4) :
    16 * (28 - (2 * Real.cos a + 2 * Real.cos b) ^ 2) <
      3 * (252 + 56 * Real.cos (a + 3 * b) -
        (2 * Real.cos a + 2 * Real.cos b) ^ 4) := by
  let A : ℝ := (a + b) / 2
  let D : ℝ := (a - b) / 2
  let q : ℝ := Real.cos A ^ 2
  let r : ℝ := Real.cos D ^ 2
  let U : ℝ := Real.cos (4 * A)
  let V : ℝ := Real.sin (4 * A)
  let u : ℝ := Real.cos (2 * D)
  let v : ℝ := Real.sin (2 * D)
  let C : ℝ := Real.cos (4 * A - 2 * D)
  have hq₀ : 0 ≤ q := by positivity
  have hr₀ : 0 ≤ r := by positivity
  have hq₁ : q ≤ 1 := by
    have htrig := Real.sin_sq_add_cos_sq A
    dsimp only [q]
    nlinarith [sq_nonneg (Real.sin A)]
  have hr₁ : r ≤ (3 : ℝ) / 4 := by simpa only [r, D] using hD
  have hU : U = 8 * q ^ 2 - 8 * q + 1 := by
    dsimp only [U, q]
    rw [show 4 * A = 2 * (2 * A) by ring,
      Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hu : u = 2 * r - 1 := by
    dsimp only [u, r]
    rw [Real.cos_two_mul]
  have hUV : U ^ 2 + V ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq (4 * A)
    dsimp only [U, V]
    nlinarith
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq (2 * D)
    dsimp only [u, v]
    nlinarith
  have hCeq : C = U * u + V * v := by
    dsimp only [C, U, V, u, v]
    rw [Real.cos_sub]
  have hC :
      -1 + (U + u) ^ 2 / 2 ≤ C := by
    rw [hCeq]
    nlinarith [sq_nonneg (V + v)]
  have hgap :=
    algebraic_fourth_gap q r U u C hq₀ hq₁ hr₀ hr₁ hU hu hC
  have hsum :
      2 * Real.cos a + 2 * Real.cos b =
        4 * Real.cos A * Real.cos D := by
    have ha : a = A + D := by dsimp only [A, D]; ring
    have hb : b = A - D := by dsimp only [A, D]; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    ring
  have hangle : a + 3 * b = 4 * A - 2 * D := by
    dsimp only [A, D]
    ring
  rw [hsum, hangle]
  change 16 * (28 - (4 * Real.cos A * Real.cos D) ^ 2) <
    3 * (252 + 56 * C - (4 * Real.cos A * Real.cos D) ^ 4)
  dsimp only [q, r] at hgap
  nlinarith

lemma unit_fourth_gap_of_one_le_normSq_sub_star
    {z w : ℂ}
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hdist : 1 ≤ Complex.normSq (z - star w)) :
    16 * (28 - (z + star z + (w + star w)).re ^ 2) <
      3 * (252 +
        28 * (z ^ 3 * star w + (star z) ^ 3 * w).re -
        (z + star z + (w + star w)).re ^ 4) := by
  let a : ℝ := Complex.arg z
  let b : ℝ := Complex.arg w
  have hznorm_sq : ‖z‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hz
  have hwnorm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  have hznorm : ‖z‖ = 1 := by
    nlinarith [norm_nonneg z]
  have hwnorm : ‖w‖ = 1 := by
    nlinarith [norm_nonneg w]
  have hzpolar : z = Complex.exp ((a : ℂ) * Complex.I) := by
    calc
      z = (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = Complex.exp ((a : ℂ) * Complex.I) := by rw [hznorm]; simp [a]
  have hwpolar : w = Complex.exp ((b : ℂ) * Complex.I) := by
    calc
      w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      _ = Complex.exp ((b : ℂ) * Complex.I) := by rw [hwnorm]; simp [b]
  have hstar_exp (t : ℝ) :
      star (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp ((-t : ℝ) * Complex.I) := by
    change (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hleft :
      (z + star z + (w + star w)).re =
        2 * Real.cos a + 2 * Real.cos b := by
    rw [hzpolar, hwpolar, hstar_exp, hstar_exp]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hprod :
      z ^ 3 * star w =
        Complex.exp (((3 * a - b : ℝ) : ℂ) * Complex.I) := by
    rw [hzpolar, hwpolar, hstar_exp, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hconj : (star z) ^ 3 * w = star (z ^ 3 * star w) := by
    rw [star_mul, star_pow, star_star]
    ring
  have hright :
      (z ^ 3 * star w + (star z) ^ 3 * w).re =
        2 * Real.cos (3 * a - b) := by
    rw [hconj, hprod, hstar_exp]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hzw :
      (z * w).re = Real.cos (a + b) := by
    rw [hzpolar, hwpolar, ← Complex.exp_add]
    rw [show
      (a : ℂ) * Complex.I + (b : ℂ) * Complex.I =
        ((a + b : ℝ) : ℂ) * Complex.I by
          push_cast
          ring]
    exact Complex.exp_ofReal_mul_I_re (a + b)
  have hwstar : Complex.normSq (star w) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_star,
      ← Complex.normSq_eq_norm_sq, hw]
  have hdist_eq :
      Complex.normSq (z - star w) = 2 - 2 * Real.cos (a + b) := by
    rw [Complex.normSq_sub, hz, hwstar]
    have hss : (starRingEnd ℂ) (star w) = w := star_star w
    rw [hss]
    rw [hzw]
    ring
  have hcos :
      Real.cos (a + b) =
        2 * Real.cos ((a + b) / 2) ^ 2 - 1 := by
    calc
      Real.cos (a + b) =
          Real.cos (2 * ((a + b) / 2)) := by congr 1; ring
      _ = 2 * Real.cos ((a + b) / 2) ^ 2 - 1 := by
        rw [Real.cos_two_mul]
  have hD :
      Real.cos ((b - -a) / 2) ^ 2 ≤ (3 : ℝ) / 4 := by
    rw [show b - -a = a + b by ring]
    rw [hdist_eq, hcos] at hdist
    nlinarith
  have hgap := two_cos_fourth_gap_of_cos_sq_half_le b (-a) hD
  rw [hleft, hright]
  have hangle :
      Real.cos (b + 3 * -a) = Real.cos (3 * a - b) := by
    rw [show b + 3 * -a = -(3 * a - b) by ring, Real.cos_neg]
  rw [hangle] at hgap
  convert hgap using 1
  · rw [Real.cos_neg]
    ring
  · rw [Real.cos_neg]
    ring

theorem sum_two_pair_fourth_three
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0) :
    ∑ q : ZMod 7,
        (PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) w q) ^ 4 =
      252 + 28 * (z ^ 3 * star w + (star z) ^ 3 * w) := by
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let s : ZMod 7 := r + r + r
  have hs : s = r + r + r := rfl
  have hmul (k : ZMod 7) (hk : k ≠ 0) : k * r ≠ 0 :=
    mul_ne_zero hk hr0
  have h2r : r + r ≠ 0 := by
    intro h
    exact hmul 2 (by decide) (by linear_combination h)
  have h4r : r + r + r + r ≠ 0 := by
    intro h
    exact hmul 4 (by decide) (by linear_combination h)
  have hs0 : s ≠ 0 := by
    intro h
    exact hmul 3 (by decide) (by rw [hs] at h; linear_combination h)
  have h2s : s + s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hs0
      (by linear_combination h)
  have h4s : s + s + s + s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (4 : ZMod 7) ≠ 0) hs0
      (by linear_combination h)
  have hplus : r + s ≠ 0 := by
    intro h
    exact hmul 4 (by decide) (by rw [hs] at h; linear_combination h)
  have hminus : r - s ≠ 0 := by
    intro h
    apply h2r
    rw [hs] at h
    linear_combination -h
  have h2plus : r + r + (s + s) ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hplus
      (by linear_combination h)
  have h2minus : r + r - (s + s) ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hminus
      (by linear_combination h)
  have hcube :
      (∑ q : ZMod 7,
          PhaseFour.pair hω r z q ^ 3 *
            PhaseFour.pair hω s w q) =
        7 * (z ^ 3 * star w + (star z) ^ 3 * w) := by
    rw [PhaseFour.sum_pair_cube_mul_pair hω r s z w hz hplus hminus]
    have hA : r + r + r + s ≠ 0 := by
      intro h
      exact hmul 6 (by decide) (by rw [hs] at h; linear_combination h)
    have hB : r + r + r - s = 0 := by rw [hs]; ring
    have hC : -(r + r + r) + s = 0 := by rw [hs]; ring
    have hD : -(r + r + r) - s ≠ 0 := by
      intro h
      apply hA
      linear_combination -h
    rw [if_neg hA, if_pos hB, if_pos hC, if_neg hD]
    ring
  have hcube_swap :
      (∑ q : ZMod 7,
          PhaseFour.pair hω r z q *
            PhaseFour.pair hω s w q ^ 3) = 0 := by
    have hswap :
        (∑ q : ZMod 7,
            PhaseFour.pair hω r z q *
              PhaseFour.pair hω s w q ^ 3) =
          ∑ q : ZMod 7,
            PhaseFour.pair hω s w q ^ 3 *
              PhaseFour.pair hω r z q := by
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hswap, PhaseFour.sum_pair_cube_mul_pair
      hω s r w z hw (by simpa only [add_comm] using hplus) (by
        intro h
        apply hminus
        linear_combination -h)]
    have hA : s + s + s + r ≠ 0 := by
      rw [show s + s + s + r = s by
        rw [hs]
        have h7 : (7 : ZMod 7) * r = 0 := by
          rw [show (7 : ZMod 7) = 0 by decide, zero_mul]
        linear_combination h7]
      exact hs0
    have hB : s + s + s - r ≠ 0 := by
      intro h
      apply h2plus
      rw [hs] at h ⊢
      linear_combination h
    have hC : -(s + s + s) + r ≠ 0 := by
      intro h
      apply hB
      linear_combination -h
    have hD : -(s + s + s) - r ≠ 0 := by
      intro h
      apply hA
      linear_combination -h
    rw [if_neg hA, if_neg hB, if_neg hC, if_neg hD]
    simp
  change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q + PhaseFour.pair hω s w q) ^ 4) = _
  simp_rw [show ∀ q : ZMod 7,
      (PhaseFour.pair hω r z q + PhaseFour.pair hω s w q) ^ 4 =
        PhaseFour.pair hω r z q ^ 4 +
        4 * (PhaseFour.pair hω r z q ^ 3 *
          PhaseFour.pair hω s w q) +
        6 * (PhaseFour.pair hω r z q ^ 2 *
          PhaseFour.pair hω s w q ^ 2) +
        4 * (PhaseFour.pair hω r z q *
          PhaseFour.pair hω s w q ^ 3) +
        PhaseFour.pair hω s w q ^ 4 by
          intro q
          ring]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [PhaseFour.sum_pair_fourth hω r z hz h2r h4r,
    hcube,
    PhaseFour.sum_pair_sq_mul_pair_sq hω r s z w hz hw
      h2r h2s h2plus h2minus,
    hcube_swap,
    PhaseFour.sum_pair_fourth hω s w hw h2s h4s]
  ring

theorem sum_two_pair_sq_three
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0) :
    ∑ q : ZMod 7,
        (PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) w q) ^ 2 = 28 := by
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let s : ZMod 7 := r + r + r
  have hs : s = r + r + r := rfl
  have h2r : r + r ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hr0
      (by linear_combination h)
  have hs0 : s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (3 : ZMod 7) ≠ 0) hr0
      (by rw [hs] at h; linear_combination h)
  have h2s : s + s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (2 : ZMod 7) ≠ 0) hs0
      (by linear_combination h)
  have hplus : r + s ≠ 0 := by
    intro h
    exact mul_ne_zero (by decide : (4 : ZMod 7) ≠ 0) hr0
      (by rw [hs] at h; linear_combination h)
  have hminus : r - s ≠ 0 := by
    intro h
    apply h2r
    rw [hs] at h
    linear_combination -h
  change (∑ q : ZMod 7,
    (PhaseFour.pair hω r z q + PhaseFour.pair hω s w q) ^ 2) = 28
  convert
    PhaseFour.sum_two_pair_sq hω r s z w hz hw h2r h2s hplus hminus using 1
  norm_num

theorem sum_two_pair_cube_three_star
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0) :
    ∑ q : ZMod 7,
        (PhaseFour.pair hω r z q +
          PhaseFour.pair hω (r + r + r) (star z) q) ^ 3 =
      21 * (z + star z) := by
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
  have hzstar : Complex.normSq (star z) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_star,
      ← Complex.normSq_eq_norm_sq, hz]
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
      (∑ q : ZMod 7, PhaseFour.pair hω s (star z) q ^ 3) = 0 := by
    simp_rw [PhaseFour.pair_cube hω s (star z) hzstar]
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
            PhaseFour.pair hω s (star z) q) = 0 := by
    have hpoint (q : ZMod 7) :
        PhaseFour.pair hω r z q ^ 2 *
            PhaseFour.pair hω s (star z) q =
          PhaseFour.phase hω (r + r + s) (z ^ 2 * star z) q +
          PhaseFour.phase hω (r + r - s) (z ^ 2 * z) q +
          2 * PhaseFour.phase hω s (star z) q +
          2 * PhaseFour.phase hω (-s) z q +
          PhaseFour.phase hω (-(r + r) + s)
            ((star z) ^ 2 * star z) q +
          PhaseFour.phase hω (-(r + r) - s)
            ((star z) ^ 2 * z) q := by
      rw [PhaseFour.pair_sq hω r z hz, PhaseFour.pair]
      simp only [star_star]
      calc
        (PhaseFour.phase hω (r + r) (z ^ 2) q + 2 +
              PhaseFour.phase hω (-(r + r)) ((star z) ^ 2) q) *
            (PhaseFour.phase hω s (star z) q +
              PhaseFour.phase hω (-s) z q) =
          PhaseFour.phase hω (r + r) (z ^ 2) q *
              PhaseFour.phase hω s (star z) q +
            PhaseFour.phase hω (r + r) (z ^ 2) q *
              PhaseFour.phase hω (-s) z q +
            2 * PhaseFour.phase hω s (star z) q +
            2 * PhaseFour.phase hω (-s) z q +
            PhaseFour.phase hω (-(r + r)) ((star z) ^ 2) q *
              PhaseFour.phase hω s (star z) q +
            PhaseFour.phase hω (-(r + r)) ((star z) ^ 2) q *
              PhaseFour.phase hω (-s) z q := by ring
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
            PhaseFour.pair hω s (star z) q ^ 2) =
        7 * (z + star z) := by
    have hpoint (q : ZMod 7) :
        PhaseFour.pair hω r z q *
            PhaseFour.pair hω s (star z) q ^ 2 =
          PhaseFour.phase hω (r + (s + s))
              (z * (star z) ^ 2) q +
          2 * PhaseFour.phase hω r z q +
          PhaseFour.phase hω (r - (s + s)) (z * z ^ 2) q +
          PhaseFour.phase hω (-r + (s + s))
              (star z * (star z) ^ 2) q +
          2 * PhaseFour.phase hω (-r) (star z) q +
          PhaseFour.phase hω (-r - (s + s)) (star z * z ^ 2) q := by
      rw [PhaseFour.pair, PhaseFour.pair_sq hω s (star z) hzstar]
      simp only [star_star]
      calc
        (PhaseFour.phase hω r z q +
              PhaseFour.phase hω (-r) (star z) q) *
            (PhaseFour.phase hω (s + s) ((star z) ^ 2) q + 2 +
              PhaseFour.phase hω (-(s + s)) (z ^ 2) q) =
          PhaseFour.phase hω r z q *
              PhaseFour.phase hω (s + s) ((star z) ^ 2) q +
            2 * PhaseFour.phase hω r z q +
            PhaseFour.phase hω r z q *
              PhaseFour.phase hω (-(s + s)) (z ^ 2) q +
            PhaseFour.phase hω (-r) (star z) q *
              PhaseFour.phase hω (s + s) ((star z) ^ 2) q +
            2 * PhaseFour.phase hω (-r) (star z) q +
            PhaseFour.phase hω (-r) (star z) q *
              PhaseFour.phase hω (-(s + s)) (z ^ 2) q := by ring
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
    have hprod := PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
    have hz_left : z * (star z) ^ 2 = star z := by
      calc
        z * (star z) ^ 2 = (z * star z) * star z := by ring
        _ = star z := by rw [hprod, one_mul]
    have hz_right : star z * z ^ 2 = z := by
      calc
        star z * z ^ 2 = (z * star z) * z := by ring
        _ = z := by rw [hprod, one_mul]
    rw [hz_left, hz_right]
    ring
  change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s (star z) q) ^ 3) = _
  simp_rw [show ∀ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s (star z) q) ^ 3 =
      PhaseFour.pair hω r z q ^ 3 +
        3 * (PhaseFour.pair hω r z q ^ 2 *
          PhaseFour.pair hω s (star z) q) +
        3 * (PhaseFour.pair hω r z q *
          PhaseFour.pair hω s (star z) q ^ 2) +
        PhaseFour.pair hω s (star z) q ^ 3 by
          intro q
          ring]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [hcube_r, hsq_mul, hmul_sq, hcube_s]
  ring

theorem no_three_frequency_bounds_of_trace_sq_three
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0)
    (htrace : (z + star z) ^ 2 = 3)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) (star z) q‖ <
          (76 : ℝ) / 33) :
    False := by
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
    norm_cast
  have hsum_pow_re (k : ℕ) :
      (∑ q : ZMod 7, X q ^ k).re = ∑ q : ZMod 7, x q ^ k := by
    change Complex.reCLM (∑ q : ZMod 7, X q ^ k) = _
    rw [map_sum]
    simp only [Complex.reCLM_apply, hpow_re]
  have hsum_pair
      (u : ZMod 7) (v : ℂ) (hu : u ≠ 0) :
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
      sum_two_pair_sq_three hω r z (star z) hz
        (by
          rw [Complex.normSq_eq_norm_sq, norm_star,
            ← Complex.normSq_eq_norm_sq, hz])
        hr0
  have hthirdC : ∑ q : ZMod 7, X q ^ 3 =
      21 * (z + star z) := by
    simpa only [X, s] using
      sum_two_pair_cube_three_star hω r z hz hr0
  have hprod : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hsum_sq : z ^ 2 + (star z) ^ 2 = 1 := by
    calc
      z ^ 2 + (star z) ^ 2 =
          (z + star z) ^ 2 - 2 * (z * star z) := by ring
      _ = 3 - 2 * 1 := by rw [htrace, hprod]
      _ = 1 := by norm_num
  have hsum_fourth : z ^ 4 + (star z) ^ 4 = -1 := by
    calc
      z ^ 4 + (star z) ^ 4 =
          (z ^ 2 + (star z) ^ 2) ^ 2 -
            2 * (z * star z) ^ 2 := by ring
      _ = 1 ^ 2 - 2 * 1 ^ 2 := by rw [hsum_sq, hprod]
      _ = -1 := by norm_num
  have hfourthC : ∑ q : ZMod 7, X q ^ 4 = 224 := by
    have h := sum_two_pair_fourth_three hω r z (star z) hz
      (by
        rw [Complex.normSq_eq_norm_sq, norm_star,
          ← Complex.normSq_eq_norm_sq, hz])
      hr0
    change (∑ q : ZMod 7,
      (PhaseFour.pair hω r z q +
        PhaseFour.pair hω s (star z) q) ^ 4) = 224
    rw [hs]
    rw [h]
    simp only [star_star]
    rw [show z ^ 3 * z + (star z) ^ 3 * star z =
      z ^ 4 + (star z) ^ 4 by ring, hsum_fourth]
    norm_num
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
  have hfirst : ∑ q : ZMod 7, x q = 0 := by
    calc
      ∑ q : ZMod 7, x q =
          (∑ q : ZMod 7, X q ^ 1).re := by
            simpa only [pow_one] using (hsum_pow_re 1).symm
      _ = (∑ q : ZMod 7, X q).re := by simp
      _ = 0 := by rw [hfirstC]; norm_num
  have hsecond : ∑ q : ZMod 7, x q ^ 2 = 28 := by
    calc
      ∑ q : ZMod 7, x q ^ 2 =
          (∑ q : ZMod 7, X q ^ 2).re := (hsum_pow_re 2).symm
      _ = (28 : ℂ).re := congrArg Complex.re hsecondC
      _ = 28 := by norm_num
  have hthird : ∑ q : ZMod 7, x q ^ 3 = 21 * t := by
    calc
      ∑ q : ZMod 7, x q ^ 3 =
          (∑ q : ZMod 7, X q ^ 3).re := (hsum_pow_re 3).symm
      _ = (21 * (z + star z) : ℂ).re :=
        congrArg Complex.re hthirdC
      _ = 21 * t := by rw [ht_real]; norm_num
  have hfourth : ∑ q : ZMod 7, x q ^ 4 = 224 := by
    calc
      ∑ q : ZMod 7, x q ^ 4 =
          (∑ q : ZMod 7, X q ^ 4).re := (hsum_pow_re 4).symm
      _ = (224 : ℂ).re := congrArg Complex.re hfourthC
      _ = 224 := by norm_num
  have hXzero : X 0 = 2 * (z + star z) := by
    simp [X, s, PhaseFour.pair, PhaseFour.phase]
    ring
  have hxzero : x 0 = 2 * t := by
    dsimp only [x]
    rw [hXzero, ht_real]
    norm_num
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hEcard : E.card = 6 := by
    simp [E]
  have hsplit (k : ℕ) :
      (∑ q ∈ E, x q ^ k) + x 0 ^ k =
        ∑ q : ZMod 7, x q ^ k := by
    simpa only [E] using Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ k) (Finset.mem_univ 0)
  have hEfirst : ∑ q ∈ E, x q = -2 * t := by
    have h := hsplit 1
    simp only [pow_one, hxzero, hfirst] at h
    linarith
  have hEsecond : ∑ q ∈ E, x q ^ 2 = 16 := by
    have h := hsplit 2
    rw [hxzero, hsecond] at h
    nlinarith
  have ht_cube : t ^ 3 = 3 * t := by
    calc
      t ^ 3 = t * t ^ 2 := by ring
      _ = 3 * t := by rw [ht_sq]; ring
  have hEthird : ∑ q ∈ E, x q ^ 3 = -3 * t := by
    have h := hsplit 3
    rw [hxzero, hthird] at h
    rw [show (2 * t) ^ 3 = 8 * t ^ 3 by ring, ht_cube] at h
    linarith
  have hEfourth : ∑ q ∈ E, x q ^ 4 = 80 := by
    have h := hsplit 4
    rw [hxzero, hfourth] at h
    have ht_fourth : t ^ 4 = 9 := by nlinarith [sq_nonneg (t ^ 2 - 3)]
    rw [show (2 * t) ^ 4 = 16 * t ^ 4 by ring, ht_fourth] at h
    linarith
  let H : ℝ := (76 : ℝ) / 33
  have hterm_nonneg (q : ZMod 7) (hq : q ∈ E) :
      0 ≤ (H ^ 2 - x q ^ 2) * (x q + t / 2) ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hnorm : |x q| = ‖X q‖ := by
      rw [hXeq, Complex.norm_real, Real.norm_eq_abs]
    have habs : |x q| < H := by
      rw [hnorm]
      simpa only [H, X, s] using hupper q hq0
    have hHpos : 0 < H := by positivity
    have hsq : x q ^ 2 ≤ H ^ 2 := by
      have := (sq_lt_sq₀ (abs_nonneg (x q)) hHpos.le).mpr habs
      simpa only [sq_abs] using this.le
    exact mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  have hsum_nonneg :
      0 ≤ ∑ q ∈ E,
        (H ^ 2 - x q ^ 2) * (x q + t / 2) ^ 2 :=
    Finset.sum_nonneg hterm_nonneg
  have hsum_value :
      (∑ q ∈ E,
          (H ^ 2 - x q ^ 2) * (x q + t / 2) ^ 2) =
        (29 : ℝ) / 2 * H ^ 2 - 83 := by
    simp_rw [show ∀ q : ZMod 7,
        (H ^ 2 - x q ^ 2) * (x q + t / 2) ^ 2 =
          H ^ 2 * x q ^ 2 + H ^ 2 * t * x q +
            H ^ 2 * (t ^ 2 / 4) - x q ^ 4 -
              t * x q ^ 3 - (t ^ 2 / 4) * x q ^ 2 by
        intro q
        ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
    rw [hEfirst, hEsecond, hEthird, hEfourth]
    simp [hEcard]
    rw [show H ^ 2 * t * (2 * t) = 2 * H ^ 2 * t ^ 2 by ring,
      show t * (3 * t) = 3 * t ^ 2 by ring]
    rw [ht_sq]
    ring
  have hnegative : (29 : ℝ) / 2 * H ^ 2 - 83 < 0 := by
    dsimp only [H]
    norm_num
  rw [hsum_value] at hsum_nonneg
  exact (not_lt_of_ge hsum_nonneg) hnegative

theorem aggregate_bound_of_three_frequency_bounds_star
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr0 : r ≠ 0)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) (star z) q‖ <
          (76 : ℝ) / 33) :
    308 + 12 * (z + star z).re ^ 4 -
        112 * (z + star z).re ^ 2 ≤
      ((76 : ℝ) / 33) ^ 2 *
        (28 - 4 * (z + star z).re ^ 2) := by
  classical
  let X : ZMod 7 → ℂ := fun q =>
    PhaseFour.pair hω r z q +
      PhaseFour.pair hω (r + r + r) (star z) q
  let x : ZMod 7 → ℝ := fun q => (X q).re
  let t : ℝ := (z + star z).re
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
    norm_cast
  have hsum_pow_re (k : ℕ) :
      (∑ q : ZMod 7, X q ^ k).re = ∑ q : ZMod 7, x q ^ k := by
    change Complex.reCLM (∑ q : ZMod 7, X q ^ k) = _
    rw [map_sum]
    simp only [Complex.reCLM_apply, hpow_re]
  have hzstar : Complex.normSq (star z) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_star,
      ← Complex.normSq_eq_norm_sq, hz]
  have hsecondC : ∑ q : ZMod 7, X q ^ 2 = 28 := by
    simpa only [X] using
      sum_two_pair_sq_three hω r z (star z) hz hzstar hr0
  have hsecond : ∑ q : ZMod 7, x q ^ 2 = 28 := by
    calc
      ∑ q : ZMod 7, x q ^ 2 =
          (∑ q : ZMod 7, X q ^ 2).re := (hsum_pow_re 2).symm
      _ = (28 : ℂ).re := congrArg Complex.re hsecondC
      _ = 28 := by norm_num
  have hprod : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have ht_real : z + star z = (t : ℂ) := by
    have hstar : star (z + star z) = z + star z := by
      rw [star_add, star_star]
      ring
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have hsum_sq :
      z ^ 2 + (star z) ^ 2 = ((t ^ 2 - 2 : ℝ) : ℂ) := by
    calc
      z ^ 2 + (star z) ^ 2 =
          (z + star z) ^ 2 - 2 * (z * star z) := by ring
      _ = (t : ℂ) ^ 2 - 2 * 1 := by rw [ht_real, hprod]
      _ = ((t ^ 2 - 2 : ℝ) : ℂ) := by norm_num
  have hsum_fourth :
      z ^ 4 + (star z) ^ 4 =
        ((t ^ 4 - 4 * t ^ 2 + 2 : ℝ) : ℂ) := by
    calc
      z ^ 4 + (star z) ^ 4 =
          (z ^ 2 + (star z) ^ 2) ^ 2 -
            2 * (z * star z) ^ 2 := by ring
      _ = ((t ^ 2 - 2 : ℝ) : ℂ) ^ 2 - 2 * 1 ^ 2 := by
        rw [hsum_sq, hprod]
      _ = ((t ^ 4 - 4 * t ^ 2 + 2 : ℝ) : ℂ) := by
        norm_num
        ring
  have hfourthC : ∑ q : ZMod 7, X q ^ 4 =
      ((308 + 28 * t ^ 4 - 112 * t ^ 2 : ℝ) : ℂ) := by
    have h :=
      sum_two_pair_fourth_three hω r z (star z) hz hzstar hr0
    change (∑ q : ZMod 7, X q ^ 4) =
      ((308 + 28 * t ^ 4 - 112 * t ^ 2 : ℝ) : ℂ)
    rw [show X = fun q =>
      PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) (star z) q by rfl]
    rw [h]
    simp only [star_star]
    rw [show z ^ 3 * z + (star z) ^ 3 * star z =
      z ^ 4 + (star z) ^ 4 by ring, hsum_fourth]
    push_cast
    ring
  have hfourth : ∑ q : ZMod 7, x q ^ 4 =
      308 + 28 * t ^ 4 - 112 * t ^ 2 := by
    calc
      ∑ q : ZMod 7, x q ^ 4 =
          (∑ q : ZMod 7, X q ^ 4).re := (hsum_pow_re 4).symm
      _ = (((308 + 28 * t ^ 4 - 112 * t ^ 2 : ℝ) : ℂ)).re :=
        congrArg Complex.re hfourthC
      _ = 308 + 28 * t ^ 4 - 112 * t ^ 2 := by
        exact Complex.ofReal_re _
  have hXzero : X 0 = 2 * (z + star z) := by
    simp [X, PhaseFour.pair, PhaseFour.phase]
    ring
  have hxzero : x 0 = 2 * t := by
    dsimp only [x]
    rw [hXzero, ht_real]
    norm_num
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hterm (q : ZMod 7) (hq : q ∈ E) :
      x q ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * x q ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hnorm : |x q| = ‖X q‖ := by
      rw [hXeq, Complex.norm_real, Real.norm_eq_abs]
    have habs : |x q| < (76 : ℝ) / 33 := by
      rw [hnorm]
      exact hupper q hq0
    have hsq : x q ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      have hH : (0 : ℝ) ≤ 76 / 33 := by norm_num
      have hlt :=
        (sq_lt_sq₀ (abs_nonneg (x q)) hH).mpr habs
      simpa only [sq_abs] using hlt.le
    nlinarith [sq_nonneg (x q)]
  have hsum_upper :
      (∑ q ∈ E, x q ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 := by
    calc
      (∑ q ∈ E, x q ^ 4) ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * x q ^ 2 := by
            exact Finset.sum_le_sum fun q hq => hterm q hq
      _ = ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 := by
        rw [Finset.mul_sum]
  have hsplit2 : (∑ q ∈ E, x q ^ 2) + (2 * t) ^ 2 = 28 := by
    have h := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ 2) (Finset.mem_univ 0)
    change (∑ q ∈ E, x q ^ 2) + x 0 ^ 2 =
      ∑ q : ZMod 7, x q ^ 2 at h
    rwa [hxzero, hsecond] at h
  have hsplit4 :
      (∑ q ∈ E, x q ^ 4) + (2 * t) ^ 4 =
        308 + 28 * t ^ 4 - 112 * t ^ 2 := by
    have h := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ 4) (Finset.mem_univ 0)
    change (∑ q ∈ E, x q ^ 4) + x 0 ^ 4 =
      ∑ q : ZMod 7, x q ^ 4 at h
    rwa [hxzero, hfourth] at h
  change 308 + 12 * t ^ 4 - 112 * t ^ 2 ≤
    ((76 : ℝ) / 33) ^ 2 * (28 - 4 * t ^ 2)
  calc
    308 + 12 * t ^ 4 - 112 * t ^ 2 =
        ∑ q ∈ E, x q ^ 4 := by
          calc
            308 + 12 * t ^ 4 - 112 * t ^ 2 =
                (308 + 28 * t ^ 4 - 112 * t ^ 2) -
                  (2 * t) ^ 4 := by ring
            _ = ∑ q ∈ E, x q ^ 4 := by
              linarith only [hsplit4]
    _ ≤ ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 :=
      hsum_upper
    _ = ((76 : ℝ) / 33) ^ 2 * (28 - 4 * t ^ 2) := by
      congr 1
      nlinarith only [hsplit2]

theorem normSq_sub_star_lt_one_of_three_frequency_bounds
    {ω : ℂ} (hω : IsPrimitiveRoot ω 7)
    (r : ZMod 7) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0)
    (hupper : ∀ q : ZMod 7, q ≠ 0 →
      ‖PhaseFour.pair hω r z q +
        PhaseFour.pair hω (r + r + r) w q‖ < (76 : ℝ) / 33) :
    Complex.normSq (z - star w) < 1 := by
  classical
  let X : ZMod 7 → ℂ := fun q =>
    PhaseFour.pair hω r z q +
      PhaseFour.pair hω (r + r + r) w q
  let x : ZMod 7 → ℝ := fun q => (X q).re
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
    norm_cast
  have hsum_pow_re (k : ℕ) :
      (∑ q : ZMod 7, X q ^ k).re = ∑ q : ZMod 7, x q ^ k := by
    change Complex.reCLM (∑ q : ZMod 7, X q ^ k) = _
    rw [map_sum]
    simp only [Complex.reCLM_apply, hpow_re]
  have hsecondC : ∑ q : ZMod 7, X q ^ 2 = 28 := by
    simpa only [X] using sum_two_pair_sq_three hω r z w hz hw hr0
  have hsecond : ∑ q : ZMod 7, x q ^ 2 = 28 := by
    calc
      ∑ q : ZMod 7, x q ^ 2 =
          (∑ q : ZMod 7, X q ^ 2).re := (hsum_pow_re 2).symm
      _ = (28 : ℂ).re := congrArg Complex.re hsecondC
      _ = 28 := by norm_num
  have hfourthC : ∑ q : ZMod 7, X q ^ 4 =
      252 + 28 * (z ^ 3 * star w + (star z) ^ 3 * w) := by
    simpa only [X] using sum_two_pair_fourth_three hω r z w hz hw hr0
  have hfourth : ∑ q : ZMod 7, x q ^ 4 =
      252 + 28 * (z ^ 3 * star w + (star z) ^ 3 * w).re := by
    calc
      ∑ q : ZMod 7, x q ^ 4 =
          (∑ q : ZMod 7, X q ^ 4).re := (hsum_pow_re 4).symm
      _ = (252 + 28 *
          (z ^ 3 * star w + (star z) ^ 3 * w) : ℂ).re :=
            congrArg Complex.re hfourthC
      _ = 252 + 28 *
          (z ^ 3 * star w + (star z) ^ 3 * w).re := by
            norm_num
  let T : ℝ := x 0
  let S₄ : ℝ := ∑ q : ZMod 7, x q ^ 4
  have hXzero :
      X 0 = z + star z + (w + star w) := by
    simp [X, PhaseFour.pair, PhaseFour.phase]
  have hT :
      T = (z + star z + (w + star w)).re := by
    dsimp only [T, x]
    rw [hXzero]
  have hS₄ :
      S₄ = 252 + 28 *
        (z ^ 3 * star w + (star z) ^ 3 * w).re := by
    simpa only [S₄] using hfourth
  let E : Finset (ZMod 7) := Finset.univ.erase 0
  have hupper_term (q : ZMod 7) (hq : q ∈ E) :
      x q ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * x q ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hnorm : |x q| = ‖X q‖ := by
      rw [hXeq, Complex.norm_real, Real.norm_eq_abs]
    have habs : |x q| < (76 : ℝ) / 33 := by
      rw [hnorm]
      exact hupper q hq0
    have habs_sq : |x q| ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [abs_nonneg (x q)]
    have hsq : x q ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      simpa only [sq_abs] using habs_sq.le
    have hproduct :
        0 ≤ x q ^ 2 * (((76 : ℝ) / 33) ^ 2 - x q ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq)
    nlinarith
  have hupper_sum :
      (∑ q ∈ E, x q ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 := by
    calc
      (∑ q ∈ E, x q ^ 4) ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * x q ^ 2 := by
            apply Finset.sum_le_sum
            intro q hq
            exact hupper_term q hq
      _ = ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 := by
        rw [Finset.mul_sum]
  have hsplit2 : (∑ q ∈ E, x q ^ 2) + T ^ 2 = 28 := by
    have h := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ 2) (Finset.mem_univ 0)
    change (∑ q ∈ E, x q ^ 2) + T ^ 2 =
      ∑ q : ZMod 7, x q ^ 2 at h
    rwa [hsecond] at h
  have hsplit4 : (∑ q ∈ E, x q ^ 4) + T ^ 4 = S₄ := by
    have h := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod 7)))
      (f := fun q => x q ^ 4) (Finset.mem_univ 0)
    change (∑ q ∈ E, x q ^ 4) + T ^ 4 = S₄ at h
    exact h
  have hmoment_upper :
      S₄ - T ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 * (28 - T ^ 2) := by
    calc
      S₄ - T ^ 4 = ∑ q ∈ E, x q ^ 4 := by
        linarith only [hsplit4]
      _ ≤ ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 :=
        hupper_sum
      _ = ((76 : ℝ) / 33) ^ 2 * (28 - T ^ 2) := by
        congr 1
        linarith only [hsplit2]
  have hE_nonneg : 0 ≤ ∑ q ∈ E, x q ^ 2 := by
    exact Finset.sum_nonneg fun q _ => sq_nonneg (x q)
  have hbudget_nonneg : 0 ≤ 28 - T ^ 2 := by
    calc
      0 ≤ ∑ q ∈ E, x q ^ 2 := hE_nonneg
      _ = 28 - T ^ 2 := by linarith only [hsplit2]
  by_contra hdist
  push Not at hdist
  have hgap :=
    unit_fourth_gap_of_one_le_normSq_sub_star hz hw hdist
  have hgap' :
      16 * (28 - T ^ 2) < 3 * (S₄ - T ^ 4) := by
    rw [hT, hS₄]
    exact hgap
  have hcoefficient :
      3 * ((76 : ℝ) / 33) ^ 2 ≤ 16 := by norm_num
  have hscaled :
      3 * ((76 : ℝ) / 33) ^ 2 * (28 - T ^ 2) ≤
        16 * (28 - T ^ 2) :=
    mul_le_mul_of_nonneg_right hcoefficient hbudget_nonneg
  have hchain :
      3 * (S₄ - T ^ 4) ≤ 16 * (28 - T ^ 2) := by
    calc
      3 * (S₄ - T ^ 4) ≤
          3 * (((76 : ℝ) / 33) ^ 2 * (28 - T ^ 2)) :=
        mul_le_mul_of_nonneg_left hmoment_upper (by norm_num)
      _ = 3 * ((76 : ℝ) / 33) ^ 2 * (28 - T ^ 2) := by ring
      _ ≤ 16 * (28 - T ^ 2) := hscaled
  exact (not_lt_of_ge hchain) hgap'

end Submission.SevenPhase
