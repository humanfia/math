import Submission.SmallOddSquarefree

namespace Submission.SmallFiveStep

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

lemma fifth_phase_pair_contradiction
    (A B T s t L : ℝ)
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hT : T ^ 2 = 4 * s - t)
    (hL : 9 < L)
    (hsum : A + B = -T)
    (hdiff : (A - B) ^ 2 = L * t)
    (hA : |A| < (76 : ℝ) / 33)
    (hB : |B| < (76 : ℝ) / 33) :
    False := by
  have hH : (0 : ℝ) < 76 / 33 := by norm_num
  have hAsq : A ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    nlinarith [sq_abs A, abs_nonneg A]
  have hBsq : B ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    nlinarith [sq_abs B, abs_nonneg B]
  have hfourst : t ≤ 4 * s := by
    nlinarith [sq_nonneg T]
  let Q : ℝ :=
    2 * ((76 : ℝ) / 33) ^ 2 -
      (4 * s + (L - 1) * t) / 2
  have hsquares :
      A ^ 2 + B ^ 2 = (4 * s + (L - 1) * t) / 2 := by
    calc
      A ^ 2 + B ^ 2 =
          ((A + B) ^ 2 + (A - B) ^ 2) / 2 := by ring
      _ = (4 * s + (L - 1) * t) / 2 := by
        rw [hsum, hdiff, show (-T) ^ 2 = T ^ 2 by ring, hT]
        ring
  by_cases hQ : Q ≤ 0
  · dsimp only [Q] at hQ
    nlinarith
  · have hQpos : 0 < Q := lt_of_not_ge hQ
    let Q₁ : ℝ :=
      2 * ((76 : ℝ) / 33) ^ 2 -
        (4 + (L - 1) * t) / 2
    have hQ₁ : Q₁ = Q + 2 * (s - 1) := by
      dsimp only [Q₁, Q]
      ring
    have hQ₁pos : 0 < Q₁ := by
      rw [hQ₁]
      positivity
    have hQ₁upper :
        Q₁ < 2 * ((76 : ℝ) / 33) ^ 2 - 2 - 4 * t := by
      dsimp only [Q₁]
      nlinarith
    have ht_three : t < 3 := by
      norm_num at hQ₁upper
      nlinarith
    have hinter : 0 ≤ (t - 1) * (3 - t) :=
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht_three.le)
    have hpoly :
        (2 * ((76 : ℝ) / 33) ^ 2 - 2 - 4 * t) ^ 2 <
          9 * t * (4 - t) := by
      norm_num at hinter ⊢
      nlinarith
    have hQ₁sq :
        Q₁ ^ 2 <
          (2 * ((76 : ℝ) / 33) ^ 2 - 2 - 4 * t) ^ 2 := by
      have hupper_pos :
          0 < 2 * ((76 : ℝ) / 33) ^ 2 - 2 - 4 * t :=
        hQ₁pos.trans hQ₁upper
      nlinarith
    have hdisc₁ : Q₁ ^ 2 < (4 - t) * L * t := by
      have hfour_minus : 0 < 4 - t := by linarith
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
      calc
        Q₁ ^ 2 <
            (2 * ((76 : ℝ) / 33) ^ 2 - 2 - 4 * t) ^ 2 := hQ₁sq
        _ < 9 * t * (4 - t) := hpoly
        _ = 9 * (t * (4 - t)) := by ring
        _ < L * (t * (4 - t)) :=
          mul_lt_mul_of_pos_right hL (mul_pos htpos hfour_minus)
        _ = (4 - t) * L * t := by ring
    have hdisc :
        Q ^ 2 < (4 * s - t) * L * t := by
      rw [hQ₁] at hdisc₁
      have hsone : 0 ≤ s - 1 := sub_nonneg.mpr hs
      have hLt : 0 < L * t := mul_pos (by linarith) (by linarith)
      nlinarith [mul_nonneg hsone hLt.le]
    have hsqdiff :
        (A ^ 2 - B ^ 2) ^ 2 = (4 * s - t) * L * t := by
      calc
        (A ^ 2 - B ^ 2) ^ 2 =
            (A + B) ^ 2 * (A - B) ^ 2 := by ring
        _ = (4 * s - t) * L * t := by
          rw [hsum, hdiff, show (-T) ^ 2 = T ^ 2 by ring, hT]
          ring
    have hproduct :
        0 <
          (((76 : ℝ) / 33) ^ 2 - A ^ 2) *
            (((76 : ℝ) / 33) ^ 2 - B ^ 2) :=
      mul_pos (sub_pos.mpr hAsq) (sub_pos.mpr hBsq)
    have hQeq :
        Q = 2 * ((76 : ℝ) / 33) ^ 2 - (A ^ 2 + B ^ 2) := by
      rw [hsquares]
    rw [hQeq] at hdisc
    nlinarith

lemma fifth_cross_phase_contradiction
    {S z : ℂ}
    (hz : 1 ≤ Complex.normSq z)
    (hzskew : 1 ≤ Complex.normSq (z - star z))
    (hSsum : S + star S = -1)
    (hSskew : 9 < Complex.normSq (S - star S))
    (hA :
      ‖S * z + star S * star z‖ < (76 : ℝ) / 33)
    (hB :
      ‖star S * z + S * star z‖ < (76 : ℝ) / 33) :
    False := by
  let Ac : ℂ := S * z + star S * star z
  let Bc : ℂ := star S * z + S * star z
  let A : ℝ := Ac.re
  let B : ℝ := Bc.re
  let T : ℝ := (z + star z).re
  let s : ℝ := Complex.normSq z
  let t : ℝ := Complex.normSq (z - star z)
  let L : ℝ := Complex.normSq (S - star S)
  have hAcstar : star Ac = Ac := by
    dsimp only [Ac]
    rw [star_add, star_mul, star_mul, star_star, star_star]
    ring
  have hBcstar : star Bc = Bc := by
    dsimp only [Bc]
    rw [star_add, star_mul, star_mul, star_star, star_star]
    ring
  have hAcim : Ac.im = 0 := by
    have h := congrArg Complex.im hAcstar
    change -Ac.im = Ac.im at h
    linarith
  have hBcim : Bc.im = 0 := by
    have h := congrArg Complex.im hBcstar
    change -Bc.im = Bc.im at h
    linarith
  have hsumc : Ac + Bc = -(z + star z) := by
    dsimp only [Ac, Bc]
    calc
      S * z + star S * star z +
          (star S * z + S * star z) =
        (S + star S) * (z + star z) := by ring
      _ = -(z + star z) := by rw [hSsum]; ring
  have hdiffc :
      Ac - Bc = (S - star S) * (z - star z) := by
    dsimp only [Ac, Bc]
    ring
  have hsum : A + B = -T := by
    have h := congrArg Complex.re hsumc
    simpa only [Complex.add_re, Complex.neg_re, A, B, T] using h
  have hdiff : (A - B) ^ 2 = L * t := by
    calc
      (A - B) ^ 2 = Complex.normSq (Ac - Bc) := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, A, B, hAcim, hBcim,
          sub_zero, mul_zero, add_zero]
        ring
      _ = Complex.normSq ((S - star S) * (z - star z)) := by rw [hdiffc]
      _ = L * t := by
        rw [Complex.normSq_mul]
  have hT : T ^ 2 = 4 * s - t := by
    dsimp only [T, s, t]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hAabs : |A| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm Ac).trans_lt (by simpa only [Ac] using hA)
  have hBabs : |B| < (76 : ℝ) / 33 :=
    (Complex.abs_re_le_norm Bc).trans_lt (by simpa only [Bc] using hB)
  exact fifth_phase_pair_contradiction A B T s t L
    (by simpa only [s] using hz)
    (by simpa only [t] using hzskew)
    hT
    (by simpa only [L] using hSskew)
    hsum hdiff hAabs hBabs

lemma primitive_five_skew_norms
    {y : ℂ} (hy : IsPrimitiveRoot y 5) :
    let S₁ := y + y ^ 2
    let S₂ := y ^ 2 + y ^ 4
    let L₁ := Complex.normSq (S₁ - star S₁)
    let L₂ := Complex.normSq (S₂ - star S₂)
    L₁ + L₂ = 10 ∧ L₁ * L₂ = 5 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hstar_y : star y = y ^ 4 := by
    have hstar_inv :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply (mul_right_cancel₀ hy_ne)
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy5.symm
        _ = y ^ 4 * y := by ring
    simpa only [RingHom.id_apply, hy_inv] using hstar_inv
  let S₁ : ℂ := y + y ^ 2
  let S₂ : ℂ := y ^ 2 + y ^ 4
  let k₁ : ℂ := S₁ - star S₁
  let k₂ : ℂ := S₂ - star S₂
  let L₁ : ℝ := Complex.normSq k₁
  let L₂ : ℝ := Complex.normSq k₂
  have hk₁ :
      k₁ = y + y ^ 2 - y ^ 4 - y ^ 3 := by
    dsimp only [k₁, S₁]
    rw [star_add, star_pow, hstar_y]
    rw [show (y ^ 4) ^ 2 = y ^ 3 by
      calc
        (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
        _ = y ^ 3 := by rw [hy5, one_mul]]
    ring
  have hk₂ :
      k₂ = y ^ 2 + y ^ 4 - y ^ 3 - y := by
    dsimp only [k₂, S₂]
    rw [star_add, star_pow, star_pow, hstar_y]
    rw [show (y ^ 4) ^ 2 = y ^ 3 by
      calc
        (y ^ 4) ^ 2 = y ^ 5 * y ^ 3 := by ring
        _ = y ^ 3 := by rw [hy5, one_mul]]
    rw [show (y ^ 4) ^ 4 = y by
      calc
        (y ^ 4) ^ 4 = (y ^ 5) ^ 3 * y := by ring
        _ = y := by rw [hy5, one_pow, one_mul]]
    ring
  have hstar_k₁ : star k₁ = -k₁ := by
    dsimp only [k₁]
    rw [star_sub, star_star]
    ring
  change (starRingEnd ℂ) k₁ = -k₁ at hstar_k₁
  have hstar_k₂ : star k₂ = -k₂ := by
    dsimp only [k₂]
    rw [star_sub, star_star]
    ring
  change (starRingEnd ℂ) k₂ = -k₂ at hstar_k₂
  have hL₁ : ((L₁ : ℝ) : ℂ) = -(k₁ ^ 2) := by
    dsimp only [L₁]
    rw [Complex.normSq_eq_conj_mul_self, hstar_k₁]
    ring
  have hL₂ : ((L₂ : ℝ) : ℂ) = -(k₂ ^ 2) := by
    dsimp only [L₂]
    rw [Complex.normSq_eq_conj_mul_self, hstar_k₂]
    ring
  have hksum : -(k₁ ^ 2) + -(k₂ ^ 2) = (10 : ℂ) := by
    rw [hk₁, hk₂]
    ring_nf
    repeat' first
      | rw [show y ^ 8 = y ^ 3 by
          calc
            y ^ 8 = y ^ 5 * y ^ 3 := by ring
            _ = y ^ 3 := by rw [hy5, one_mul]]
      | rw [show y ^ 6 = y by
          calc
            y ^ 6 = y ^ 5 * y := by ring
            _ = y := by rw [hy5, one_mul]]
      | rw [hy5]
    linear_combination -2 * hsum
  have hkprod : (-(k₁ ^ 2)) * (-(k₂ ^ 2)) = (5 : ℂ) := by
    rw [hk₁, hk₂]
    ring_nf
    repeat' first
      | rw [show y ^ 16 = y by
          calc
            y ^ 16 = (y ^ 5) ^ 3 * y := by ring
            _ = y := by rw [hy5, one_pow, one_mul]]
      | rw [show y ^ 14 = y ^ 4 by
          calc
            y ^ 14 = (y ^ 5) ^ 2 * y ^ 4 := by ring
            _ = y ^ 4 := by rw [hy5, one_pow, one_mul]]
      | rw [show y ^ 12 = y ^ 2 by
          calc
            y ^ 12 = (y ^ 5) ^ 2 * y ^ 2 := by ring
            _ = y ^ 2 := by rw [hy5, one_pow, one_mul]]
      | rw [show y ^ 10 = 1 by
          calc
            y ^ 10 = (y ^ 5) ^ 2 := by ring
            _ = 1 := by rw [hy5, one_pow]]
      | rw [show y ^ 8 = y ^ 3 by
          calc
            y ^ 8 = y ^ 5 * y ^ 3 := by ring
            _ = y ^ 3 := by rw [hy5, one_mul]]
      | rw [show y ^ 6 = y by
          calc
            y ^ 6 = y ^ 5 * y := by ring
            _ = y := by rw [hy5, one_mul]]
      | rw [hy5]
    linear_combination -hsum
  dsimp only
  change L₁ + L₂ = 10 ∧ L₁ * L₂ = 5
  constructor
  · apply Complex.ofReal_injective
    push_cast
    rw [hL₁, hL₂]
    exact hksum
  · apply Complex.ofReal_injective
    push_cast
    rw [hL₁, hL₂]
    exact hkprod

lemma exists_primitive_five_skew_normSq_gt_nine
    {y : ℂ} (hy : IsPrimitiveRoot y 5) :
    ∃ S : ℂ,
      (S = y + y ^ 2 ∨ S = y ^ 2 + y ^ 4) ∧
        9 < Complex.normSq (S - star S) := by
  let S₁ : ℂ := y + y ^ 2
  let S₂ : ℂ := y ^ 2 + y ^ 4
  let L₁ : ℝ := Complex.normSq (S₁ - star S₁)
  let L₂ : ℝ := Complex.normSq (S₂ - star S₂)
  have hnorms := primitive_five_skew_norms hy
  change L₁ + L₂ = 10 ∧ L₁ * L₂ = 5 at hnorms
  rcases hnorms with ⟨hsum, hprod⟩
  have hL₁_nonneg : 0 ≤ L₁ := Complex.normSq_nonneg _
  have hL₂_nonneg : 0 ≤ L₂ := Complex.normSq_nonneg _
  have hlarge : 9 < L₁ ∨ 9 < L₂ := by
    by_contra h
    push Not at h
    have hL₁_one : 1 ≤ L₁ := by nlinarith
    have hL₂_one : 1 ≤ L₂ := by nlinarith
    have hmul :
        0 ≤ (L₁ - 1) * (L₂ - 1) :=
      mul_nonneg (sub_nonneg.mpr hL₁_one) (sub_nonneg.mpr hL₂_one)
    nlinarith
  rcases hlarge with hlarge | hlarge
  · exact ⟨S₁, Or.inl rfl, hlarge⟩
  · exact ⟨S₂, Or.inr rfl, hlarge⟩

lemma exists_primitive_five_trace_le_neg_eight_fifths
    {y : ℂ} (hy : IsPrimitiveRoot y 5) :
    ∃ S : ℂ,
      (S = y + y ^ 4 ∨ S = y ^ 2 + y ^ 3) ∧
        S.re ≤ -(8 : ℝ) / 5 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  let A : ℂ := y + y ^ 4
  let B : ℂ := y ^ 2 + y ^ 3
  have hABsum : A + B = -1 := by
    dsimp only [A, B]
    linear_combination hsum
  have hABprod : A * B = -1 := by
    dsimp only [A, B]
    ring_nf
    rw [show y ^ 7 = y ^ 2 by
      calc
        y ^ 7 = y ^ 5 * y ^ 2 := by ring
        _ = y ^ 2 := by rw [hy5, one_mul]]
    rw [show y ^ 6 = y by
      calc
        y ^ 6 = y ^ 5 * y := by ring
        _ = y := by rw [hy5, one_mul]]
    linear_combination hsum
  have hAreB : A.re + B.re = -1 := by
    have h := congrArg Complex.re hABsum
    simpa using h
  have hAim : A.im = 0 := by
    have hstar_y :=
      TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder
        (RingHom.id ℂ) (hy.isOfFinOrder (by norm_num))
    have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
    have hy_inv : y⁻¹ = y ^ 4 := by
      apply (mul_right_cancel₀ hy_ne)
      rw [inv_mul_cancel₀ hy_ne]
      calc
        1 = y ^ 5 := hy5.symm
        _ = y ^ 4 * y := by ring
    have hstarA : star A = A := by
      dsimp only [A]
      rw [star_add, star_pow]
      change star y + star y ^ 4 = y + y ^ 4
      rw [show star y = y ^ 4 by
        simpa only [RingHom.id_apply, hy_inv] using hstar_y]
      rw [show (y ^ 4) ^ 4 = y by
        calc
          (y ^ 4) ^ 4 = (y ^ 5) ^ 3 * y := by ring
          _ = y := by rw [hy5, one_pow, one_mul]]
      ring
    have h := congrArg Complex.im hstarA
    change -A.im = A.im at h
    linarith
  have hBim : B.im = 0 := by
    have h := congrArg Complex.im hABsum
    simp only [Complex.add_im, Complex.neg_im, Complex.one_im] at h
    linarith
  have hABprod_re : A.re * B.re = -1 := by
    have h := congrArg Complex.re hABprod
    simp only [Complex.mul_re, Complex.neg_re, Complex.one_re, hAim, hBim,
      mul_zero, sub_zero] at h
    exact h
  have hsmall : A.re ≤ -(8 : ℝ) / 5 ∨ B.re ≤ -(8 : ℝ) / 5 := by
    by_contra h
    push Not at h
    have hmul :
        0 < (A.re + (8 : ℝ) / 5) * (B.re + (8 : ℝ) / 5) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  rcases hsmall with hsmall | hsmall
  · exact ⟨A, Or.inl rfl, hsmall⟩
  · exact ⟨B, Or.inr rfl, hsmall⟩

lemma exists_primitive_five_trace_le_neg_three_halves
    {y : ℂ} (hy : IsPrimitiveRoot y 5) :
    ∃ S : ℂ,
      (S = y + y ^ 4 ∨ S = y ^ 2 + y ^ 3) ∧
        S.re ≤ -(3 : ℝ) / 2 := by
  obtain ⟨S, hS, hSle⟩ :=
    exists_primitive_five_trace_le_neg_eight_fifths hy
  exact ⟨S, hS, by linarith⟩

end Submission.SmallFiveStep
