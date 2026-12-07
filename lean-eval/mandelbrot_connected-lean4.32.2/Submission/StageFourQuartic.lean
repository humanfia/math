import Submission.ReciprocalDerivative

namespace Submission.StageFourQuartic

/-- Real part of a monic quartic with real coefficients. -/
theorem quartic_re (a b d e : ℝ) (z : ℂ) :
    (z ^ 4 + (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 +
        (d : ℂ) * z + (e : ℂ)).re =
      z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 +
        a * (z.re ^ 3 - 3 * z.re * z.im ^ 2) +
        b * (z.re ^ 2 - z.im ^ 2) + d * z.re + e := by
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, pow_succ]
  ring

/-- After removing the nonzero imaginary part, the imaginary part of a monic
quartic with real coefficients is cubic in the real part and linear in the
squared imaginary part. -/
theorem quartic_im (a b d e : ℝ) (z : ℂ) :
    (z ^ 4 + (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 +
        (d : ℂ) * z + (e : ℂ)).im =
      z.im * (4 * z.re ^ 3 - 4 * z.re * z.im ^ 2 +
        a * (3 * z.re ^ 2 - z.im ^ 2) + 2 * b * z.re + d) := by
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, pow_succ]
  ring

/-- A loose coefficient box sufficient for the stage-four quotient: any
nonreal root of such a monic quartic lies strictly inside the unit disk. -/
theorem norm_lt_one_of_quartic_eq_zero
    {a b d e : ℝ} {z : ℂ}
    (ha0 : 0 < a) (ha : a < 1 / 50)
    (hb : b < 4 / 5)
    (hd : -3 / 20 < d) (hd0 : d < 0)
    (he0 : 0 < e) (he : e < 1 / 8)
    (him : z.im ≠ 0)
    (hzero :
      z ^ 4 + (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 +
        (d : ℂ) * z + (e : ℂ) = 0) :
    ‖z‖ < 1 := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  let u : ℝ := x ^ 2 + y ^ 2
  let w : ℝ := b + 2 * a * x + 4 * x ^ 2 - u
  have hy : y ≠ 0 := by
    simpa only [y] using him
  have hu0 : 0 < u := by
    dsimp [u, x, y]
    nlinarith [sq_nonneg z.re, sq_pos_of_ne_zero hy]
  have hreal :
      x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 +
          a * (x ^ 3 - 3 * x * y ^ 2) +
          b * (x ^ 2 - y ^ 2) + d * x + e = 0 := by
    have h := congrArg Complex.re hzero
    rw [quartic_re] at h
    simpa only [x, y, Complex.zero_re] using h
  have himaginary :
      4 * x ^ 3 - 4 * x * y ^ 2 +
          a * (3 * x ^ 2 - y ^ 2) + 2 * b * x + d = 0 := by
    have h := congrArg Complex.im hzero
    rw [quartic_im] at h
    have hproduct :
        y * (4 * x ^ 3 - 4 * x * y ^ 2 +
          a * (3 * x ^ 2 - y ^ 2) + 2 * b * x + d) = 0 := by
      simpa only [x, y, Complex.zero_im] using h
    exact (mul_eq_zero.mp hproduct).resolve_left hy
  have hd_identity :
      d = a * u + 2 * x * (u - w) := by
    dsimp [u, w]
    linear_combination himaginary
  have he_identity :
      e = u * w := by
    dsimp [u, w]
    linear_combination hreal - x * himaginary
  have hw0 : 0 < w := by
    by_contra hw
    have hw' : w ≤ 0 := le_of_not_gt hw
    have huw : u * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0.le hw'
    rw [← he_identity] at huw
    linarith
  have hnormsq : ‖z‖ ^ 2 = u := by
    dsimp [u, x, y]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  by_contra hnorm
  have hnorm_one : 1 ≤ ‖z‖ := le_of_not_gt hnorm
  have hu_one : 1 ≤ u := by
    rw [← hnormsq]
    nlinarith [norm_nonneg z]
  have hw : w < 1 / 8 := by
    have hwu : w ≤ u * w := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu_one) hw0.le]
    rw [← he_identity] at hwu
    linarith
  have huw : 0 < u - w := by
    linarith
  have hx : x < 0 := by
    by_contra hx
    have hx' : 0 ≤ x := le_of_not_gt hx
    have hterm : 0 ≤ 2 * x * (u - w) := by positivity
    have hau : 0 < a * u := mul_pos ha0 (hu0)
    rw [hd_identity] at hd0
    linarith
  let t : ℝ := -x
  have ht0 : 0 < t := by
    dsimp [t]
    linarith
  have ht_identity :
      2 * t * (u - w) = a * u - d := by
    dsimp [t]
    rw [hd_identity]
    ring
  have hau : a * u < (1 / 50 : ℝ) * u :=
    mul_lt_mul_of_pos_right ha hu0
  have hcomparison :
      a * u - d < (1 / 5 : ℝ) * (u - w) := by
    nlinarith
  have ht_scaled :
      2 * t * (u - w) < (1 / 5 : ℝ) * (u - w) := by
    rw [ht_identity]
    exact hcomparison
  have ht : t < 1 / 10 := by
    have hcancel :
        2 * t < (1 / 5 : ℝ) := by
      by_contra hnot
      have hge : (1 / 5 : ℝ) ≤ 2 * t := le_of_not_gt hnot
      have hmul :
          (1 / 5 : ℝ) * (u - w) ≤ 2 * t * (u - w) :=
        mul_le_mul_of_nonneg_right hge huw.le
      exact (not_lt_of_ge hmul) ht_scaled
    linarith
  have ht_sq : t ^ 2 < 1 / 100 := by
    have hprod :=
      mul_pos ht0 (sub_pos.mpr ht)
    nlinarith
  have hb_identity :
      b = u + w + 2 * a * t - 4 * t ^ 2 := by
    dsimp [w, t]
    ring
  have hat : 0 < 2 * a * t := by positivity
  rw [hb_identity] at hb
  nlinarith

end Submission.StageFourQuartic
