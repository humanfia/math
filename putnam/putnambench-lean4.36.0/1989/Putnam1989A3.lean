import Mathlib
open Complex

/--
Prove that if
\[
11z^{10}+10iz^9+10iz-11=0,
\]
then $|z|=1.$ (Here $z$ is a complex number and $i^2=-1$.)
-/
theorem putnam_1989_a3
(z : ℂ)
(hz : 11 * z ^ 10 + 10 * I * z ^ 9 + 10 * I * z - 11 = 0)
: (‖z‖ = 1) :=
by
  let r : ℝ := Complex.normSq z
  have hr_nonneg : 0 ≤ r := by
    simpa [r] using Complex.normSq_nonneg z
  have hlin : r ^ 9 * (121 * r + 220 * z.im + 100) =
      121 + 220 * z.im + 100 * r := by
    have hfact : z ^ 9 * (11 * z + 10 * I) = 11 - 10 * I * z := by
      linear_combination hz
    have hnorm : Complex.normSq (z ^ 9 * (11 * z + 10 * I)) =
        Complex.normSq (11 - 10 * I * z) := by
      rw [hfact]
    rw [Complex.normSq_mul, map_pow] at hnorm
    simp [r, Complex.normSq_apply] at hnorm ⊢
    ring_nf at hnorm ⊢
    exact hnorm
  have hb_sq : z.im ^ 2 ≤ r := by
    simpa [r, pow_two] using Complex.im_sq_le_normSq z
  have hsq_eq :
      (121 * r ^ 10 + 100 * r ^ 9 - 100 * r - 121) ^ 2 =
        (220 * z.im * (r ^ 9 - 1)) ^ 2 := by
    have hneg : 121 * r ^ 10 + 100 * r ^ 9 - 100 * r - 121 =
        -(220 * z.im * (r ^ 9 - 1)) := by
      nlinarith [hlin]
    rw [hneg]
    ring
  have him_bound : (220 * z.im * (r ^ 9 - 1)) ^ 2 ≤
      220 ^ 2 * r * (r ^ 9 - 1) ^ 2 := by
    have hnonneg : 0 ≤ (220:ℝ) ^ 2 * (r ^ 9 - 1) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hb_sq hnonneg
    nlinarith
  have hmain_le :
      (121 * r ^ 10 + 100 * r ^ 9 - 100 * r - 121) ^ 2 ≤
        220 ^ 2 * r * (r ^ 9 - 1) ^ 2 := by
    rw [hsq_eq]
    exact him_bound
  have hfactor :
      (121 * r ^ 10 + 100 * r ^ 9 - 100 * r - 121) ^ 2
          - 220 ^ 2 * r * (r ^ 9 - 1) ^ 2 =
        (r - 1) ^ 2 *
          (121 * r ^ 10 - 100 * r ^ 9 + 42 * r ^ 5 - 100 * r + 121) *
          (121 * r ^ 8 + 142 * r ^ 7 + 163 * r ^ 6 + 184 * r ^ 5 +
            205 * r ^ 4 + 184 * r ^ 3 + 163 * r ^ 2 + 142 * r + 121) := by
    ring
  have hprod_nonpos :
      (r - 1) ^ 2 *
          (121 * r ^ 10 - 100 * r ^ 9 + 42 * r ^ 5 - 100 * r + 121) *
          (121 * r ^ 8 + 142 * r ^ 7 + 163 * r ^ 6 + 184 * r ^ 5 +
            205 * r ^ 4 + 184 * r ^ 3 + 163 * r ^ 2 + 142 * r + 121) ≤ 0 := by
    have hdiff :
        (121 * r ^ 10 + 100 * r ^ 9 - 100 * r - 121) ^ 2
            - 220 ^ 2 * r * (r ^ 9 - 1) ^ 2 ≤ 0 := by
      nlinarith [hmain_le]
    nlinarith [hfactor, hdiff]
  have hF_pos : 0 < 121 * r ^ 10 - 100 * r ^ 9 + 42 * r ^ 5 - 100 * r + 121 := by
    have hdecomp :
        121 * r ^ 10 - 100 * r ^ 9 + 42 * r ^ 5 - 100 * r + 121 =
          21 * (r ^ 10 + 1) + 42 * r ^ 5 +
            100 * (r - 1) ^ 2 * (r ^ 2 + r + 1) * (r ^ 6 + r ^ 3 + 1) := by
      ring
    rw [hdecomp]
    positivity
  have hG_pos : 0 <
      121 * r ^ 8 + 142 * r ^ 7 + 163 * r ^ 6 + 184 * r ^ 5 +
        205 * r ^ 4 + 184 * r ^ 3 + 163 * r ^ 2 + 142 * r + 121 := by
    positivity
  have hr_eq : r = 1 := by
    by_contra hrne
    have hsquare_pos : 0 < (r - 1) ^ 2 := by
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hrne)
    have hprod_pos :
        0 < (r - 1) ^ 2 *
          (121 * r ^ 10 - 100 * r ^ 9 + 42 * r ^ 5 - 100 * r + 121) *
          (121 * r ^ 8 + 142 * r ^ 7 + 163 * r ^ 6 + 184 * r ^ 5 +
            205 * r ^ 4 + 184 * r ^ 3 + 163 * r ^ 2 + 142 * r + 121) := by
      positivity
    nlinarith
  have hnorm_sq : ‖z‖ ^ 2 = (1:ℝ) := by
    simpa [r, hr_eq] using Complex.sq_norm z
  nlinarith [norm_nonneg z]
