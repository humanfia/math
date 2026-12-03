/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/Anisotropic.lean
-/

import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Submission.Lib.BR3Transport

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-- Compress the normal coordinate in the standard complex frame. -/
def compress (s : ℝ) (z : ℂ) : ℂ := Complex.mk z.re (s * z.im)

@[simp] theorem compress_re (s : ℝ) (z : ℂ) : (compress s z).re = z.re := rfl

@[simp] theorem compress_im (s : ℝ) (z : ℂ) : (compress s z).im = s * z.im := rfl

theorem compress_add (s : ℝ) (z w : ℂ) :
    compress s (z + w) = compress s z + compress s w := by
  apply Complex.ext <;> simp [compress] <;> ring

theorem compress_sub (s : ℝ) (z w : ℂ) :
    compress s (z - w) = compress s z - compress s w := by
  apply Complex.ext <;> simp [compress] <;> ring

theorem compress_smul (s t : ℝ) (z : ℂ) :
    compress s (t • z) = t • compress s z := by
  apply Complex.ext <;> simp [compress] <;> ring

theorem compress_comp (s t : ℝ) (z : ℂ) :
    compress s (compress t z) = compress (s * t) z := by
  apply Complex.ext <;> simp [compress] <;> ring

@[simp] theorem compress_one (z : ℂ) : compress 1 z = z := by
  apply Complex.ext <;> simp [compress]

theorem compress_norm_sq (s : ℝ) (z : ℂ) :
    ‖compress s z‖ ^ 2 = z.re ^ 2 + s ^ 2 * z.im ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, compress]
  ring

theorem compress_norm_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ℂ) :
    ‖compress s z‖ ≤ ‖z‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs, hs1]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [compress_norm_sq, hz]
  have hh := mul_le_mul_of_nonneg_right hs2 (sq_nonneg z.im)
  nlinarith only [hh]

theorem mul_norm_le_compress {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (z : ℂ) :
    s * ‖z‖ ≤ ‖compress s z‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs, hs1]
  have hp := mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg z.re)
  apply (sq_le_sq₀ (mul_nonneg hs (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, compress_norm_sq, hz]
  nlinarith only [hp]

/-- The signed area of the compressed orthonormal frame. -/
theorem compress_frame_det {r : ℂ} (hr : ‖r‖ = 1) (s : ℝ) :
    ((compress s (Complex.I * star r)) * star (compress s (star r))).im = s := by
  have hh : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hn := Complex.sq_norm r
    rw [hr] at hn
    simpa only [Complex.normSq_apply, one_pow, pow_two, one_mul] using hn.symm
  simp only [compress, Complex.star_def, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, zero_mul, one_mul, zero_sub,
    mul_zero, sub_zero]
  linear_combination s * hh

/-- A unit complex frame whose real axis is the direction of `u`. -/
noncomputable def unitFrame (u : ℂ) : ℂ := ‖u‖⁻¹ • star u

theorem unitFrame_norm {u : ℂ} (hu : u ≠ 0) : ‖unitFrame u‖ = 1 := by
  simp [unitFrame, hu]

theorem mul_unitFrame (u v : ℂ) :
    v * unitFrame u = ‖u‖⁻¹ • (v * star u) := by
  simp [unitFrame, Complex.real_smul]
  ring

theorem self_mul_unitFrame {u : ℂ} (hu : u ≠ 0) :
    u * unitFrame u = (‖u‖ : ℂ) := by
  rw [mul_unitFrame, Complex.star_def, Complex.mul_conj']
  simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
  congr 1
  field_simp

theorem mul_unitFrame_im (u v : ℂ) :
    (v * unitFrame u).im = (v * star u).im / ‖u‖ := by
  rw [mul_unitFrame]
  simp only [Complex.smul_im, smul_eq_mul]
  ring

/-- A parallelogram is controlled by its longer image edge and its area. -/
theorem parallelogram_frame_bounds {u v z : ℂ} {X Y : ℝ}
    (hu : u ≠ 0) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hdom : Y * ‖v‖ ≤ X * ‖u‖)
    (hre : |z.re| ≤ X) (him : |z.im| ≤ Y) :
    |(((z.re • u + z.im • v) : ℂ) * unitFrame u).re| ≤ 2 * (X * ‖u‖) ∧
    |(((z.re • u + z.im • v) : ℂ) * unitFrame u).im| ≤
      Y * |(v * star u).im| / ‖u‖ := by
  have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hcross : |(v * unitFrame u).re| ≤ ‖v‖ := by
    calc
      |(v * unitFrame u).re| ≤ ‖v * unitFrame u‖ := Complex.abs_re_le_norm _
      _ = ‖v‖ := by rw [norm_mul, unitFrame_norm hu, mul_one]
  have heq : (z.re • u + z.im • v) * unitFrame u =
      z.re • (‖u‖ : ℂ) + z.im • (v * unitFrame u) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, self_mul_unitFrame hu]
  rw [heq]
  constructor
  · simp only [Complex.add_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
    calc
      |z.re * ‖u‖ + z.im * (v * unitFrame u).re| ≤
          |z.re| * ‖u‖ + |z.im| * |(v * unitFrame u).re| := by
        simpa only [abs_mul, abs_of_nonneg (norm_nonneg u)] using abs_add_le
          (z.re * ‖u‖) (z.im * (v * unitFrame u).re)
      _ ≤ X * ‖u‖ + Y * ‖v‖ := add_le_add
        (mul_le_mul_of_nonneg_right hre hnorm.le)
        (mul_le_mul him hcross (abs_nonneg _) hY)
      _ ≤ 2 * (X * ‖u‖) := by linarith
  · simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_eq_mul,
      mul_zero, zero_add, abs_mul, mul_unitFrame_im, abs_div,
      abs_of_nonneg (norm_nonneg u)]
    exact (mul_le_mul_of_nonneg_right him (by positivity)).trans_eq (by ring)

theorem compress_decomposition {r : ℂ} (hr : ‖r‖ = 1) (s : ℝ) (z : ℂ) :
    compress s z = (z * r).re • compress s (star r) +
      (z * r).im • compress s (Complex.I * star r) := by
  have hrstar : r * star r = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hr]
    norm_num
  have hz : z = (z * r).re • star r + (z * r).im • (Complex.I * star r) := by
    calc
      z = (z * r) * star r := by rw [mul_assoc, hrstar, mul_one]
      _ = ((z * r).re • (1 : ℂ) + (z * r).im • Complex.I) * star r := by
        congr 1
        apply Complex.ext <;> simp
      _ = _ := by simp only [add_mul, smul_mul_assoc, one_mul]
  conv_lhs => rw [hz]
  rw [compress_add, compress_smul, compress_smul]

/-- Compression takes any rectangle to a rectangle with controlled longest
side and exactly the prescribed area, up to an absolute covering factor. -/
theorem compress_rectangle_shape {s X Y : ℝ} {r : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X)
    (hr : ‖r‖ = 1) :
    ∃ M N : ℝ, ∃ R : ℂ,
      0 < M ∧ 0 < N ∧ ‖R‖ = 1 ∧ M ≤ X ∧ X * s ≤ M ∧ N ≤ M ∧
      M * N = X * Y * s ∧
      ∀ z : ℂ, InRectangle z 0 r X Y →
        InRectangle (compress s z) 0 R (2 * M) (2 * N) := by
  let u := compress s (star r)
  let v := compress s (Complex.I * star r)
  have hru : ‖star r‖ = 1 := by simpa using hr
  have hrv : ‖Complex.I * star r‖ = 1 := by simp [norm_mul, hr]
  have huL : s ≤ ‖u‖ := by
    simpa only [hru, mul_one] using mul_norm_le_compress hs.le hs1 (star r)
  have hvL : s ≤ ‖v‖ := by
    simpa only [hrv, mul_one] using mul_norm_le_compress hs.le hs1 (Complex.I * star r)
  have huU : ‖u‖ ≤ 1 := (compress_norm_le hs.le hs1 (star r)).trans_eq hru
  have hvU : ‖v‖ ≤ 1 := (compress_norm_le hs.le hs1 (Complex.I * star r)).trans_eq hrv
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hs.trans_le huL)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hs.trans_le hvL)
  have hdet : (v * star u).im = s := compress_frame_det hr s
  have hdet' : (u * star v).im = -s := by
    have heq : (u * star v).im = -(v * star u).im := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [heq, hdet]
  have harea : s ≤ ‖u‖ * ‖v‖ := by
    calc
      s = |(v * star u).im| := by rw [hdet, abs_of_pos hs]
      _ ≤ ‖v * star u‖ := Complex.abs_im_le_norm _
      _ = ‖u‖ * ‖v‖ := by rw [norm_mul, norm_star, mul_comm]
  let M := max (X * ‖u‖) (Y * ‖v‖)
  let N := X * Y * s / M
  have hMu : X * ‖u‖ ≤ M := le_max_left _ _
  have hMv : Y * ‖v‖ ≤ M := le_max_right _ _
  have hM : 0 < M := (mul_pos hX (hs.trans_le huL)).trans_le hMu
  have hN : 0 < N := div_pos (by positivity) hM
  have hMX : M ≤ X := by
    apply max_le
    · nlinarith only [huU, hX]
    · have hh := mul_le_mul_of_nonneg_left hvU hY.le
      nlinarith only [hh, hYX]
  have hXM : X * s ≤ M := (mul_le_mul_of_nonneg_left huL hX.le).trans hMu
  have hMN : M * N = X * Y * s := by
    dsimp only [N]
    field_simp
  have hNM : N ≤ M := by
    have hprod : X * Y * s ≤ (X * ‖u‖) * (Y * ‖v‖) := by
      have hh := mul_le_mul_of_nonneg_left harea (mul_nonneg hX.le hY.le)
      nlinarith only [hh]
    have hprod' : (X * ‖u‖) * (Y * ‖v‖) ≤ M * M :=
      mul_le_mul hMu hMv (by positivity) hM.le
    exact (mul_le_mul_iff_right₀ hM).mp (by nlinarith only [hMN, hprod, hprod'])
  by_cases hdom : Y * ‖v‖ ≤ X * ‖u‖
  · have hMeq : M = X * ‖u‖ := max_eq_left hdom
    refine ⟨M, N, unitFrame u, hM, hN, unitFrame_norm hu0,
      hMX, hXM, hNM, hMN, ?_⟩
    intro z hz
    have hb := parallelogram_frame_bounds hu0 hX.le hY.le hdom
      (by simpa only [InRectangle, sub_zero] using hz.1)
      (by simpa only [InRectangle, sub_zero] using hz.2)
    change InRectangle (compress s z) 0 (unitFrame u) (2 * M) (2 * N)
    unfold InRectangle
    simp only [sub_zero]
    rw [compress_decomposition hr]
    change |(((z * r).re • u + (z * r).im • v) * unitFrame u).re| ≤ 2 * M ∧
      |(((z * r).re • u + (z * r).im • v) * unitFrame u).im| ≤ 2 * N
    refine ⟨by simpa only [hMeq] using hb.1, hb.2.trans ?_⟩
    rw [hdet, abs_of_pos hs]
    have heq : Y * s / ‖u‖ = N := by
      dsimp only [N]
      rw [hMeq]
      field_simp
    rw [heq]
    linarith only [hN]
  · have hdom' : X * ‖u‖ ≤ Y * ‖v‖ := (lt_of_not_ge hdom).le
    have hMeq : M = Y * ‖v‖ := max_eq_right hdom'
    refine ⟨M, N, unitFrame v, hM, hN, unitFrame_norm hv0,
      hMX, hXM, hNM, hMN, ?_⟩
    intro z hz
    have hb := parallelogram_frame_bounds (z := Complex.mk (z * r).im (z * r).re)
      hv0 hY.le hX.le hdom'
      (by simpa only [InRectangle, sub_zero] using hz.2)
      (by simpa only [InRectangle, sub_zero] using hz.1)
    simp only at hb
    change InRectangle (compress s z) 0 (unitFrame v) (2 * M) (2 * N)
    unfold InRectangle
    simp only [sub_zero]
    rw [compress_decomposition hr]
    change |(((z * r).re • u + (z * r).im • v) * unitFrame v).re| ≤ 2 * M ∧
      |(((z * r).re • u + (z * r).im • v) * unitFrame v).im| ≤ 2 * N
    rw [add_comm]
    refine ⟨by simpa only [hMeq] using hb.1, hb.2.trans ?_⟩
    rw [hdet', abs_neg, abs_of_pos hs]
    have heq : X * s / ‖v‖ = N := by
      dsimp only [N]
      rw [hMeq]
      field_simp
    rw [heq]
    linarith only [hN]

end Submission.Obl.br3_particle_predictable_angle_localization
