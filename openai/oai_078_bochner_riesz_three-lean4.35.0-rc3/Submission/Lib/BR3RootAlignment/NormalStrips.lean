/-
Adapted from: here:o139
General finite entropy and normal-strip helpers developed by x0595.
Original LOT source provenance is preserved at the adapted proof.
-/

import Submission.Lib.BR3PacketCut.IntersectionEntropy

namespace Submission.Lib.BR3RootAlignment.Cut

/-- Only the normal strips matter in a transverse intersection. The
broad coordinates can be arbitrarily large, and the two strip centers
need not agree. -/
theorem normal_strip_intersection_distance {ε e d C : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 ≤ d) {r₁ r₂ z₁ z₂ u v : ℂ} (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : ε ^ d ≤ |(r₂ / r₁).im|)
    (hu₁ : |((u - z₁) * r₁).im| ≤ C * ε ^ e) (hv₁ : |((v - z₁) * r₁).im| ≤ C * ε ^ e)
    (hu₂ : |((u - z₂) * r₂).im| ≤ C * ε ^ e) (hv₂ : |((v - z₂) * r₂).im| ≤ C * ε ^ e) :
    ‖u - v‖ ≤ 6 * C * ε ^ (e - d) := by
  let B := |((u - z₁) * r₁).re| + |((v - z₁) * r₁).re| +
    |((u - z₂) * r₂).re| + |((v - z₂) * r₂).re|
  have hB₁ : |((u - z₁) * r₁).re| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg (((u - z₁) * r₁).re), abs_nonneg (((v - z₁) * r₁).re),
      abs_nonneg (((u - z₂) * r₂).re), abs_nonneg (((v - z₂) * r₂).re)]
  have hB₂ : |((v - z₁) * r₁).re| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg (((u - z₁) * r₁).re), abs_nonneg (((v - z₁) * r₁).re),
      abs_nonneg (((u - z₂) * r₂).re), abs_nonneg (((v - z₂) * r₂).re)]
  have hB₃ : |((u - z₂) * r₂).re| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg (((u - z₁) * r₁).re), abs_nonneg (((v - z₁) * r₁).re),
      abs_nonneg (((u - z₂) * r₂).re), abs_nonneg (((v - z₂) * r₂).re)]
  have hB₄ : |((v - z₂) * r₂).re| ≤ B := by
    dsimp [B]
    linarith [abs_nonneg (((u - z₁) * r₁).re), abs_nonneg (((v - z₁) * r₁).re),
      abs_nonneg (((u - z₂) * r₂).re), abs_nonneg (((v - z₂) * r₂).re)]
  have ha : 0 < |(r₂ / r₁).im| := (Real.rpow_pos_of_pos hε d).trans_le hangle
  have hrect := Submission.Lib.BR3Transport.rectangle_intersection_cover hr₁ hr₂ ha
    (show Submission.Lib.BR3Transport.InRectangle u z₁ r₁ B (C * ε ^ e) from ⟨hB₁, hu₁⟩)
    (show Submission.Lib.BR3Transport.InRectangle v z₁ r₁ B (C * ε ^ e) from ⟨hB₂, hv₁⟩)
    (show Submission.Lib.BR3Transport.InRectangle u z₂ r₂ B (C * ε ^ e) from ⟨hB₃, hu₂⟩)
    (show Submission.Lib.BR3Transport.InRectangle v z₂ r₂ B (C * ε ^ e) from ⟨hB₄, hv₂⟩)
  have hscale : ε ^ e ≤ ε ^ (e - d) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hfirst : 4 * (C * ε ^ e) / |(r₂ / r₁).im| ≤ 4 * C * ε ^ (e - d) := by
    apply (div_le_iff₀ ha).mpr
    have hh := mul_le_mul_of_nonneg_left hangle (by positivity : 0 ≤ 4 * C * ε ^ (e - d))
    have heq : ε ^ (e - d) * ε ^ d = ε ^ e := by rw [← Real.rpow_add hε]; congr 1; ring
    nlinarith
  calc
    _ = ‖(u - v) * r₁‖ := by rw [norm_mul, hr₁, mul_one]
    _ ≤ |((u - v) * r₁).re| + |((u - v) * r₁).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 4 * (C * ε ^ e) / |(r₂ / r₁).im| + 2 * (C * ε ^ e) := add_le_add hrect.1 hrect.2
    _ ≤ _ := by nlinarith


/-- The projective sine of two unit frames obeys the triangle inequality.
This is invariant under changing the sign of any frame. -/
theorem normal_sine_triangle {r₁ r₂ r₃ : ℂ}
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1) (hr₃ : ‖r₃‖ = 1) :
    |(r₁ / r₃).im| ≤ |(r₁ / r₂).im| + |(r₂ / r₃).im| := by
  have hr₂ne : r₂ ≠ 0 := by intro hz; simpa [hz] using hr₂
  have hr₃ne : r₃ ≠ 0 := by intro hz; simpa [hz] using hr₃
  have hq : ‖r₁ / r₂‖ = 1 := by rw [norm_div, hr₁, hr₂, div_self one_ne_zero]
  have hq' : ‖r₂ / r₃‖ = 1 := by rw [norm_div, hr₂, hr₃, div_self one_ne_zero]
  have hre := (Complex.abs_re_le_norm (r₁ / r₂)).trans_eq hq
  have hre' := (Complex.abs_re_le_norm (r₂ / r₃)).trans_eq hq'
  have heq : r₁ / r₃ = (r₁ / r₂) * (r₂ / r₃) := by field_simp
  rw [heq, Complex.mul_im]
  calc
    _ ≤ |(r₁ / r₂).re * (r₂ / r₃).im| + |(r₁ / r₂).im * (r₂ / r₃).re| := abs_add_le _ _
    _ = |(r₁ / r₂).re| * |(r₂ / r₃).im| + |(r₁ / r₂).im| * |(r₂ / r₃).re| := by
      rw [abs_mul, abs_mul]
    _ ≤ 1 * |(r₂ / r₃).im| + |(r₁ / r₂).im| * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hre (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hre' (abs_nonneg _))
    _ = _ := by ring

/-- A normal predicted to accuracy O(eps^(4h)) preserves a transverse
eps^h separation from an assigned earlier cap, with separation eps^(2h).
The precision is chosen before every frame and prediction table. -/
theorem exists_predicted_angle_precision {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
      ∀ (assigned actual predict : ℂ), ‖assigned‖ = 1 → ‖actual‖ = 1 → ‖predict‖ = 1 →
        ε ^ h ≤ |(assigned / predict).im| →
        |(actual / predict).im| ≤ C * ε ^ (4 * h) →
        ε ^ (2 * h) ≤ |(assigned / actual).im| := by
  refine ⟨Real.exp (-Real.log (C + 1) / h), Real.exp_pos _, ?_⟩
  intro ε hε hsmall assigned actual predict ha hb hc hfar hclose
  have hε1 : ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hlog := Real.log_lt_log hε (hsmall.trans_le (min_le_left _ _))
  rw [Real.log_exp] at hlog
  have hlog' := (lt_div_iff₀ hh).mp hlog
  have hbudget : (C + 1) * ε ^ h ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity : 0 < (C + 1) * ε ^ h) zero_lt_one).mp
    rw [Real.log_one, Real.log_mul (by positivity : C + 1 ≠ 0)
      (Real.rpow_pos_of_pos hε h).ne', Real.log_rpow hε]
    linarith
  have htwo : ε ^ (2 * h) = ε ^ h * ε ^ h := by rw [← Real.rpow_add hε]; congr 1; ring
  have hfour : ε ^ (4 * h) ≤ ε ^ (2 * h) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hbudget (Real.rpow_pos_of_pos hε h).le
  have hgain : ε ^ (2 * h) + C * ε ^ (4 * h) ≤ ε ^ h := by
    rw [htwo] at hfour ⊢
    nlinarith
  have htriangle := normal_sine_triangle ha hb hc
  linarith

end Submission.Lib.BR3RootAlignment.Cut
