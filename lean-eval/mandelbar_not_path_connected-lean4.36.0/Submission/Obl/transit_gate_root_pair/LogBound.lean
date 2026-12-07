import Submission.Port.RealIrreducible
import Mathlib

noncomputable section
open Complex

namespace Submission.Obl.transit_gate_root_pair

/-- Removing the simple pole of the reciprocal logarithm gives a bounded function. -/
lemma reciprocal_log_bound {lam : ℂ} (hlam : lam ≠ 1) (hclose : ‖lam - 1‖ ≤ 1 / 2) :
    ‖(Complex.log lam)⁻¹ - (lam - 1)⁻¹‖ ≤ 2 := by
  let v := lam - 1
  have hv : v ≠ 0 := sub_ne_zero.mpr hlam
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvle : ‖v‖ ≤ 1 / 2 := hclose
  have hlog : ‖Complex.log lam - v‖ ≤ ‖v‖ ^ 2 := by
    have h := Complex.norm_log_one_add_sub_self_le (show ‖v‖ < 1 by linarith)
    have hi : (1 - ‖v‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    have heq : 1 + v = lam := by dsimp [v]; ring
    rw [heq] at h
    nlinarith [sq_nonneg ‖v‖]
  have hlow : ‖v‖ / 2 ≤ ‖Complex.log lam‖ := by
    have h : ‖v‖ - ‖Complex.log lam‖ ≤ ‖Complex.log lam - v‖ := by
      calc
        _ ≤ ‖v - Complex.log lam‖ := norm_sub_norm_le v (Complex.log lam)
        _ = _ := norm_sub_rev _ _
    nlinarith [mul_nonneg hvpos.le (show 0 ≤ 1 / 2 - ‖v‖ by linarith)]
  have hlog0 : Complex.log lam ≠ 0 := by
    intro he
    rw [he, norm_zero] at hlow
    linarith
  rw [inv_sub_inv hlog0 hv, norm_div, norm_mul]
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hlog0) hvpos)).2
  rw [norm_sub_rev]
  nlinarith

/-- A bound for the sum of the reciprocal conjugate multipliers bounds the
imaginary part of the logarithmic period. -/
lemma logarithmic_period_bound {lam : ℂ} {K : ℝ} (hlam : lam ≠ 1)
    (hclose : ‖lam - 1‖ ≤ 1 / 2)
    (hK : ‖(lam - 1)⁻¹ + (starRingEnd ℂ lam - 1)⁻¹‖ ≤ K) :
    |((2 * (Real.pi : ℂ) * Complex.I) / Complex.log lam).im| ≤
      2 * Real.pi * (K / 2 + 2) := by
  have hre : |((lam - 1)⁻¹).re| ≤ K / 2 := by
    have h := (Complex.abs_re_le_norm ((lam - 1)⁻¹ + (starRingEnd ℂ lam - 1)⁻¹)).trans hK
    have he : ((lam - 1)⁻¹ + (starRingEnd ℂ lam - 1)⁻¹).re =
        2 * ((lam - 1)⁻¹).re := by
      have hc : (starRingEnd ℂ lam - 1)⁻¹ = starRingEnd ℂ ((lam - 1)⁻¹) := by
        simp
      rw [hc, Complex.add_re, Complex.conj_re]
      ring
    rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
    linarith
  have hlogre : |((Complex.log lam)⁻¹).re| ≤ K / 2 + 2 := by
    have hd := (Complex.abs_re_le_norm ((Complex.log lam)⁻¹ - (lam - 1)⁻¹)).trans
      (reciprocal_log_bound hlam hclose)
    have ha := abs_add_le (((lam - 1)⁻¹).re)
      (((Complex.log lam)⁻¹ - (lam - 1)⁻¹).re)
    simp only [Complex.sub_re] at ha hd
    rw [add_sub_cancel] at ha
    linarith
  have he : ((2 * (Real.pi : ℂ) * Complex.I) / Complex.log lam).im =
      2 * Real.pi * ((Complex.log lam)⁻¹).re := by
    simp [div_eq_mul_inv, Complex.mul_im, Complex.mul_re]
  rw [he, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  exact mul_le_mul_of_nonneg_left hlogre (by positivity)

end Submission.Obl.transit_gate_root_pair
