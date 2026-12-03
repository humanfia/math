import Submission.Obl.br3_continuous_normal_strip_l2.StripRows

open MeasureTheory Set
open scoped ComplexConjugate

namespace Submission.Obl.br3_continuous_normal_strip_l2

set_option backward.isDefEq.respectTransparency false

/-- Convert the raw signed tangent-separation kernel to the Gram kernel in the
chosen frame, with the Cauchy majorant used by the continuous Schur estimate. -/
theorem physical_kernel_of_difference_bound
    (φ : Plane → Plane → ℝ) (b : ℝ → ℝ) (U : Plane →ₗᵢ[ℝ] Plane)
    {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hraw : ∀ (x0 τ v w : Plane) (T : ℝ), ‖τ‖ = 1 →
      ‖(v - w) - T • τ‖ ≤ 2 * s →
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((((s ^ 2)⁻¹ * (φ (x0 + t • τ) v - φ (x0 + t • τ) w)) : ℝ) : ℂ))‖ ≤
        s * B / (1 + |T| / s) ^ 2) :
    ∀ x0 v w, |(U (v - w)) 1| ≤ 2 * s →
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * φ (x0 + t • frameDirection U 0) v : ℝ) : ℂ)) *
        conj (Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * φ (x0 + t • frameDirection U 0) w : ℝ) : ℂ)))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s) := by
  intro x0 v w hnormal
  let T := (U (v - w)) 0
  have herr : ‖(v - w) - T • frameDirection U 0‖ ≤ 2 * s := by
    rw [norm_frame_tangent_residual]
    exact hnormal
  have h := hraw x0 (frameDirection U 0) v w T (norm_frameDirection U 0) herr
  have hproduct (t : ℝ) :
      ((b (t / s) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * φ (x0 + t • frameDirection U 0) v : ℝ) : ℂ)) *
        conj (Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * φ (x0 + t • frameDirection U 0) w : ℝ) : ℂ))) =
      ((b (t / s) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((((s ^ 2)⁻¹ * (φ (x0 + t • frameDirection U 0) v -
          φ (x0 + t • frameDirection U 0) w)) : ℝ) : ℂ)) := by
    simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [zpow_neg, zpow_ofNat, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  simp_rw [hproduct]
  apply h.trans
  have hswap : (U (w - v)) 0 = -T := by
    rw [show w - v = -(v - w) by abel, map_neg, PiLp.neg_apply]
  have hden : 1 + (T / s) ^ 2 ≤ (1 + |T| / s) ^ 2 := by
    have ha : |T| / s = |T / s| := by rw [abs_div, abs_of_pos hs]
    rw [ha]
    nlinarith [abs_nonneg (T / s), sq_abs (T / s)]
  calc
    s * B / (1 + |T| / s) ^ 2 ≤ s * B / (1 + (T / s) ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hs.le hB) (by positivity) hden
    _ = B * s * tangentDecay ((U (w - v)) 0 / s) := by
      rw [hswap, neg_div, tangentDecay, neg_sq, div_eq_mul_inv]
      ring

end Submission.Obl.br3_continuous_normal_strip_l2
