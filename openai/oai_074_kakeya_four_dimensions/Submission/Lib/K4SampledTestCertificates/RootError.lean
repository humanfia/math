/- Adapted from: here:o267 (session x1028).
   Original scalar proof for the post-test certificate consumer. -/
import Mathlib

namespace Submission.Lib.K4SampledTestCertificates

noncomputable section

/-- Two derivatives with the same chosen sign have no cancellation. -/
private lemma abs_le_abs_add_of_common_sign (a b sigma : ℝ)
    (ha : 0 < a*sigma) (hb : 0 < b*sigma) : |a| ≤ |a+b| := by
  rcases mul_pos_iff.mp ha with ⟨ha,hs⟩ | ⟨ha,hs⟩ <;>
    rcases mul_pos_iff.mp hb with ⟨hb,hs'⟩ | ⟨hb,hs'⟩
  · rw [abs_of_pos ha,abs_of_pos (add_pos ha hb)]
    linarith only [hb]
  · linarith only [hs,hs']
  · linarith only [hs,hs']
  · rw [abs_of_neg ha,abs_of_neg (add_neg ha hb)]
    linarith only [hb]

/-- A same-sign exact quadratic root is close to an actual approximate
root with a derivative floor. This needs no prescribed sample direction. -/
theorem band_of_native_fit {a eps A phi bu cu sigma w : ℝ}
    (hA : 2 ≤ A) (heps : 0 < eps)
    (hroot : a*phi^2+bu*phi+cu = 0) (hsign : 0 < (2*a*phi+bu)*sigma)
    (hfit : |a*w^2+bu*w+cu| ≤ eps) (hwsign : 0 < (2*a*w+bu)*sigma)
    (hlo : A⁻¹ ≤ |2*a*w+bu|) (_hhi : |2*a*w+bu| ≤ A)
    (_hsmall : 4*|a| * eps ≤ (2*A^2)⁻¹) : |w-phi| ≤ eps*A^19 := by
  have hA0 : 0 < A := by linarith only [hA]
  have hsum := abs_le_abs_add_of_common_sign (2*a*w+bu) (2*a*phi+bu) sigma hwsign hsign
  have hid : (w-phi)*((2*a*w+bu)+(2*a*phi+bu)) = 2*(a*w^2+bu*w+cu) := by
    nlinarith only [hroot]
  have hproduct : |w-phi| * |((2*a*w+bu)+(2*a*phi+bu))| ≤ 2*eps := by
    rw [← abs_mul,hid,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hfit (by norm_num)
  have hscale : |w-phi| * A⁻¹ ≤ 2*eps :=
    (mul_le_mul_of_nonneg_left (hlo.trans hsum) (abs_nonneg _)).trans hproduct
  have hnear : |w-phi| ≤ 2*eps*A := by
    have hh := mul_le_mul_of_nonneg_right hscale hA0.le
    simpa only [mul_assoc,inv_mul_cancel₀ hA0.ne',mul_one] using hh
  have hA1 : 1 ≤ A := by linarith only [hA]
  have hpow : 2*A ≤ A^19 := by
    calc
      _ ≤ A*A := mul_le_mul_of_nonneg_right hA hA0.le
      _ = A^2 := by ring
      _ ≤ A^19 := pow_le_pow_right₀ hA1 (by norm_num)
  exact hnear.trans (by nlinarith only [mul_nonneg heps.le (sub_nonneg.mpr hpow)])

end

end Submission.Lib.K4SampledTestCertificates
