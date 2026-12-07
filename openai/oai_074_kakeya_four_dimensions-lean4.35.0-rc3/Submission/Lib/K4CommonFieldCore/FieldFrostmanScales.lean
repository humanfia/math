/- Adapted from: here:o250
Session x0877. -/
import Submission.Lib.K4CommonFieldCore.FieldPowers

namespace Submission.Lib.K4CommonFieldCore.FieldPower

/-- Frostman decay at the two radii used in direction selection and in
excluding velocities close to the selected axes. -/
theorem frostman_radii {H G Z δ S : ℝ} (hH : 2 ≤ H) (hS : 0 < S)
    (hG : G=H^(1+10/S)) (hZ : H^200*G^10 ≤ Z)
    (hδ : 0 < δ) (hδG : δ ≤ G⁻¹) (hδZ : δ ≤ Z⁻¹) :
    δ ≤ G⁻¹+δ ∧ G⁻¹+δ ≤ 1 ∧ H*(G⁻¹+δ)^S ≤ H⁻¹^4 ∧
      δ ≤ Z⁻¹+2*δ ∧ Z⁻¹+2*δ ≤ 1 ∧ H*(Z⁻¹+2*δ)^S ≤ H⁻¹^4 := by
  have hH0 : 0 < H := by linarith only [hH]
  have hH1 : 1 ≤ H := by linarith only [hH]
  have hG0 : 0 < G := by rw [hG]; positivity
  have hp : 1 ≤ 1+10/S := le_add_of_nonneg_right (by positivity)
  have hHG : H ≤ G := by
    calc H = H^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ H^(1+10/S) := Real.rpow_le_rpow_of_exponent_le hH1 hp
      _ = G := hG.symm
  have hG1 : 1 ≤ G := hH1.trans hHG
  obtain ⟨hZ2,hB1,hK,haxes,h95,h36,h12,hbeta⟩ := frame_bounds hH hG1 hZ
  have hZ0 : 0 < Z := by linarith only [hZ2]
  have hZ3 : 3 ≤ Z := by linarith only [hH,h36]
  have hG2 : 2 ≤ G := hH.trans hHG
  have hGin : 2*G⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one hG0]
    exact hG2
  have hZin : 3*Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one hZ0]
    exact hZ3
  have hdirEq : H*(H/G)^S = H^(-9:ℝ) := by
    calc _ = H^(1+(1-(1+10/S))*S) := by
          rw [Real.rpow_add hH0,Real.rpow_one,Real.rpow_mul hH0.le,
            Real.rpow_sub hH0,Real.rpow_one,← hG]
      _ = _ := by congr 1; field_simp; ring
  have hGpow : H^((1+10/S)*10)=G^10 := by
    rw [Real.rpow_mul hH0.le,← hG]
    norm_num
  have hfarEq : H*(H^2/G^10)^S = H^(-99-8*S) := by
    calc _ = H^(1+(2-(1+10/S)*10)*S) := by
          rw [Real.rpow_add hH0,Real.rpow_one,Real.rpow_mul hH0.le,
            Real.rpow_sub hH0,Real.rpow_two,hGpow]
      _ = _ := by congr 1; field_simp; ring
  have hsmall : H^(-9:ℝ) ≤ H⁻¹^4 := by
    calc _ ≤ H^(-4:ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = H⁻¹^4 := by rw [Real.rpow_neg hH0.le,Real.rpow_ofNat,inv_pow]
  have hZG : G^10 ≤ Z := by
    calc G^10 ≤ H^200*G^10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH1)
      _ ≤ Z := hZ
  refine ⟨by linarith only [inv_pos.mpr hG0],(by linarith only [hδG,hGin]),?_,
    by linarith only [inv_pos.mpr hZ0,hδ],
    (by linarith only [hδZ,hZin]),?_⟩
  · calc H*(G⁻¹+δ)^S ≤ H*(H/G)^S := by
          gcongr
          calc G⁻¹+δ ≤ 2*G⁻¹ := by linarith only [hδG]
            _ ≤ H*G⁻¹ := mul_le_mul_of_nonneg_right hH (by positivity)
            _ = H/G := by rw [div_eq_mul_inv]
      _ = H^(-9:ℝ) := hdirEq
      _ ≤ H⁻¹^4 := hsmall
  · have hHsq : 3 ≤ H^2 := by nlinarith only [hH]
    calc H*(Z⁻¹+2*δ)^S ≤ H*(H^2/G^10)^S := by
          gcongr
          calc Z⁻¹+2*δ ≤ 3*Z⁻¹ := by linarith only [hδZ]
            _ ≤ H^2*Z⁻¹ := mul_le_mul_of_nonneg_right hHsq (by positivity)
            _ = H^2/Z := by rw [div_eq_mul_inv]
            _ ≤ H^2/G^10 := div_le_div_of_nonneg_left (by positivity) (by positivity) hZG
      _ = H^(-99-8*S) := hfarEq
      _ ≤ H^(-9:ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith only [hS])
      _ ≤ H⁻¹^4 := hsmall

end Submission.Lib.K4CommonFieldCore.FieldPower
