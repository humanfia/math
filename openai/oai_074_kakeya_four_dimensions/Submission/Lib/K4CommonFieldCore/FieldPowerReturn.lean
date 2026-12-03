/- Adapted from: here:o250
Session x0877. -/
import Submission.Lib.K4CommonFieldCore.FieldPowers

namespace Submission.Lib.K4CommonFieldCore.FieldPower

/-- The mass, coefficient, and two error losses of the analytic construction
are bounded by the same fixed power of the large parameter. -/
theorem return_budgets {H G Z δ ω e χb χv : ℝ}
    (hH : 2 ≤ H) (hG : 1 ≤ G) (hZ : H^200*G^10 ≤ Z) (he : 0 ≤ e) :
    let p := scales H G Z δ ω e χb χv
    p.coefficientBound ≤ Z^20 ∧ p.finalError ≤ Z^20*e ∧
      p.E ≤ Z^20*e ∧ 1/Z^20 ≤ p.m/2 := by
  dsimp only
  obtain ⟨hZ2,hB1,hKZ,haxesZ,h95,h36,h12,hbeta⟩ := frame_bounds hH hG hZ
  have hH0 : 0 < H := by linarith only [hH]
  have hZ0 : 0 < Z := by linarith only [hZ2]
  have hZ1 : 1 ≤ Z := by linarith only [hZ2]
  have hHZ : H ≤ Z := by linarith only [haxesZ,hH]
  have hGZ : G ≤ Z := by
    simpa only [pow_zero,one_mul,pow_one] using constant_monomial_le hH hG hZ 1 0 1 0
      (by norm_num) (by norm_num) (by norm_num)
  have hZ4 : 4 ≤ Z^2 := by nlinarith only [hZ2]
  have hcoef : (scales H G Z δ ω e χb χv).coefficientBound ≤ Z^10 := by
    change Z^2+4*(Z^2)^3/G⁻¹ ≤ Z^10
    rw [div_inv_eq_mul]
    calc _ = Z^2+4*Z^6*G := by ring
      _ ≤ Z^2+4*Z^6*Z := by gcongr
      _ = Z^2+4*Z^7 := by ring
      _ ≤ Z^9+Z^2*Z^7 := add_le_add (pow_le_pow_right₀ hZ1 (by norm_num))
        (mul_le_mul_of_nonneg_right hZ4 (by positivity))
      _ = 2*Z^9 := by ring
      _ ≤ Z*Z^9 := mul_le_mul_of_nonneg_right hZ2 (by positivity)
      _ = Z^10 := by ring
  have hmixeq : (scales H G Z δ ω e χb χv).mixedBound =
      73728*H^6*Z^8*(Z^4*e+H*e) := by
    dsimp [FieldScales.mixedBound,scales]
    field_simp
    ring
  have hZ14 : Z ≤ Z^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hZ1 (show 1 ≤ 4 by norm_num)
  have hmix : (scales H G Z δ ω e χb χv).mixedBound ≤ Z^13*e := by
    rw [hmixeq]
    have hC : 147456*H^6 ≤ Z := by
      simpa only [pow_zero,mul_one] using constant_monomial_le hH hG hZ 147456 6 0 18
        (by norm_num) (by norm_num) (by norm_num)
    calc _ ≤ 73728*H^6*Z^8*(Z^4*e+Z^4*e) := by
          gcongr
          exact hHZ.trans hZ14
      _ = (147456*H^6)*(Z^12*e) := by ring
      _ ≤ Z*(Z^12*e) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = Z^13*e := by ring
  have hbox : (2*(H^6*G))^2 ≤ Z := by
    have hh := constant_monomial_le hH hG hZ 4 12 2 2
      (by norm_num) (by norm_num) (by norm_num)
    convert hh using 1; ring
  have hfinal : (scales H G Z δ ω e χb χv).finalError ≤ Z^15*e := by
    change Z^4*e+(scales H G Z δ ω e χb χv).mixedBound*(2*(H^6*G))^2 ≤ Z^15*e
    calc _ ≤ Z^4*e+(Z^13*e)*Z := add_le_add le_rfl
          (mul_le_mul hmix hbox (by positivity) (by positivity))
      _ = (Z^4+Z^14)*e := by ring
      _ ≤ (Z^14+Z^14)*e := mul_le_mul_of_nonneg_right
        (add_le_add (pow_le_pow_right₀ hZ1 (show 4 ≤ 14 by norm_num)) le_rfl) he
      _ = 2*Z^14*e := by ring
      _ ≤ Z*Z^14*e := by gcongr
      _ = Z^15*e := by ring
  have hmass : 1/Z^3 ≤ (H*Z)⁻¹/2 := by
    calc _ ≤ 1/(2*H*Z) := by
          apply one_div_le_one_div_of_le (by positivity)
          calc 2*H*Z ≤ Z*Z := mul_le_mul_of_nonneg_right haxesZ hZ0.le
            _ = Z^2 := by ring
            _ ≤ Z^3 := pow_le_pow_right₀ hZ1 (by norm_num)
      _ = (H*Z)⁻¹/2 := by field_simp
  exact ⟨hcoef.trans (pow_le_pow_right₀ hZ1 (by norm_num)),
    hfinal.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by norm_num)) he),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by norm_num)) he,
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hZ1 (by norm_num))).trans hmass⟩

end Submission.Lib.K4CommonFieldCore.FieldPower
