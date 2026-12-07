import Submission.P2M.Context_37c5b559ae044a11b2b3e0a21a2860b8
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlipDerivative
                                                                         

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_17c76a2284c741c38bd67fa425550b92.solution {O : Plane} {z : AffinePoint}
    (hq : complexSquaredRadius O z ≠ 0) :
    complexEndpointFlipDerivative O z (z - complexifyPoint O) = z - complexifyPoint O ∧
      ∀ w : AffinePoint, complexRadialLinearForm O z w = 0 →
        complexEndpointFlipDerivative O z w =
          (-(1 - Complex.sqrt (complexSquaredRadius O z)) /
            Complex.sqrt (complexSquaredRadius O z)) • w := by
  let r := Complex.sqrt (complexSquaredRadius O z)
  let v := z - complexifyPoint O
  have hr2 : r ^ 2 = complexSquaredRadius O z :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  have hrne : r ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hr2
    exact hq hr2.symm
  have hdot : complexRadialLinearForm O z v = r ^ 2 := by
    rw [hr2]
    simp [complexRadialLinearForm, complexSquaredRadius, v, complexifyPoint, pow_two]
  constructor
  · change (ContinuousLinearMap.id ℂ AffinePoint - r⁻¹ • ContinuousLinearMap.id ℂ AffinePoint +
      (r^3)⁻¹ • ((complexRadialLinearForm O z).smulRight v)) v = v
    simp only [add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, hdot, smul_smul]
    have hc : -(r⁻¹) + (r^3)⁻¹ * r^2 = 0 := by field_simp [hrne]; ring
    calc
      v - r⁻¹ • v + ((r^3)⁻¹ * r^2) • v =
          v + (-(r⁻¹) + (r^3)⁻¹ * r^2) • v := by module
      _ = v := by rw [hc, zero_smul, add_zero]
  · intro w hw
    change (ContinuousLinearMap.id ℂ AffinePoint - r⁻¹ • ContinuousLinearMap.id ℂ AffinePoint +
      (r^3)⁻¹ • ((complexRadialLinearForm O z).smulRight v)) w = (-(1-r)/r) • w
    simp only [add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, hw, zero_smul, smul_zero, add_zero]
    have hc : 1 - r⁻¹ = -(1-r)/r := by field_simp [hrne]; ring
    rw [← hc, sub_smul, one_smul]

