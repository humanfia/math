-- Adapted from: here:root
import Submission.Lib.ModularPolynomialChart
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane Complex ModularForm EisensteinSeries Filter
open Lib.PrimeModularPolynomial
open scoped Manifold MatrixGroups Topology Derivative Real
noncomputable section
variable (p : ℕ) [NeZero p]
/-- The discriminant ratio on the prime-level curve, normalized to leading
coefficient one at infinity. -/
def unitValue (τ : ℍ) : ℂ := discriminant (AInf p • τ) / discriminant τ
theorem unitValue_ne_zero (τ : ℍ) : unitValue p τ ≠ 0 :=
  div_ne_zero (discriminant_ne_zero _) (discriminant_ne_zero _)
theorem unitValue_holomorphic : MDiff (unitValue p) :=
  (CuspForm.discriminant.holo'.comp (mdifferentiable_smul det_AInf_pos)).div
    CuspForm.discriminant.holo' discriminant_ne_zero
private theorem disc_SL (γ : SL(2,ℤ)) (τ : ℍ) :
    discriminant (γ • τ) = denom γ τ ^ (12:ℕ) * discriminant τ := by
  have h := modularForm_SL_smul (CuspForm.discriminant : ModularForm 𝒮ℒ 12) γ τ
  change discriminant _ = _ ^ (12:ℤ)*discriminant τ at h
  simpa only [zpow_ofNat] using h
/-- At the two cusps the discriminant ratio has opposite orders. -/
theorem unitValue_fricke (τ : ℍ) :
    unitValue p (ModularGroup.S • (AInf p • τ)) = (p:ℂ)⁻¹^12 / unitValue p τ := by
  have hne : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he : AInf p • (ModularGroup.S • (AInf p • τ)) = ModularGroup.S • τ := by
    apply UpperHalfPlane.ext
    simp only [coe_AInf_smul,modular_S_smul]
    field_simp
  rw [unitValue,he,disc_SL,disc_SL,ModularGroup.denom_S,ModularGroup.denom_S,coe_AInf_smul,unitValue]
  field_simp [discriminant_ne_zero, UpperHalfPlane.ne_zero]
/-- Ramanujan's differential equation on the j-line without division by E₄ or E₆. -/
theorem deriv_j_sixth (τ : ℍ) :
    (D j τ)^6 = j τ^4*(j τ-1728)^3*discriminant τ := by
  have hΔ := discriminant_ne_zero τ
  have hjej : (j : ℍ → ℂ)*discriminant = (⇑E₄)^3 := funext j_mul_discriminant
  have h := congrFun (congrArg D hjej) τ
  have hjh : MDiff j := mdifferentiable_j
  have hdh : MDiff discriminant := CuspForm.discriminant.holo'
  rw [Derivative.normalizedDerivOfComplex_mul j discriminant hjh hdh,
    Derivative.normalizedDerivOfComplex_pow (⇑E₄) 3 E₄.holo',
    Derivative.normalizedDerivOfComplex_E₄,normalizedDerivOfComplex_discriminant] at h
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Nat.reduceSub,Pi.natCast_apply] at h
  have hd : D j τ = -(E₄ τ^2*E₆ τ)/discriminant τ := by
    rw [eq_div_iff hΔ]
    linear_combination h - E2 τ * (j_mul_discriminant τ)
  have he : j τ-1728 = E₆ τ^2/discriminant τ := by
    rw [eq_div_iff hΔ]
    linear_combination (j_mul_discriminant τ) + (E₄_cube_sub_E₆_sq_eq_discriminant τ)
  rw [hd,he,j_eq]
  field_simp
/-- The normalized logarithmic derivative multiplies by p under τ ↦ pτ. -/
theorem deriv_scale (g : ℍ → ℂ) (hg : MDiff g) (τ : ℍ) :
    D (fun w => g (AInf p • w)) τ = p * D g (AInf p • τ) := by
  let v : ℍ := AInf p • τ
  have hv : (v:ℂ) = p*(τ:ℂ) := coe_AInf_smul τ
  have hd := (mdifferentiableAt_iff.mp (hg v)).hasDerivAt
  have hcomp := hd.comp_of_eq (x := (τ:ℂ)) ((hasDerivAt_id _).const_mul (p:ℂ)) hv
  have heq : ((fun w : ℍ => g (AInf p • w)) ∘ ofComplex) =ᶠ[𝓝 (τ:ℂ)]
      (g ∘ ofComplex) ∘ (fun z : ℂ => p*z) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    change g (AInf p • ofComplex w) = g (ofComplex (p*w))
    congr 1
    apply UpperHalfPlane.ext
    have hw' : 0 < ((p:ℂ)*w).im := by
      simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos p) : 0 < (p:ℝ)) hw
    rw [coe_AInf_smul,ofComplex_apply_of_im_pos hw,ofComplex_apply_of_im_pos hw']
  change HasDerivAt ((g ∘ ofComplex) ∘ (fun z : ℂ => p*z)) _ (τ:ℂ) at hcomp
  simp only [Derivative.normalizedDerivOfComplex, heq.deriv_eq,hcomp.deriv,v]
  ring
end
end Submission.Lib.PrimeLevelModularUnit
