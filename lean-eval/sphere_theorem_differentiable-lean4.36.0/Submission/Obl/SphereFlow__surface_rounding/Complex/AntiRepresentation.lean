import Submission.Obl.SphereFlow__surface_rounding.Complex.NormalizedAutomorphism
import Submission.Obl.SphereFlow__surface_rounding.Complex.SphereConjugation
import Submission.Obl.SphereFlow__surface_rounding.Complex.AntipodalAlgebra

open Set Filter
open scoped Manifold ContDiff Topology OnePoint ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-- An antiholomorphic sphere automorphism exchanging zero and infinity is a conjugate
reciprocal scaling on the punctured affine chart. -/
theorem anti_sphere_automorphism_swapping_zero_infty
    (S : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hS : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ S))
    (hSi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (S.symm ∘ sphereConjugation))
    (hS0 : S ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ))
    (hSinf : S (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      S (z : OnePoint ℂ) = ((c / conj z : ℂ) : OnePoint ℂ) := by
  let K := (S.trans sphereConjugation).trans RS.P1.inversionHomeomorph
  have hK : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω K := RS.P1.contMDiff_inversion.comp hS
  have hKi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω K.symm := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
      (fun p => S.symm (sphereConjugation.symm (RS.P1.inversion p)))
    rw [sphereConjugation_symm]
    convert! hSi.comp RS.P1.contMDiff_inversion using 1
  have hK0 : K ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change RS.P1.inversion (sphereConjugation (S ((0 : ℂ) : OnePoint ℂ))) = _
    simp [hS0]
  have hKinf : K (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    change RS.P1.inversion (sphereConjugation (S (∞ : OnePoint ℂ))) = _
    simp [hSinf]
  obtain ⟨a, ha, hform⟩ := sphere_automorphism_fixing_zero_infty K hK hKi hK0 hKinf
  refine ⟨(conj a)⁻¹, inv_ne_zero ((map_ne_zero conj).2 ha), fun z hz => ?_⟩
  have hh := congrArg (fun p => sphereConjugation (RS.P1.inversion p)) (hform z)
  change sphereConjugation (RS.P1.inversion
    (RS.P1.inversion (sphereConjugation (S (z : OnePoint ℂ))))) = _ at hh
  simp only [RS.P1.inversion_inversion, sphereConjugation_involutive,
    RS.P1.inversion_coe (mul_ne_zero ha hz), sphereConjugation_coe, map_inv₀, map_mul] at hh
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm] using hh

/-- The coefficient of a fixed-point-free antiholomorphic involution exchanging zero and
infinity is the negative of a positive real square. -/
theorem anti_involution_swapping_zero_infty
    (S : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hS : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ S))
    (hSi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (S.symm ∘ sphereConjugation))
    (hS0 : S ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ))
    (hSinf : S (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hinv : Function.Involutive S) (hfree : ∀ p, S p ≠ p) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, z ≠ 0 →
      S (z : OnePoint ℂ) = (((-(r ^ 2) : ℂ) / conj z : ℂ) : OnePoint ℂ) := by
  obtain ⟨c, hc, hform⟩ := anti_sphere_automorphism_swapping_zero_infty S hS hSi hS0 hSinf
  have hone : S ((1 : ℂ) : OnePoint ℂ) = (c : OnePoint ℂ) := by simpa using hform 1 one_ne_zero
  have hinvc : c / conj c = 1 := by
    have h := hinv ((1 : ℂ) : OnePoint ℂ)
    rw [hone, hform c hc] at h
    exact OnePoint.coe_injective h
  have hfix : ∀ z : ℂ, z ≠ 0 → c / conj z ≠ z := by
    intro z hz heq
    apply hfree (z : OnePoint ℂ)
    rw [hform z hz, heq]
  obtain ⟨r, hr, hcr⟩ := anti_involution_coefficient_neg hc hinvc hfix
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [hform z hz, hcr]
  push_cast
  rfl

end Submission.Obl.SphereFlow__surface_rounding.Complex
