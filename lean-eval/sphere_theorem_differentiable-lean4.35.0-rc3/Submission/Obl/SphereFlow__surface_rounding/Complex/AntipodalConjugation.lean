import Submission.Obl.SphereFlow__surface_rounding.Complex.AntiRepresentation
import Submission.Obl.SphereFlow__surface_rounding.Complex.SphereNormalization

open Set Filter
open scoped Manifold ContDiff Topology OnePoint ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

noncomputable def sphereAntipodal : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (sphereConjugation.trans RS.P1.inversionHomeomorph).trans
    (sphereScaling (-1) (by norm_num))

@[scoped simp] theorem sphereAntipodal_zero :
    sphereAntipodal ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [sphereAntipodal, Homeomorph.trans_apply]

@[scoped simp] theorem sphereAntipodal_infty :
    sphereAntipodal (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [sphereAntipodal, Homeomorph.trans_apply]

theorem sphereAntipodal_coe {z : ℂ} (hz : z ≠ 0) :
    sphereAntipodal (z : OnePoint ℂ) = ((-1 / conj z : ℂ) : OnePoint ℂ) := by
  simp [sphereAntipodal, Homeomorph.trans_apply,
    RS.P1.inversion_coe ((map_ne_zero conj).2 hz), div_eq_mul_inv]

/-- Normalizing the two exchanged poles and the scale makes every fixed-point-free
antiholomorphic involution of the Riemann sphere antipodal. -/
theorem exists_antipodal_conjugation (σ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ σ))
    (hinv : Function.Involutive σ) (hfree : ∀ p, σ p ≠ p) :
    ∃ A : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω,
      ∀ p, A (σ p) = sphereAntipodal (A p) := by
  let p₀ : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨T, hT0, hT1⟩ := exists_sphere_biholomorph_zero_infty p₀ (σ p₀)
    (Ne.symm (hfree p₀))
  let S : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (T.symm.toHomeomorph.trans σ).trans T.toHomeomorph
  have hSapp (p) : S p = T (σ (T.symm p)) := rfl
  have hSinv : Function.Involutive S := by
    intro p
    simp only [hSapp, T.symm_apply_apply]
    rw [hinv, T.apply_symm_apply]
  have hSfree : ∀ p, S p ≠ p := by
    intro p h
    apply hfree (T.symm p)
    have hh := congrArg T.symm h
    simpa only [hSapp, T.symm_apply_apply] using hh
  have hS0 : S ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    rw [← hT0, hSapp, T.symm_apply_apply, hT1]
  have hSinf : S (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← hT1, hSapp, T.symm_apply_apply, hinv, hT0]
  have hS : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ S) := by
    have hh := (contMDiff_sphere_conjugate T.contMDiff).comp
      (hσ.comp T.symm.contMDiff)
    convert! hh using 1
    funext p
    simp only [Function.comp_apply, sphereConjugation_involutive, hSapp]
  have hSi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (S.symm ∘ sphereConjugation) := by
    have hsymm : S.symm = S := by
      ext p
      apply S.injective
      rw [S.apply_symm_apply, hSinv]
    rw [hsymm]
    have hh := contMDiff_sphere_conjugate hS
    convert! hh using 1
    funext p
    simp only [Function.comp_apply, sphereConjugation_involutive]
  obtain ⟨r, hr, hform⟩ := anti_involution_swapping_zero_infty S hS hSi hS0 hSinf hSinv hSfree
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let B := sphereScalingDiffeomorph (r : ℂ)⁻¹ (inv_ne_zero hr0)
  have hBcoe (z : ℂ) : B (z : OnePoint ℂ) = ((z / (r : ℂ) : ℂ) : OnePoint ℂ) := by
    change (((r : ℂ)⁻¹ * z : ℂ) : OnePoint ℂ) = _
    rw [div_eq_mul_inv, mul_comm]
  have hBinf : B (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl
  have hB0 : B ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by simp [hBcoe]
  have hB (p : OnePoint ℂ) : B (S p) = sphereAntipodal (B p) := by
    induction p using OnePoint.rec with
    | infty => rw [hSinf, hB0, hBinf, sphereAntipodal_infty]
    | coe z =>
      by_cases hz : z = 0
      · subst z
        rw [hS0, hBinf, hB0, sphereAntipodal_zero]
      · rw [hform z hz, hBcoe, hBcoe,
          sphereAntipodal_coe (div_ne_zero hz hr0)]
        congr 1
        exact rescale_anti_involution hr (by push_cast; rfl) z
  refine ⟨T.trans B, fun p => ?_⟩
  change B (T (σ p)) = sphereAntipodal (B (T p))
  have hh := hB (T p)
  simpa only [hSapp, T.symm_apply_apply] using hh

end Submission.Obl.SphereFlow__surface_rounding.Complex
