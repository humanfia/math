import Submission.Obl.SphereFlow__surface_rounding.Complex.AntipodalConjugation

open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A biholomorphic sphere map from a surface with a free antiholomorphic involution can be
normalized to intertwine that involution with the antipodal map. -/
theorem exists_equivariant_sphere_biholomorph
    (F : X ≃ₜ OnePoint ℂ)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hFi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm)
    (σ : X ≃ₜ X) (hσ : Function.Involutive σ) (hfree : ∀ x, σ x ≠ x)
    (hanti : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ F ∘ σ)) :
    ∃ G : X ≃ₜ OnePoint ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G.symm ∧ ∀ x, G (σ x) = sphereAntipodal (G x) := by
  let S : OnePoint ℂ ≃ₜ OnePoint ℂ := (F.symm.trans σ).trans F
  have hSapp (p) : S p = F (σ (F.symm p)) := rfl
  have hS : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereConjugation ∘ S) := by
    convert! hanti.comp hFi using 1
  have hSinv : Function.Involutive S := by
    intro p
    simp only [hSapp, F.symm_apply_apply]
    rw [hσ, F.apply_symm_apply]
  have hSfree : ∀ p, S p ≠ p := by
    intro p hp
    apply hfree (F.symm p)
    have hh := congrArg F.symm hp
    simpa only [hSapp, F.symm_apply_apply] using hh
  obtain ⟨A, hA⟩ := exists_antipodal_conjugation S hS hSinv hSfree
  refine ⟨F.trans A.toHomeomorph, A.contMDiff.comp hF,
    hFi.comp A.symm.contMDiff, ?_⟩
  intro x
  change A (F (σ x)) = sphereAntipodal (A (F x))
  have hh := hA (F x)
  simpa only [hSapp, F.symm_apply_apply] using hh

end Submission.Obl.SphereFlow__surface_rounding.Complex
