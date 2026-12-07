import Submission.Obl.SphereFlow__surface_rounding.Complex.PotentialSymmetry
import Submission.Obl.SphereFlow__surface_rounding.Complex.PotentialDescent

open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {F : N → OnePoint ℂ}

/-- An antipodal-equivariant sphere map on a two-sheeted anti-isothermal cover gives a
smooth potential on the base, with the same local coordinate formula. -/
theorem exists_roundPotential_on_quotient
    (D : RoundPotentialData (I := J) F) (hF : Continuous F)
    (σ : N ≃ₜ N) (hFσ : ∀ p, F (σ p) = sphereAntipodal (F p))
    (hσ : ∀ p : N,
      let τ : ℂ → ℂ := fun z => D.chart (σ p) (σ ((D.chart p).symm (conj z)))
      DifferentiableAt ℂ τ (conj (D.chart p p)) ∧
        deriv τ (conj (D.chart p p)) ≠ 0 ∧
        Real.log ‖deriv τ (conj (D.chart p p))‖ = D.conf (σ p) (σ p) - D.conf p p)
    (π : N → M) (hπ : Function.Surjective π)
    (hlocal : IsLocalDiffeomorph J I ∞ π)
    (hfiber : ∀ p q, π p = π q → p = q ∨ p = σ q) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      ∀ x (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ), e ∈ atlas ℂ (OnePoint ℂ) →
      ∀ y, y ∈ (D.chart x).source → F y ∈ e.source →
        v (π y) = D.localPotential x e y := by
  obtain ⟨u, hu, hformula⟩ := D.exists_global_potential hF
  have hinv := D.potential_invariant σ hFσ hσ u hformula
  have hfiber' : ∀ p q, π p = π q → u p = u q := by
    intro p q hpq
    rcases hfiber p q hpq with rfl | rfl
    · rfl
    · exact hinv q
  obtain ⟨v, hv, hval⟩ := exists_smooth_potential_descend π hπ hlocal u hu hfiber'
  refine ⟨v, hv, fun x e he y hy hey => ?_⟩
  rw [hval]
  exact hformula x e he y hy hey

end Submission.Obl.SphereFlow__surface_rounding.Complex
