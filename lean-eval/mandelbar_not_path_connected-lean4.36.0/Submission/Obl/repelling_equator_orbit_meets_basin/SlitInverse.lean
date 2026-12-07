import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Curve
import Submission.Obl.parabolic_basin_jordan_boundary.ConnectedPullbacks
import Submission.Obl.parabolic_characteristic_component_attachment.InverseBranches

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- In a common slit domain for all inverse iterates, lifting the connected real
curve selects its backwards translation on the entire curve. -/
lemma inverse_on_real_continuation {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {D : Set ℂ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hDo : IsOpen D) (hDc : IsSimplyConnected D)
    (hDP : Disjoint D (criticalTail c))
    (hED : ∀ t : ℝ, repellingContinuation c Ψ R t ∈ D) (n : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      (∀ w ∈ D, (Tantibar c)^[10 * n] (g w) = w) ∧
      ∀ t : ℝ, g (repellingContinuation c Ψ R t) =
        repellingContinuation c Ψ R ((t - n : ℝ) : ℂ) := by
  let E := repellingContinuation c Ψ R
  let p := evenPolynomial c (5 * n)
  have hp : ∀ w, p.eval w = (Tantibar c)^[10 * n] w := by
    intro w
    simp only [p, eval_evenPolynomial, show 2 * (5 * n) = 10 * n by omega]
  have hcrit : ∀ w : ℂ, p.eval w ∈ D → p.derivative.eval w ≠ 0 := by
    intro w hw hz
    exact Set.disjoint_left.mp hDP hw (critical_evenPolynomial_value_mem_criticalTail hz)
  have hshift (t : ℝ) : p.eval (E t) = E ((t + n : ℝ) : ℂ) := by
    rw [hp]
    simpa only [E, ofReal_add, ofReal_natCast] using
      (repellingContinuation_add_nat he (t : ℂ) n).symm
  obtain ⟨g, hgd, _, hgi, hga⟩ :=
    parabolic_characteristic_component_attachment.polynomial_inverse_branch hDo hDc hcrit
      (hED n) (by simpa using hshift 0)
  have hEc : Continuous (fun t : ℝ => E t) :=
    (repellingContinuation_differentiable hΨ he).continuous.comp continuous_ofReal
  have hlift := inverse_eq_on_preconnected p (isPreconnected_range hEc)
    (Set.mem_range_self (f := fun t : ℝ => E t) 0)
    (by
      rintro _ ⟨t, rfl⟩
      change p.eval (E (t : ℂ)) ∈ D
      rw [hshift]
      exact hED _)
    hgd.continuousOn hgi (by rw [hshift]; simpa using hga) hcrit
  refine ⟨g, hgd, fun w hw => (hp _).symm.trans (hgi w hw), fun t => ?_⟩
  have hh := hlift (E ((t - n : ℝ) : ℂ)) (Set.mem_range_self (t - n))
  rw [hshift, sub_add_cancel] at hh
  exact hh

end Submission.Obl.repelling_equator_orbit_meets_basin
