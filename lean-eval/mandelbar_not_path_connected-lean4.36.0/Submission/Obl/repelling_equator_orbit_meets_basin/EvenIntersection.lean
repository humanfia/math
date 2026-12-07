import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.InteriorIntersection
import Submission.Obl.repelling_equator_orbit_meets_basin.OrbitClassification

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- Every left equator tail contains a point whose even forward orbit reaches
the characteristic component. -/
lemma equator_even_orbit_meets_basin_arbitrarily_left {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ,
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M) :
    ∀ A : ℝ, ∃ x : ℝ, x < A ∧ x < -R - 2 ∧ ∃ n : ℕ,
      (Tantibar c)^[2 * n] (Ψ (x : ℂ)) ∈
        connectedComponentIn (interior (basin (returnMap c) z)) c := by
  intro A
  obtain ⟨x, hxA, hxR, hx⟩ :=
    equator_meets_interior_arbitrarily_left hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb A
  obtain ⟨n, hn⟩ := interior_eventually_even_characteristic hi hz hper hd1 hd2 ht hx
  exact ⟨x, hxA, hxR, n, hn⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
