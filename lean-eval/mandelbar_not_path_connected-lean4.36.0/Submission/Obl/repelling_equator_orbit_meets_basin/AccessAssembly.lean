import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.TransversalExistence

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- Separation constructs the transversal preparabolic segment; unique analytic
access then selects the required multiple-of-ten phase. -/
lemma orbit_meets_basin_of_separation_and_unique_access {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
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
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hsep : ∀ C : Set ℂ, C ⊆ filledJulia c → IsPreconnected C →
      (∃ w ∈ C, w ∈ connectedComponentIn (interior (basin (returnMap c) z)) c) →
      (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C)
    (hC : ∀ (φ : ℂ → ℂ) (a b : ℝ), a ≠ b →
      (∀ t : ℝ, t ∈ uIcc a b → AnalyticAt ℂ φ (t : ℂ)) →
      φ (a : ℂ) = z → deriv φ (a : ℂ) ≠ 0 →
      (∀ t : ℝ, t ∈ uIcc a b → t ≠ a →
        φ (t : ℂ) ∈ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} ∧
        φ (t : ℂ) ∉ closure (connectedComponentIn (interior
          {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c)) →
      ∃ T : ℝ, ∀ y : ℝ, y < T → ∃ t : ℝ, t ∈ uIoo a b ∧ φ (t : ℂ) = Ψ (y : ℂ)) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c := by
  exact orbit_meets_basin_of_transversal_access hi hz hper hd1 hd2 ht hΨ hiΨ he hb
    (transversal_preparabolic_of_separation hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb hsep) hC

end Submission.Obl.repelling_equator_orbit_meets_basin
