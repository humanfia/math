import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.RegionCover
import Submission.Obl.relative_characteristic_wake.BottcherRays

/-! The region alternatives of `RegionCover`, stated for the canonical chart
`bchart c`, give the alternatives of o108's children for every Böttcher chart
(`ray_eq_bchart_ray`, accepted o111). -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant
namespace GlobalParameterCover

theorem frozen_of_regionAlternative {c : ℂ} (hc : c ∈ Mandelbar) (h : RegionAlternative c) :
    ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨
      (∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b → ∀ p : ℂ,
        Tendsto (ray b 371) atBot (𝓝 p) → 1 < ‖deriv ((Tantibar c)^[10]) p‖) ∨
      ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher a b →
        ∀ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) → ¬ Tendsto (ray b 404) atBot (𝓝 p) := by
  rcases h with hT | hR | hN
  · exact Or.inl hT
  · refine Or.inr (Or.inl fun b hb p hp => hR p ?_)
    rwa [ray_eq_bchart_ray hc hb] at hp
  · refine Or.inr (Or.inr ?_)
    filter_upwards [hN] with a ha haM b hb p h1 h2
    exact ha haM ⟨p, by rwa [ray_eq_bchart_ray haM hb] at h1,
      by rwa [ray_eq_bchart_ray haM hb] at h2⟩

end GlobalParameterCover
end Submission.Obl.characteristic_ray_cover_second_quadrant
