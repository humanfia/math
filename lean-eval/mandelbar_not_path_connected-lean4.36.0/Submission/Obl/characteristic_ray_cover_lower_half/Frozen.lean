import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

/-! From the canonical alternatives of the cover to the frozen statement of o115.

The frozen `D c b` and `r b k` are definitionally o111's `Bottcher c b` and `ray b k`;
`ray_eq_bchart_ray` moves the canonical conclusions to every Böttcher chart. -/

open Complex Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half

open GlobalParameterCover

/-- The canonical alternatives give the frozen ones, for every Böttcher chart. -/
theorem frozen_of_good {c : ℂ} (hc : c ∈ Mandelbar) (h : Good c) :
    ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨
      (∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b → ∀ p : ℂ,
        Tendsto (ray b 371) atBot (𝓝 p) → 1 < ‖deriv ((Tantibar c)^[10]) p‖) ∨
      ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher a b →
        ∀ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) → ¬ Tendsto (ray b 404) atBot (𝓝 p) := by
  rcases h with hT | hR | hN
  · left
    simpa [cW] using hT
  · right; left
    intro b hb p hp
    rw [ray_eq_bchart_ray hc hb] at hp
    exact hR p hp
  · right; right
    filter_upwards [hN] with a ha haM b hb p h371 h404
    rw [ray_eq_bchart_ray haM hb] at h371 h404
    exact ha haM ⟨p, h371, h404⟩

/-- The frozen statement of o115, from the two lower subtrees of the cover. -/
theorem lower_half_of_cover (hl : (⟨-2, 0, -2, 0⟩ : Rectangle).Covered)
    (hr : (⟨0, 2, -2, 0⟩ : Rectangle).Covered) :
    ∀ (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => c ∈ LeanEval.ComplexAnalysis.Mandelbar → Complex.im c ≤ 0 → (‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 ∨ (∀ b : OpenPartialHomeomorph ℂ ℂ, D c b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → 1 < ‖deriv (F c 10) p‖) ∨ Filter.Eventually (fun a : ℂ => a ∈ LeanEval.ComplexAnalysis.Mandelbar → ∀ b : OpenPartialHomeomorph ℂ ℂ, D a b → ∀ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) → ¬ Filter.Tendsto (r b 404) Filter.atBot (nhds p)) (nhds c))) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro c hc him
  exact frozen_of_good hc (good_of_lower_cover hl hr hc him)

end Submission.Obl.characteristic_ray_cover_lower_half
