import Mathlib

/-! The smooth identity-chart interface used by the translated atlas.
The frozen child type states these fields directly using Mathlib primitives. -/

namespace Submission.Obl.hs304_lie_of_nss

/-- One identity chart whose local multiplication, inversion, and all
conjugations at zero are smooth in Euclidean coordinates. The domains of
multiplication and inversion require inputs and outputs to stay in the chart. This is data for
constructing an atlas; it does not include a `ChartedSpace` or `LieGroup`. -/
structure SmoothIdentityChart (G : Type*) [Group G] [TopologicalSpace G]
    (k : ℕ) where
  chart : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin k))
  one_mem_source : 1 ∈ chart.source
  chart_one : chart 1 = 0
  mul_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
      chart (chart.symm p.1 * chart.symm p.2))
    {p | p.1 ∈ chart.target ∧ p.2 ∈ chart.target ∧
      chart.symm p.1 * chart.symm p.2 ∈ chart.source}
  inv_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun v : EuclideanSpace ℝ (Fin k) => chart ((chart.symm v)⁻¹))
    {v | v ∈ chart.target ∧ (chart.symm v)⁻¹ ∈ chart.source}
  conj_smooth : ∀ g : G, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun v : EuclideanSpace ℝ (Fin k) => chart (g * chart.symm v * g⁻¹)) 0

end Submission.Obl.hs304_lie_of_nss
