import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.NeatDiskAtlas

open Set Function Metric LeanEval.KnotTheory
open scoped ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The local sheets returned by disk descent on an embedded physical
region give exactly the ambient charts used for triangulating the disk. -/
theorem neat_charts_on_physical_region {Y : Type*} [TopologicalSpace Y]
    (q : Y → R3) (iq : Injective q) (ρ : R3 → ℝ) (d : ↥(closedBall (0:ℂ) 1) → Y)
    (charts : ∀ z, ∃ (O : Set Y) (φ : OpenPartialHomeomorph R3 (ℂ × ℝ)),
      IsOpen O ∧ d z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (‖z.val‖ < 1 → ∀ x ∈ O, x ∈ range d ↔ (φ (q x)).2 = 0) ∧
      (‖z.val‖ = 1 → ∀ x ∈ O, (x ∈ range d ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
        (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))) : NeatDiskCharts (q ∘ d) ρ := by
  have identify (x : Y) : q x ∈ range (q ∘ d) ↔ x ∈ range d := by
    rw [range_comp]
    exact iq.mem_set_image
  intro z
  obtain ⟨O,φ,_,xz,_,source,forward,backward,full,half⟩ := charts z
  refine ⟨φ,source ▸ mem_image_of_mem q xz,forward,backward,?_,?_⟩
  · intro lt y hy
    obtain ⟨x,hx,rfl⟩ := source.symm ▸ hy
    exact (identify x).trans (full lt x hx)
  · intro eq y hy
    obtain ⟨x,hx,rfl⟩ := source.symm ▸ hy
    exact ⟨(identify x).trans (half eq x hx).1,(half eq x hx).2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
