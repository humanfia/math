import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ChartVelocity

/-! Native regularity of a time-dependent vector field from chart components. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

open SystemGeometry
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

/-- Jointly smooth components in a covering collection of Euclidean charts
give a native jointly smooth vector field, including at boundary times. -/
lemma jointlySmoothField_of_euclideanCharts (e : E ≃L[ℝ] Sys.Rn d) {ι : Type*}
    (pt : ι → M) (hcover : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source)
    {D : Set ℝ} {W : ℝ → (x : M) → TangentSpace I x}
    (hW : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (fieldInChart e (pt i) W))
      (D ×ˢ (euclideanChart (I := I) e (pt i)).target)) :
    JointlySmoothField W D := by
  intro p hp
  obtain ⟨i, hi⟩ := hcover p.2
  let c := euclideanChart (I := I) e (pt i)
  have hx : p.2 ∈ c.source := by simpa [c] using hi
  have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × Sys.Rn d) ∞
      (fun q : ℝ × M => (q.1, c q.2)) (D ×ˢ c.source) := by
    apply contMDiffOn_fst.prodMk_space
    intro q hq
    exact (euclideanChart_contMDiffAt e (pt i) hq.2).comp_contMDiffWithinAt q
      contMDiffWithinAt_snd
  have hcomp := e.symm.contDiff.contMDiff.comp_contMDiffOn
    ((hW i).contMDiffOn.comp harg
      (fun q hq => (show (q.1, c q.2) ∈ D ×ˢ c.target from ⟨hq.1, c.map_source hq.2⟩)))
  have hlocal : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M => ((trivializationAt E (TangentSpace I) (pt i))
        ⟨q.2, W q.1 q.2⟩).2) (D ×ˢ c.source) := by
    apply hcomp.congr
    intro q hq
    change _ = e.symm (fieldInChart e (pt i) W q.1 (c q.2))
    rw [fieldInChart_apply e (pt i) W (by simpa [c] using hq.2), e.symm_apply_apply]
  apply ((trivializationAt E (TangentSpace I) (pt i)).contMDiffWithinAt_iff
    (mem_baseSet_of_mem_chart hi)).mpr
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply (hlocal p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hn := (isOpen_univ.prod c.open_source).mem_nhds
    (show p ∈ (univ : Set ℝ) ×ˢ c.source from ⟨mem_univ _, hx⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with q hq hq'
  exact ⟨hq.1, hq'.2⟩

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
