import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemAtlas

/-! Native manifold regularity from the finite scalar-system atlas. -/

open Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] {d : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint chartwise smoothness on a one-sided time domain is native joint
manifold smoothness; the target may be any normed vector space. -/
lemma jointlySmooth_of_euclideanCharts (e : E ≃L[ℝ] Sys.Rn d) {ι : Type*}
    (pt : ι → M) (hcover : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source)
    {D : Set ℝ} {a : ℝ → M → V}
    (ha : ∀ i, ContDiffOn ℝ ∞
      (fun p : ℝ × Sys.Rn d => a p.1 ((euclideanChart (I := I) e (pt i)).symm p.2))
      (D ×ˢ (euclideanChart (I := I) e (pt i)).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry a) (D ×ˢ univ) := by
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
  have hcomp := ((ha i).contMDiffOn).comp harg
    (fun q hq => (show (q.1, c q.2) ∈ D ×ˢ c.target from ⟨hq.1, c.map_source hq.2⟩))
  have hlocal : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      (Function.uncurry a) (D ×ˢ c.source) := by
    apply hcomp.congr
    intro q hq
    change a q.1 q.2 = a q.1 (c.symm (c q.2))
    rw [c.left_inv hq.2]
  apply (hlocal p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hn := (isOpen_univ.prod c.open_source).mem_nhds
    (show p ∈ (univ : Set ℝ) ×ˢ c.source from ⟨mem_univ _, hx⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with q hq hq'
  exact ⟨hq.1, hq'.2⟩

lemma jointlySmooth_of_systemAtlas (e : E ≃L[ℝ] Sys.Rn d)
    (A : Sys.Atlas d M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = euclideanChart (I := I) e (pt i))
    {D : Set ℝ} {a : ℝ → M → V}
    (ha : ∀ i, ContDiffOn ℝ ∞
      (fun p : ℝ × Sys.Rn d => a p.1 ((A.ch i).symm p.2)) (D ×ˢ (A.ch i).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry a) (D ×ˢ univ) := by
  classical
  let : Fintype A.ι := A.instFintype
  apply jointlySmooth_of_euclideanCharts e pt
  · intro x
    have hcover : ∃ i, x ∈ (A.ch i).source := by
      by_contra hnot
      have hz (i : A.ι) : A.σ i x = 0 := by
        by_contra hi
        exact hnot ⟨i, A.σ_supp i (subset_closure (show x ∈ Function.support (A.σ i) from hi))⟩
      have hh := A.σ_sum x
      simp only [hz, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hh
      exact zero_ne_one hh
    obtain ⟨i, hi⟩ := hcover
    exact ⟨i, by simpa only [hch i, euclideanChart_source] using hi⟩
  · intro i
    simpa only [hch i] using ha i

end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
