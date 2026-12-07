import Mathlib

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]

noncomputable def chartBall (I : ModelWithCorners ℝ E H) (a : M) (r : ℝ) : Set M :=
  (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' ball (extChartAt I a a) r

omit [I.Boundaryless] in
lemma chartBall_mem_nhds (a : M) {r : ℝ} (hr : 0 < r) : chartBall I a r ∈ 𝓝 a :=
  inter_mem ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
    ((continuousAt_extChartAt a).preimage_mem_nhds (ball_mem_nhds _ hr))

omit [I.Boundaryless] in
lemma chartBall_mem_nhds_of_mem {a x : M} {r : ℝ} (hx : x ∈ chartBall I a r) :
    chartBall I a r ∈ 𝓝 x :=
  inter_mem ((isOpen_extChartAt_source a).mem_nhds hx.1)
    ((continuousAt_extChartAt' hx.1).preimage_mem_nhds (isOpen_ball.mem_nhds hx.2))

lemma exists_chart_radii (f : ℕ → M → ℝ)
    (hb : ∀ a : M, ∃ U ∈ 𝓝 a, ∀ m : ℕ, ∃ B : ℝ, ∀ j y, y ∈ U →
      ‖iteratedFDeriv ℝ m (fun z : E => f j ((extChartAt I a).symm z))
        (extChartAt I a y)‖ ≤ B) :
    ∃ r : M → ℝ, ∀ a,
      0 < r a ∧ closedBall (extChartAt I a a) (r a) ⊆ (extChartAt I a).target ∧
      ∀ m, ∃ B : ℝ, ∀ j z, z ∈ closedBall (extChartAt I a a) (r a) →
        ‖iteratedFDeriv ℝ m (fun z : E => f j ((extChartAt I a).symm z)) z‖ ≤ B := by
  classical
  have h : ∀ a, ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt I a a) r ⊆ (extChartAt I a).target ∧
      ∀ m, ∃ B : ℝ, ∀ j z, z ∈ closedBall (extChartAt I a a) r →
        ‖iteratedFDeriv ℝ m (fun z : E => f j ((extChartAt I a).symm z)) z‖ ≤ B := by
    intro a
    obtain ⟨U, hU, hB⟩ := hb a
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
      (inter_mem (extChartAt_target_mem_nhds (I := I) a)
        (extChartAt_preimage_mem_nhds (I := I) hU))
    refine ⟨r, hr, fun z hz => (hsub hz).1, fun m => ?_⟩
    obtain ⟨B, hB⟩ := hB m
    refine ⟨B, fun j z hz => ?_⟩
    have h := hB j ((extChartAt I a).symm z) (hsub hz).2
    rwa [(extChartAt I a).right_inv (hsub hz).1] at h
  exact Classical.skolem.mp h

lemma finite_chartBall_cover [CompactSpace M] (r : M → ℝ) (hr : ∀ a, 0 < r a) :
    ∃ s : Finset M, ∀ x : M, ∃ a ∈ s, x ∈ chartBall I a (r a) := by
  classical
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun a => chartBall I a (r a)) (fun a _ => chartBall_mem_nhds a (hr a))
  refine ⟨s, fun x => ?_⟩
  simpa only [mem_iUnion, exists_prop] using hs (mem_univ x)

end Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
