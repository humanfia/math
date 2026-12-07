import Submission.Rado.PerronBoundary

namespace Submission.Rado

open Complex Filter InnerProductSpace Metric Real Set Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData

variable (data : TwoDisksData X)

theorem perronEnvelope_le_upperBarrier₀ {x : X} (hx : x ∈ data.closedAnnulus₀) :
    perronEnvelope data x ≤ data.upperBarrier₀ x := by
  apply csSup_le (PerronFamily.values_nonempty x)
  rintro _ ⟨v, hv, rfl⟩
  exact data.perronFamily_le_upperBarrier₀ hv x hx

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem barrier₀_eq_one_on_K₀ : EqOn data.barrier₀ (fun _ => 1) data.K₀ := by
  rintro _ ⟨z, hz, rfl⟩
  have hzInner : z ∈ closedBall data.center₀ data.innerRadius := by
    simpa only [innerRadius] using hz
  have hzTarget := data.closedBall_center₀_innerRadius_subset_target hzInner
  have hxV : data.chart.symm z ∈ data.V := data.chart.map_target hzTarget
  rw [barrier₀, if_pos hxV, barrier₀Coordinate, data.chart.right_inv hzTarget]
  exact radialBarrier_eq_one_of_dist_le data.innerRadius_pos
    data.innerRadius_lt_outerRadius (mem_closedBall.mp hzInner)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem closure_Y_inter_O₀_subset_closedAnnulus₀ :
    closure data.Y ∩ data.O₀ ⊆ data.closedAnnulus₀ := by
  intro x hx
  obtain ⟨z, hzOuter, hzx⟩ := hx.2
  have hzTarget := data.closedBall_center₀_outerRadius_subset_target
    (ball_subset_closedBall (by simpa only [outerRadius] using hzOuter))
  refine ⟨z, ⟨ball_subset_closedBall (by simpa only [outerRadius] using hzOuter), ?_⟩, hzx⟩
  intro hzInner
  let N : Set X := data.chart.symm '' ball data.center₀ data.innerRadius
  have hNOpen : IsOpen N := data.chart.isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans data.closedBall_center₀_innerRadius_subset_target)
  have hxN : x ∈ N := ⟨z, hzInner, hzx⟩
  obtain ⟨y, hyN, hyY⟩ := mem_closure_iff.mp hx.1 N hNOpen hxN
  obtain ⟨w, hwInner, hwy⟩ := hyN
  apply hyY (Or.inl ?_)
  refine ⟨w, ?_, hwy⟩
  simpa only [innerRadius] using ball_subset_closedBall hwInner

theorem continuousWithinAt_perronEnvelope_frontier_K₀ {x : X}
    (hx : x ∈ frontier data.K₀) :
    ContinuousWithinAt (perronEnvelope data) (closure data.Y) x := by
  have hxK₀ : x ∈ data.K₀ := by
    rw [← data.isCompact_K₀.isClosed.closure_eq]
    exact frontier_subset_closure hx
  have hxO₀ := data.K₀_subset_O₀ hxK₀
  have hupperX : data.upperBarrier₀ x = 0 := by
    rw [upperBarrier₀, data.barrier₀_eq_one_on_K₀ hxK₀]
    norm_num
  have hupperTendsto : Tendsto data.upperBarrier₀ (𝓝[closure data.Y] x) (𝓝 0) := by
    have h := data.continuous_upperBarrier₀.continuousAt.tendsto.mono_left
      (show 𝓝[closure data.Y] x ≤ 𝓝 x from inf_le_left)
    simpa only [hupperX] using h
  have hnonneg : ∀ᶠ y in 𝓝[closure data.Y] x, 0 ≤ perronEnvelope data y :=
    Filter.Eventually.of_forall PerronFamily.envelope_nonneg
  have hle : ∀ᶠ y in 𝓝[closure data.Y] x,
      perronEnvelope data y ≤ data.upperBarrier₀ y := by
    filter_upwards [(data.isOpen_O₀.eventually_mem hxO₀).filter_mono inf_le_left,
      self_mem_nhdsWithin] with y hyO hyClosure
    exact data.perronEnvelope_le_upperBarrier₀
      (data.closure_Y_inter_O₀_subset_closedAnnulus₀ ⟨hyClosure, hyO⟩)
  rw [ContinuousWithinAt, data.perronEnvelope_eq_zero_on_frontier_K₀ hx]
  exact squeeze_zero' hnonneg hle hupperTendsto

theorem continuousWithinAt_perronEnvelope_frontier_K₁ {x : X}
    (hx : x ∈ frontier data.K₁) :
    ContinuousWithinAt (perronEnvelope data) (closure data.Y) x := by
  have hxK₁ : x ∈ data.K₁ := by
    rw [← data.isCompact_K₁.isClosed.closure_eq]
    exact frontier_subset_closure hx
  have hbarrierX : data.barrier₁ x = 1 := data.barrier₁_eq_one_on_K₁ hxK₁
  rw [ContinuousWithinAt, data.perronEnvelope_eq_one_on_frontier_K₁ hx]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by
      have h := data.continuous_barrier₁.continuousAt.tendsto.mono_left
        (show 𝓝[closure data.Y] x ≤ 𝓝 x from inf_le_left)
      simpa only [hbarrierX] using h)
    tendsto_const_nhds
  · exact fun y => data.perronFamily_barrier₁.le_envelope y
  · exact fun y => PerronFamily.envelope_le_one y

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem chartwiseHarmonicOn_continuousAt {u : X → ℝ} {s : Set X}
    (hu : ChartwiseHarmonicOn u s) {x : X} (hx : x ∈ s) : ContinuousAt u x := by
  have hxSource : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hpull := (hu x hx).1.continuousAt.comp ((chartAt ℂ x).continuousAt hxSource)
  have heq : (inChart u x) ∘ (chartAt ℂ x) =ᶠ[𝓝 x] u := by
    filter_upwards [(chartAt ℂ x).eventually_left_inverse hxSource] with y hy
    exact congrArg u hy
  exact hpull.congr_of_eventuallyEq heq.symm

theorem continuousOn_perronEnvelope_closure :
    ContinuousOn (perronEnvelope data) (closure data.Y) := by
  intro x hx
  by_cases hxY : x ∈ data.Y
  · exact chartwiseHarmonicOn_continuousAt (chartwiseHarmonicOn_perronEnvelope data) hxY
      |>.continuousWithinAt
  · have hxFrontierY : x ∈ frontier data.Y := by
      rw [frontier, data.isOpen_Y.interior_eq]
      exact ⟨hx, hxY⟩
    have hxFrontierUnion : x ∈ frontier (data.K₀ ∪ data.K₁) := by
      simpa only [Y, frontier_compl] using hxFrontierY
    rcases frontier_union_subset data.K₀ data.K₁ hxFrontierUnion with hxK₀ | hxK₁
    · exact data.continuousWithinAt_perronEnvelope_frontier_K₀ hxK₀.1
    · exact data.continuousWithinAt_perronEnvelope_frontier_K₁ hxK₁.2

theorem exists_twoBoundary_dirichlet_solution :
    Nonempty (TwoBoundaryDirichletSolution data) :=
  ⟨{
    u := perronEnvelope data
    continuousOn_closure' := data.continuousOn_perronEnvelope_closure
    harmonicOn' := chartwiseHarmonicOn_perronEnvelope data
    eq_zero_on_frontier_K₀' := data.perronEnvelope_eq_zero_on_frontier_K₀
    eq_one_on_frontier_K₁' := data.perronEnvelope_eq_one_on_frontier_K₁
  }⟩

end TwoDisksData

end
end Submission.Rado
