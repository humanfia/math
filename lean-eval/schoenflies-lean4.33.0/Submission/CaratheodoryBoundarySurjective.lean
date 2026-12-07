import Submission.CaratheodoryBoundaryRange

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem exists_normalizedInversePlaneBoundaryValue_eq_of_mem_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {point : Plane} (point_mem_curve : point ∈ Set.range r) :
    ∃ center : Metric.sphere (0 : ℂ) 1,
      (data.normalizedInversePlaneBoundaryMap center : Plane) = point := by
  have point_mem_frontier : point ∈ frontier domains.inside := by
    rw [domains.frontier_inside]
    exact point_mem_curve
  obtain ⟨insideSequence, insideSequence_mem, insideSequence_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (frontier_subset_closure point_mem_frontier)
  let insidePoint (n : ℕ) : domains.inside := ⟨insideSequence n, insideSequence_mem n⟩
  let diskSequence (n : ℕ) : ℂ :=
    planeComplexHomeomorph (data.homeomorph (insidePoint n) : Plane)
  have diskSequence_mem (n : ℕ) : diskSequence n ∈ Metric.ball (0 : ℂ) 1 := by
    change (planeUnitBallComplexHomeomorph (data.homeomorph (insidePoint n)) : ℂ) ∈
      Metric.ball (0 : ℂ) 1
    exact (planeUnitBallComplexHomeomorph (data.homeomorph (insidePoint n))).property
  have inverseMap_diskSequence (n : ℕ) :
      data.complexInverseMap (diskSequence n) = planeComplexHomeomorph (insidePoint n : Plane) := by
    dsimp only [diskSequence]
    rw [data.complexMap_agrees]
    exact data.complexInverseMap_map
      ⟨planeComplexHomeomorph (insidePoint n : Plane),
        ⟨(insidePoint n : Plane), (insidePoint n).property, rfl⟩⟩
  have inversePlane_diskSequence (n : ℕ) :
      data.normalizedInversePlaneValue (diskSequence n) = insideSequence n := by
    rw [normalizedInversePlaneValue, inverseMap_diskSequence,
      planeComplexHomeomorph.symm_apply_apply]
  obtain ⟨diskLimit, diskLimit_mem, indices, indices_strictMono, diskLimit_tendsto⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).isSeqCompact
      (fun n ↦ Metric.ball_subset_closedBall (diskSequence_mem n))
  have insideSubsequence_tendsto : Tendsto (insideSequence ∘ indices) atTop (𝓝 point) :=
    insideSequence_tendsto.comp indices_strictMono.tendsto_atTop
  have diskLimit_not_mem_ball : diskLimit ∉ Metric.ball (0 : ℂ) 1 := by
    intro diskLimit_mem_ball
    have inverse_tendsto : Tendsto
        (fun n ↦ data.normalizedInversePlaneValue (diskSequence (indices n))) atTop
        (𝓝 (data.normalizedInversePlaneValue diskLimit)) :=
      (data.normalizedInversePlaneValue_continuousAt diskLimit_mem_ball).tendsto.comp
        diskLimit_tendsto
    have inverse_tendsto_point : Tendsto
        (fun n ↦ data.normalizedInversePlaneValue (diskSequence (indices n))) atTop
        (𝓝 point) := by
      convert insideSubsequence_tendsto using 1
      funext n
      exact inversePlane_diskSequence (indices n)
    have inverse_eq_point : data.normalizedInversePlaneValue diskLimit = point :=
      tendsto_nhds_unique inverse_tendsto inverse_tendsto_point
    have inverse_mem_inside := data.normalizedInversePlaneValue_mem_originalInside diskLimit_mem_ball
    rw [inverse_eq_point] at inverse_mem_inside
    exact Set.disjoint_left.mp domains.curve_disjoint_inside point_mem_curve inverse_mem_inside
  let diskLimitClosed : ComplexClosedUnitDisk := ⟨diskLimit, diskLimit_mem⟩
  have diskLimit_norm : ‖diskLimit‖ = 1 :=
    complexClosedUnitDisk_norm_eq_one_of_not_mem_ball diskLimitClosed diskLimit_not_mem_ball
  let center : Metric.sphere (0 : ℂ) 1 :=
    ⟨diskLimit, mem_sphere_zero_iff_norm.mpr diskLimit_norm⟩
  have diskSubsequence_mem : ∀ᶠ n in atTop,
      diskSequence (indices n) ∈ Metric.ball (0 : ℂ) 1 :=
    Eventually.of_forall fun n ↦ diskSequence_mem (indices n)
  have inverse_tendsto_boundary : Tendsto
      (fun n ↦ data.normalizedInversePlaneValue (diskSequence (indices n))) atTop
      (𝓝 (data.normalizedInversePlaneBoundaryValue diskLimit diskLimit_norm : Plane)) :=
    data.normalizedInversePlaneValue_tendsto_boundaryValue diskLimit_norm diskSubsequence_mem
      diskLimit_tendsto
  have inverse_tendsto_point : Tendsto
      (fun n ↦ data.normalizedInversePlaneValue (diskSequence (indices n))) atTop
      (𝓝 point) := by
    convert insideSubsequence_tendsto using 1
    funext n
    exact inversePlane_diskSequence (indices n)
  have boundary_eq_point :
      (data.normalizedInversePlaneBoundaryValue diskLimit diskLimit_norm : Plane) = point :=
    tendsto_nhds_unique inverse_tendsto_boundary inverse_tendsto_point
  refine ⟨center, ?_⟩
  simpa only [normalizedInversePlaneBoundaryMap, center] using boundary_eq_point

theorem curve_subset_normalizedInversePlaneBoundaryMap_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Set.range r ⊆ Set.range (fun center ↦ (data.normalizedInversePlaneBoundaryMap center : Plane)) := by
  intro point point_mem
  obtain ⟨center, center_eq⟩ :=
    data.exists_normalizedInversePlaneBoundaryValue_eq_of_mem_curve point_mem
  exact ⟨center, center_eq⟩

theorem normalizedInversePlaneBoundaryMap_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Set.range (fun center ↦ (data.normalizedInversePlaneBoundaryMap center : Plane)) =
      Set.range r :=
  Set.Subset.antisymm data.normalizedInversePlaneBoundaryMap_range_subset_curve
    data.curve_subset_normalizedInversePlaneBoundaryMap_range

end

end JordanInsideRiemannData

end Submission
