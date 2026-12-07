import Submission.JordanDomain

open Set Metric Function
open scoped Topology Real

namespace Submission

noncomputable section

theorem strictMetricExterior_isConnected (center : Plane) {radius : ℝ}
    (radius_nonneg : 0 ≤ radius) :
    IsConnected {point : Plane | radius < dist point center} := by
  let radialMap : ℝ × Plane → Plane := fun point ↦ center + point.1 • point.2
  have radialMap_continuous : Continuous radialMap :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have domain_isConnected : IsConnected (Set.Ioi radius ×ˢ (UnitSphere : Set Plane)) :=
    isConnected_Ioi.prod unitSphere_isConnected
  have image_isConnected := domain_isConnected.image radialMap radialMap_continuous.continuousOn
  rw [← show radialMap '' (Set.Ioi radius ×ˢ (UnitSphere : Set Plane)) =
      {point : Plane | radius < dist point center} by
    ext point
    constructor
    · rintro ⟨⟨scale, direction⟩, ⟨scale_mem, direction_mem⟩, rfl⟩
      have scale_pos : 0 < scale := radius_nonneg.trans_lt scale_mem
      have direction_norm : ‖direction‖ = 1 := by
        simpa [Metric.mem_sphere, dist_eq_norm] using direction_mem
      simpa [radialMap, dist_eq_norm, norm_smul, direction_norm, Real.norm_eq_abs,
        abs_of_pos scale_pos] using scale_mem
    · intro point_mem
      have distance_pos : 0 < dist point center := radius_nonneg.trans_lt point_mem
      let direction : Plane := (dist point center)⁻¹ • (point - center)
      have direction_norm : ‖direction‖ = 1 := by
        simp [direction, norm_smul, ← dist_eq_norm, distance_pos.ne']
      refine ⟨⟨dist point center, direction⟩, ⟨point_mem, ?_⟩, ?_⟩
      · simpa [Metric.mem_sphere, dist_eq_norm] using direction_norm
      · have norm_ne : ‖point - center‖ ≠ 0 := by
          simpa [dist_eq_norm] using distance_pos.ne'
        simp [radialMap, direction, smul_smul, dist_eq_norm, norm_ne]
  ]
  exact image_isConnected

namespace JordanDomainData

theorem curve_subset_closedBall_curveDiameter {r : UnitSphere → Plane}
    (domains : JordanDomainData r) {center : Plane} (center_mem : center ∈ Set.range r) :
    Set.range r ⊆ Metric.closedBall center (Metric.diam (Set.range r)) := by
  intro point point_mem
  rw [Metric.mem_closedBall]
  exact Metric.dist_le_diam_of_mem domains.curve_isCompact.isBounded point_mem center_mem

theorem inside_subset_closedBall_curveDiameter {r : UnitSphere → Plane}
    (domains : JordanDomainData r) {center : Plane} (center_mem : center ∈ Set.range r) :
    domains.inside ⊆ Metric.closedBall center (Metric.diam (Set.range r)) := by
  let exterior : Set Plane :=
    {point | Metric.diam (Set.range r) < dist point center}
  have exterior_isConnected : IsConnected exterior := by
    exact strictMetricExterior_isConnected center Metric.diam_nonneg
  have curve_subset_closedBall := domains.curve_subset_closedBall_curveDiameter center_mem
  have exterior_subset_complement : exterior ⊆ (Set.range r)ᶜ := by
    intro point point_exterior point_curve
    exact (not_le_of_gt point_exterior)
      (Metric.mem_closedBall.mp (curve_subset_closedBall point_curve))
  have outside_not_subset_closedBall :
      ¬domains.outside ⊆ Metric.closedBall center (Metric.diam (Set.range r)) := by
    intro outside_subset
    exact domains.outside_not_isBounded
      (Metric.isBounded_closedBall.subset outside_subset)
  obtain ⟨outsidePoint, outsidePoint_mem, outsidePoint_not_mem⟩ :=
    Set.not_subset.mp outside_not_subset_closedBall
  have outsidePoint_mem_exterior : outsidePoint ∈ exterior := by
    exact lt_of_not_ge (fun distance_le ↦ outsidePoint_not_mem
      (Metric.mem_closedBall.mpr distance_le))
  have exterior_subset_union : exterior ⊆ domains.inside ∪ domains.outside := by
    rw [← domains.complement_eq]
    exact exterior_subset_complement
  have exterior_inter_outside : (exterior ∩ domains.outside).Nonempty :=
    ⟨outsidePoint, outsidePoint_mem_exterior, outsidePoint_mem⟩
  have exterior_subset_outside : exterior ⊆ domains.outside :=
    exterior_isConnected.isPreconnected.subset_right_of_subset_union
      domains.inside_isOpen domains.outside_isOpen domains.inside_outside_disjoint
      exterior_subset_union exterior_inter_outside
  intro point point_inside
  rw [Metric.mem_closedBall]
  by_contra point_not_mem
  have point_mem_exterior : point ∈ exterior := lt_of_not_ge point_not_mem
  exact Set.disjoint_left.mp domains.inside_outside_disjoint point_inside
    (exterior_subset_outside point_mem_exterior)

theorem diam_inside_le_two_mul_diam_curve {r : UnitSphere → Plane}
    (domains : JordanDomainData r) :
    Metric.diam domains.inside ≤ 2 * Metric.diam (Set.range r) := by
  obtain ⟨center, center_mem⟩ := domains.curve_isConnected.nonempty
  exact (Metric.diam_mono (domains.inside_subset_closedBall_curveDiameter center_mem)
    Metric.isBounded_closedBall).trans (Metric.diam_closedBall Metric.diam_nonneg)

end JordanDomainData

end

end Submission
