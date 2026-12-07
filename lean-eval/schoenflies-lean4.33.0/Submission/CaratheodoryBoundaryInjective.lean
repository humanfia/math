import Submission.CaratheodoryBoundaryNoCollapsedArc
import Submission.CaratheodoryCollisionChordSides

open Set Metric Function Filter MeasureTheory Complex
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

theorem complexChordSphereHalfSides_nonempty
    {left right : ℂ} (left_norm : ‖left‖ = 1) (right_norm : ‖right‖ = 1)
    (left_ne_right : left ≠ right) :
    (Metric.sphere (0 : ℂ) 1 ∩ {point | 0 < complexChordSideValue left right point}).Nonempty ∧
      (Metric.sphere (0 : ℂ) 1 ∩
        {point | complexChordSideValue left right point < 0}).Nonempty := by
  obtain ⟨positivePoint, positivePoint_mem⟩ :=
    (complexChordHalfDisks_nonempty left_norm right_norm left_ne_right).1
  obtain ⟨negativePoint, negativePoint_mem⟩ :=
    (complexChordHalfDisks_nonempty left_norm right_norm left_ne_right).2
  constructor
  · by_contra positiveSphere_empty
    have sphere_subset_nonpositive : Metric.sphere (0 : ℂ) 1 ⊆
        {point | complexChordLinearValue left right point ≤
          complexChordLinearValue left right left} := by
      intro point point_sphere
      have point_nonpositive : complexChordSideValue left right point ≤ 0 :=
        le_of_not_gt fun point_positive ↦
          positiveSphere_empty ⟨point, point_sphere, point_positive⟩
      change complexChordLinearValue left right point ≤
        complexChordLinearValue left right left
      simpa only [complexChordSideValue, sub_nonpos] using point_nonpositive
    have hull_subset_nonpositive : convexHull ℝ (Metric.sphere (0 : ℂ) 1) ⊆
        {point | complexChordLinearValue left right point ≤
          complexChordLinearValue left right left} :=
      convexHull_min sphere_subset_nonpositive
        (convex_halfSpace_le (complexChordLinearValue_isLinearMap left right)
          (complexChordLinearValue left right left))
    have positivePoint_hull : positivePoint ∈ convexHull ℝ (Metric.sphere (0 : ℂ) 1) := by
      rw [convexHull_sphere_eq_closedBall (0 : ℂ) (by norm_num)]
      exact Metric.ball_subset_closedBall positivePoint_mem.1
    have positivePoint_nonpositive := hull_subset_nonpositive positivePoint_hull
    change complexChordLinearValue left right positivePoint ≤
      complexChordLinearValue left right left at positivePoint_nonpositive
    have positivePoint_positive := positivePoint_mem.2
    change 0 < complexChordLinearValue left right positivePoint -
      complexChordLinearValue left right left at positivePoint_positive
    linarith
  · by_contra negativeSphere_empty
    have sphere_subset_nonnegative : Metric.sphere (0 : ℂ) 1 ⊆
        {point | complexChordLinearValue left right left ≤
          complexChordLinearValue left right point} := by
      intro point point_sphere
      have point_nonnegative : 0 ≤ complexChordSideValue left right point :=
        le_of_not_gt fun point_negative ↦
          negativeSphere_empty ⟨point, point_sphere, point_negative⟩
      change complexChordLinearValue left right left ≤
        complexChordLinearValue left right point
      simpa only [complexChordSideValue, sub_nonneg] using point_nonnegative
    have hull_subset_nonnegative : convexHull ℝ (Metric.sphere (0 : ℂ) 1) ⊆
        {point | complexChordLinearValue left right left ≤
          complexChordLinearValue left right point} :=
      convexHull_min sphere_subset_nonnegative
        (convex_halfSpace_ge (complexChordLinearValue_isLinearMap left right)
          (complexChordLinearValue left right left))
    have negativePoint_hull : negativePoint ∈ convexHull ℝ (Metric.sphere (0 : ℂ) 1) := by
      rw [convexHull_sphere_eq_closedBall (0 : ℂ) (by norm_num)]
      exact Metric.ball_subset_closedBall negativePoint_mem.1
    have negativePoint_nonnegative := hull_subset_nonnegative negativePoint_hull
    change complexChordLinearValue left right left ≤
      complexChordLinearValue left right negativePoint at negativePoint_nonnegative
    have negativePoint_negative := negativePoint_mem.2
    change complexChordLinearValue left right negativePoint -
      complexChordLinearValue left right left < 0 at negativePoint_negative
    linarith

namespace JordanInsideRiemannData

theorem normalizedInversePlaneBoundaryValue_mem_closure_chordPositiveSide
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {left right target : ℂ}
    (target_norm : ‖target‖ = 1)
    (target_positive : 0 < complexChordSideValue left right target) :
    (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
      closure (data.normalizedInversePlaneChordPositiveSide left right) := by
  let route := data.normalizedInversePlaneBoundaryCapRoute target target_norm
  have radial_positive : ∀ᶠ n in atTop,
      0 < complexChordSideValue left right (route.radialSourcePoint n) :=
    (route.radialSourcePoint_tendsto_center target_norm).eventually
      ((isOpen_lt continuous_const (complexChordSideValue_continuous left right)).mem_nhds
        target_positive)
  have radial_image_mem : ∀ᶠ n in atTop,
      data.normalizedInversePlaneBoundaryRadialSequence target target_norm n ∈
        data.normalizedInversePlaneChordPositiveSide left right := by
    filter_upwards [radial_positive] with n point_positive
    rw [data.normalizedInversePlaneChordPositiveSide_eq_image]
    refine ⟨route.radialSourcePoint n, ?_, rfl⟩
    exact ⟨(route.radialSourcePoint_mem_own_cap target_norm n).2, point_positive⟩
  apply isClosed_closure.mem_of_tendsto
    (data.normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue target target_norm)
  exact radial_image_mem.mono fun _ point_mem ↦ subset_closure point_mem

theorem normalizedInversePlaneBoundaryValue_mem_closure_chordNegativeSide
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {left right target : ℂ}
    (target_norm : ‖target‖ = 1)
    (target_negative : complexChordSideValue left right target < 0) :
    (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
      closure (data.normalizedInversePlaneChordNegativeSide left right) := by
  let route := data.normalizedInversePlaneBoundaryCapRoute target target_norm
  have radial_negative : ∀ᶠ n in atTop,
      complexChordSideValue left right (route.radialSourcePoint n) < 0 :=
    (route.radialSourcePoint_tendsto_center target_norm).eventually
      ((isOpen_lt (complexChordSideValue_continuous left right) continuous_const).mem_nhds
        target_negative)
  have radial_image_mem : ∀ᶠ n in atTop,
      data.normalizedInversePlaneBoundaryRadialSequence target target_norm n ∈
        data.normalizedInversePlaneChordNegativeSide left right := by
    filter_upwards [radial_negative] with n point_negative
    rw [data.normalizedInversePlaneChordNegativeSide_eq_image]
    refine ⟨route.radialSourcePoint n, ?_, rfl⟩
    exact ⟨(route.radialSourcePoint_mem_own_cap target_norm n).2, point_negative⟩
  apply isClosed_closure.mem_of_tendsto
    (data.normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue target target_norm)
  exact radial_image_mem.mono fun _ point_mem ↦ subset_closure point_mem

theorem normalizedInversePlaneBoundaryValue_eq_collisionValue_of_mem_chordLoopInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains)
    (left right : Metric.sphere (0 : ℂ) 1) (left_ne_right : left ≠ right)
    (endpoints_eq : data.normalizedInversePlaneBoundaryMap left =
      data.normalizedInversePlaneBoundaryMap right)
    {target : ℂ} (target_norm : ‖target‖ = 1)
    (value_mem : (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
      closure (data.normalizedInversePlaneCollisionChordJordanDomainData left right
        left_ne_right endpoints_eq).inside) :
    (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) =
      (data.normalizedInversePlaneBoundaryMap left : Plane) := by
  let loopDomains := data.normalizedInversePlaneCollisionChordJordanDomainData left right
    left_ne_right endpoints_eq
  have value_curve := data.normalizedInversePlaneBoundaryValue_mem_curve target_norm
  rw [loopDomains.closure_inside_eq] at value_mem
  rcases value_mem with value_inside | value_loop
  · have value_original_inside :=
      data.normalizedInversePlaneCollisionChordLoopInside_subset_originalInside left right
        left_ne_right endpoints_eq value_inside
    exact (Set.disjoint_left.mp domains.curve_disjoint_inside value_curve
      value_original_inside).elim
  · have value_intersection :
        (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
          Set.range (data.normalizedInversePlaneCollisionChordLoopMap left right left_ne_right
            endpoints_eq) ∩ Set.range r :=
      ⟨value_loop, value_curve⟩
    rw [data.normalizedInversePlaneCollisionChordLoopMap_range_inter_curve left right
      left_ne_right endpoints_eq] at value_intersection
    exact value_intersection

theorem normalizedInversePlaneBoundaryMap_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Function.Injective data.normalizedInversePlaneBoundaryMap := by
  intro left right endpoints_eq
  by_contra left_ne_right
  have left_value_ne_right_value : (left : ℂ) ≠ (right : ℂ) := fun values_eq ↦
    left_ne_right (Subtype.ext values_eq)
  have sphere_sides_nonempty := complexChordSphereHalfSides_nonempty
    (complexUnitSphere_norm left) (complexUnitSphere_norm right) left_value_ne_right_value
  rcases data.normalizedInversePlaneChordSides_loopInside_alternative left right left_ne_right
      endpoints_eq with positive_bounded | negative_bounded
  · obtain ⟨positiveCenter, positiveCenter_sphere, positiveCenter_sign⟩ :=
      sphere_sides_nonempty.1
    have positiveCenter_norm : ‖positiveCenter‖ = 1 :=
      mem_sphere_zero_iff_norm.mp positiveCenter_sphere
    have positive_source_open : IsOpen
        {point : ℂ | 0 < complexChordSideValue left right point} :=
      isOpen_lt continuous_const (complexChordSideValue_continuous left right)
    obtain ⟨arcRadius, arcRadius_pos, arc_subset_positive⟩ :=
      Metric.isOpen_iff.mp positive_source_open positiveCenter positiveCenter_sign
    apply data.normalizedInversePlaneBoundaryValue_not_constant_on_ball positiveCenter
      positiveCenter_norm arcRadius_pos (data.normalizedInversePlaneBoundaryMap left : Plane)
    intro target target_norm target_mem
    apply data.normalizedInversePlaneBoundaryValue_eq_collisionValue_of_mem_chordLoopInsideClosure
      left right left_ne_right endpoints_eq target_norm
    rw [← positive_bounded.1]
    exact data.normalizedInversePlaneBoundaryValue_mem_closure_chordPositiveSide target_norm
      (arc_subset_positive target_mem)
  · obtain ⟨negativeCenter, negativeCenter_sphere, negativeCenter_sign⟩ :=
      sphere_sides_nonempty.2
    have negativeCenter_norm : ‖negativeCenter‖ = 1 :=
      mem_sphere_zero_iff_norm.mp negativeCenter_sphere
    have negative_source_open : IsOpen
        {point : ℂ | complexChordSideValue left right point < 0} :=
      isOpen_lt (complexChordSideValue_continuous left right) continuous_const
    obtain ⟨arcRadius, arcRadius_pos, arc_subset_negative⟩ :=
      Metric.isOpen_iff.mp negative_source_open negativeCenter negativeCenter_sign
    apply data.normalizedInversePlaneBoundaryValue_not_constant_on_ball negativeCenter
      negativeCenter_norm arcRadius_pos (data.normalizedInversePlaneBoundaryMap left : Plane)
    intro target target_norm target_mem
    apply data.normalizedInversePlaneBoundaryValue_eq_collisionValue_of_mem_chordLoopInsideClosure
      left right left_ne_right endpoints_eq target_norm
    rw [← negative_bounded.1]
    exact data.normalizedInversePlaneBoundaryValue_mem_closure_chordNegativeSide target_norm
      (arc_subset_negative target_mem)

end JordanInsideRiemannData

end

end Submission
