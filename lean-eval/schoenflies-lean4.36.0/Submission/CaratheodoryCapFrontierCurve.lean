import Submission.CaratheodoryCapClosedFrontier

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseCap_frontier_diff_complexInside_subset_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    frontier (data.normalizedInverseCap center radius) \ complexJordanInside domains ⊆
      planeComplexHomeomorph '' Set.range r := by
  intro point point_mem
  rw [← frontier_complexJordanInside domains]
  have point_mem_closure : point ∈ closure (complexJordanInside domains) :=
    closure_mono (data.normalizedInverseCap_subset_complexInside center radius)
      (frontier_subset_closure point_mem.1)
  have complexInside_isOpen : IsOpen (complexJordanInside domains) :=
    planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen
  rw [complexInside_isOpen.frontier_eq]
  exact ⟨point_mem_closure, point_mem.2⟩

theorem normalizedInverseCap_frontier_subset_inverseArc_union_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    frontier (data.normalizedInverseCap center radius) ⊆
      Set.range (fun angle : normalizedArcAngleSet radius ↦
        (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle : ℂ)) ∪
      (planeComplexHomeomorph '' Set.range r) := by
  intro point point_mem
  by_cases point_inside : point ∈ complexJordanInside domains
  · left
    rw [← data.normalizedInverseCap_relative_frontier_eq_normalizedInverseArcMap_range
      center_norm radius_pos radius_lt_two]
    exact ⟨point_mem, point_inside⟩
  · right
    exact data.normalizedInverseCap_frontier_diff_complexInside_subset_curve center radius
      ⟨point_mem, point_inside⟩

end JordanInsideRiemannData

end Submission
