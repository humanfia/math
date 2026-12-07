import Submission.CaratheodoryCapAmbient

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

theorem subtypeVal_image_frontier_preimage
    {X : Type*} [TopologicalSpace X] {ambient region : Set X}
    (ambient_isOpen : IsOpen ambient) :
    ((↑) : ambient → X) ''
        frontier (((↑) : ambient → X) ⁻¹' region) =
      frontier region ∩ ambient := by
  rw [← ambient_isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val]
  ext point
  simp [and_comm]

theorem normalizedDiskCapInUnitDisk_frontier_image
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ''
        frontier (normalizedDiskCapInUnitDisk center radius) =
      diskCircleArc center radius ''
        Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) := by
  rw [normalizedDiskCapInUnitDisk,
    subtypeVal_image_frontier_preimage isOpen_ball,
    ← diskCircleArc_image_eq_normalizedDiskCap_frontier_inter_unitBall
      center_norm radius_pos radius_lt_two]

namespace JordanInsideRiemannData

theorem normalizedInverseCap_preimage
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    ((↑) : complexJordanInside domains → ℂ) ⁻¹'
        data.normalizedInverseCap center radius =
      data.normalizedInverseCapInComplexInside center radius := by
  ext point
  simp [normalizedInverseCap]

theorem normalizedInverseCap_frontier_image
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    ((↑) : complexJordanInside domains → ℂ) ''
        frontier (data.normalizedInverseCapInComplexInside center radius) =
      frontier (data.normalizedInverseCap center radius) ∩ complexJordanInside domains := by
  rw [← data.normalizedInverseCap_preimage center radius]
  exact subtypeVal_image_frontier_preimage
    (planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen)

theorem normalizedInverseCap_relative_frontier_eq_inverseArc_image
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    frontier (data.normalizedInverseCap center radius) ∩ complexJordanInside domains =
      data.complexInverseMap ''
        (diskCircleArc center radius ''
          Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) := by
  rw [← data.normalizedInverseCap_frontier_image center radius,
    normalizedInverseCapInComplexInside,
    ← data.complexInsideDiskHomeomorph.symm.image_frontier
      (normalizedDiskCapInUnitDisk center radius),
    Set.image_image]
  ext point
  constructor
  · rintro ⟨diskPoint, diskPoint_mem, rfl⟩
    refine ⟨(diskPoint : ℂ), ?_, ?_⟩
    · rw [← normalizedDiskCapInUnitDisk_frontier_image center_norm radius_pos radius_lt_two]
      exact ⟨diskPoint, diskPoint_mem, rfl⟩
    · exact (data.complexInsideDiskHomeomorph_symm_coe diskPoint).symm
  · rintro ⟨diskPoint, diskPoint_mem, rfl⟩
    rw [← normalizedDiskCapInUnitDisk_frontier_image center_norm radius_pos radius_lt_two]
      at diskPoint_mem
    obtain ⟨diskPointSubtype, diskPointSubtype_mem, diskPoint_eq⟩ := diskPoint_mem
    refine ⟨diskPointSubtype, diskPointSubtype_mem, ?_⟩
    rw [← diskPoint_eq]
    exact data.complexInsideDiskHomeomorph_symm_coe diskPointSubtype

theorem normalizedInverseCap_relative_frontier_eq_normalizedInverseArcMap_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    frontier (data.normalizedInverseCap center radius) ∩ complexJordanInside domains =
      Set.range fun angle : normalizedArcAngleSet radius ↦
        (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle : ℂ) := by
  rw [data.normalizedInverseCap_relative_frontier_eq_inverseArc_image center_norm radius_pos
    radius_lt_two]
  ext point
  constructor
  · rintro ⟨_, ⟨angle, angle_mem, rfl⟩, rfl⟩
    exact ⟨⟨angle, angle_mem⟩, rfl⟩
  · rintro ⟨angle, rfl⟩
    exact ⟨diskCircleArc center radius angle, ⟨angle, angle.property, rfl⟩, rfl⟩

end JordanInsideRiemannData

end Submission
