import Submission.Pasting

open Set Metric Function

namespace Submission

noncomputable section

namespace JordanPastedHomeomorphData

noncomputable def ambientHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanPastedHomeomorphData domains) : Plane ≃ₜ Plane where
  toFun := data.regional.pastedForward
  invFun := data.regional.pastedInverse
  left_inv := data.inverse_forward
  right_inv := data.forward_inverse
  continuous_toFun := data.forward_continuous
  continuous_invFun := data.inverse_continuous

@[simp]
theorem ambientHomeomorph_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanPastedHomeomorphData domains) (point : Plane) :
    data.ambientHomeomorph point = data.regional.pastedForward point :=
  rfl

@[simp]
theorem ambientHomeomorph_symm_apply
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanPastedHomeomorphData domains) (point : Plane) :
    data.ambientHomeomorph.symm point = data.regional.pastedInverse point :=
  rfl

theorem ambientHomeomorph_unitSphere
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanPastedHomeomorphData domains) (point : UnitSphere) :
    data.ambientHomeomorph point =
      insideBoundaryMap domains data.regional.inside.homeomorph point := by
  rw [data.ambientHomeomorph_apply,
    data.regional.pastedForward_eq_inside_of_mem
      (Metric.sphere_subset_closedBall point.property)]
  rfl

theorem ambientHomeomorph_image_unitSphere
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanPastedHomeomorphData domains) :
    data.ambientHomeomorph '' UnitSphere = Set.range r := by
  apply Set.Subset.antisymm
  · rintro target ⟨source, source_sphere, rfl⟩
    let spherePoint : UnitSphere := ⟨source, source_sphere⟩
    rw [← data.regional.inside.boundary_range]
    exact ⟨spherePoint, (data.ambientHomeomorph_unitSphere spherePoint).symm⟩
  · intro target target_mem
    have target_mem_boundary : target ∈
        Set.range (insideBoundaryMap domains data.regional.inside.homeomorph) := by
      rw [data.regional.inside.boundary_range]
      exact target_mem
    obtain ⟨spherePoint, spherePoint_eq⟩ := target_mem_boundary
    refine ⟨spherePoint, spherePoint.property, ?_⟩
    rw [data.ambientHomeomorph_unitSphere]
    exact spherePoint_eq

end JordanPastedHomeomorphData

structure JordanAmbientHomeomorphData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  homeomorph : Plane ≃ₜ Plane
  sphere_image : homeomorph '' UnitSphere = Set.range r

namespace JordanPastedHomeomorphData

noncomputable def jordanAmbientHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanPastedHomeomorphData domains) :
    JordanAmbientHomeomorphData domains where
  homeomorph := data.ambientHomeomorph
  sphere_image := data.ambientHomeomorph_image_unitSphere

end JordanPastedHomeomorphData

noncomputable def jordanAmbientHomeomorphData
    {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    JordanAmbientHomeomorphData domains :=
  (jordanPastedHomeomorphData domains).jordanAmbientHomeomorphData

end

end Submission
