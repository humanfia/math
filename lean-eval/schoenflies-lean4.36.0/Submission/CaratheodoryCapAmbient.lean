import Submission.CaratheodoryCapTransport

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable def normalizedInverseCap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) : Set ℂ :=
  ((↑) : complexJordanInside domains → ℂ) ''
    data.normalizedInverseCapInComplexInside center radius

theorem normalizedInverseCap_eq_image
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    data.normalizedInverseCap center radius =
      data.complexInverseMap '' normalizedDiskCap center radius := by
  ext point
  constructor
  · rintro ⟨insidePoint, ⟨diskPoint, diskPoint_mem, insidePoint_eq⟩, rfl⟩
    refine ⟨(diskPoint : ℂ), diskPoint_mem, ?_⟩
    rw [← data.complexInsideDiskHomeomorph_symm_coe diskPoint, insidePoint_eq]
  · rintro ⟨diskPoint, diskPoint_mem, rfl⟩
    have diskPoint_unit : diskPoint ∈ Metric.ball (0 : ℂ) 1 :=
      normalizedDiskCap_subset_unitBall center radius diskPoint_mem
    let diskPointSubtype : Metric.ball (0 : ℂ) 1 := ⟨diskPoint, diskPoint_unit⟩
    let insidePoint := data.complexInsideDiskHomeomorph.symm diskPointSubtype
    refine ⟨insidePoint, ⟨diskPointSubtype, diskPoint_mem, rfl⟩, ?_⟩
    exact data.complexInsideDiskHomeomorph_symm_coe diskPointSubtype

theorem normalizedInverseCap_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    IsOpen (data.normalizedInverseCap center radius) := by
  apply (planeComplexHomeomorph.isOpen_image.mpr domains.inside_isOpen).isOpenMap_subtype_val
  exact data.normalizedInverseCapInComplexInside_isOpen center radius

theorem normalizedInverseCap_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (data.normalizedInverseCap center radius).Nonempty :=
  Set.Nonempty.image _
    (data.normalizedInverseCapInComplexInside_nonempty center_norm radius_pos radius_lt_two)

theorem normalizedInverseCap_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (data.normalizedInverseCap center radius) :=
  (data.normalizedInverseCapInComplexInside_isConnected center_norm radius_pos radius_lt_two).image
    _ continuous_subtype_val.continuousOn

theorem normalizedInverseCap_subset_complexInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    data.normalizedInverseCap center radius ⊆ complexJordanInside domains := by
  rintro _ ⟨point, _, rfl⟩
  exact point.property

theorem normalizedInverseCap_isBounded
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    Bornology.IsBounded (data.normalizedInverseCap center radius) :=
  data.complexInside_isBounded.subset
    (data.normalizedInverseCap_subset_complexInside center radius)

end JordanInsideRiemannData

end Submission
