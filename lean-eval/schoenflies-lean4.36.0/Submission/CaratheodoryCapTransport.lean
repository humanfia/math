import Submission.CaratheodoryArcEndpoint
import Submission.CaratheodoryDiskCapArc

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable def complexInsideDiskHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    complexJordanInside domains ≃ₜ Metric.ball (0 : ℂ) 1 :=
  ((planeComplexHomeomorph.image domains.inside).symm.trans data.homeomorph).trans
    planeUnitBallComplexHomeomorph

@[simp]
theorem complexInsideDiskHomeomorph_coe
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : complexJordanInside domains) :
    (data.complexInsideDiskHomeomorph point : ℂ) = data.complexMap point := by
  simp only [complexInsideDiskHomeomorph, complexJordanInside]
  change planeComplexHomeomorph
      (data.homeomorph ((planeComplexHomeomorph.image domains.inside).symm point) : Plane) =
    data.complexMap point
  rw [data.complexMap_agrees]
  congr 1
  exact congrArg Subtype.val
    ((planeComplexHomeomorph.image domains.inside).apply_symm_apply point)

@[simp]
theorem complexInsideDiskHomeomorph_symm_coe
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (point : Metric.ball (0 : ℂ) 1) :
    ((data.complexInsideDiskHomeomorph.symm point : complexJordanInside domains) : ℂ) =
      data.complexInverseMap point := by
  have forward_eq := congrArg Subtype.val
    (data.complexInsideDiskHomeomorph.apply_symm_apply point)
  rw [data.complexInsideDiskHomeomorph_coe] at forward_eq
  have inverse_eq := data.complexInverseMap_map
    (data.complexInsideDiskHomeomorph.symm point)
  rw [forward_eq] at inverse_eq
  exact inverse_eq.symm

end JordanInsideRiemannData

noncomputable def normalizedDiskCapInUnitDisk (center : ℂ) (radius : ℝ) :
    Set (Metric.ball (0 : ℂ) 1) :=
  ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' normalizedDiskCap center radius

theorem normalizedDiskCapInUnitDisk_isOpen (center : ℂ) (radius : ℝ) :
    IsOpen (normalizedDiskCapInUnitDisk center radius) :=
  (normalizedDiskCap_isOpen center radius).preimage continuous_subtype_val

theorem normalizedDiskCapInUnitDisk_nonempty
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (normalizedDiskCapInUnitDisk center radius).Nonempty := by
  obtain ⟨point, point_mem⟩ :=
    normalizedDiskCap_nonempty center_norm radius_pos radius_lt_two
  exact ⟨⟨point, normalizedDiskCap_subset_unitBall center radius point_mem⟩, point_mem⟩

theorem normalizedDiskCapInUnitDisk_isConnected
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (normalizedDiskCapInUnitDisk center radius) := by
  change IsConnected
    (((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' normalizedDiskCap center radius)
  exact (normalizedDiskCap_isConnected center_norm radius_pos radius_lt_two).preimage_of_isOpenMap
    Subtype.val_injective isOpen_ball.isOpenMap_subtype_val
    (by
      intro point point_mem
      exact ⟨⟨point, normalizedDiskCap_subset_unitBall center radius point_mem⟩, rfl⟩)

namespace JordanInsideRiemannData

noncomputable def normalizedInverseCapInComplexInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    Set (complexJordanInside domains) :=
  data.complexInsideDiskHomeomorph.symm '' normalizedDiskCapInUnitDisk center radius

theorem normalizedInverseCapInComplexInside_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    IsOpen (data.normalizedInverseCapInComplexInside center radius) := by
  exact data.complexInsideDiskHomeomorph.symm.isOpen_image.mpr
    (normalizedDiskCapInUnitDisk_isOpen center radius)

theorem normalizedInverseCapInComplexInside_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (data.normalizedInverseCapInComplexInside center radius).Nonempty := by
  exact Set.Nonempty.image _
    (normalizedDiskCapInUnitDisk_nonempty center_norm radius_pos radius_lt_two)

theorem normalizedInverseCapInComplexInside_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (data.normalizedInverseCapInComplexInside center radius) := by
  rw [normalizedInverseCapInComplexInside,
    data.complexInsideDiskHomeomorph.symm.isConnected_image]
  exact normalizedDiskCapInUnitDisk_isConnected center_norm radius_pos radius_lt_two

end JordanInsideRiemannData

end Submission
