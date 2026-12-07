import Submission.ExteriorHomeomorph

open Set Metric Function

namespace Submission

noncomputable section

theorem closedUnitExterior_one_le_norm (point : ClosedUnitExterior) :
    1 ≤ ‖(point : Plane)‖ := by
  rw [← not_lt]
  intro point_norm_lt
  exact point.property (mem_ball_zero_iff.mpr point_norm_lt)

theorem closedUnitExterior_ne_zero (point : ClosedUnitExterior) :
    (point : Plane) ≠ 0 := by
  intro point_eq_zero
  have point_norm_ge := closedUnitExterior_one_le_norm point
  rw [point_eq_zero, norm_zero] at point_norm_ge
  norm_num at point_norm_ge

def closedUnitExteriorDirection (point : ClosedUnitExterior) : UnitSphere :=
  ⟨‖(point : Plane)‖⁻¹ • (point : Plane), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (norm_nonneg (point : Plane)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (closedUnitExterior_ne_zero point))]⟩

@[simp]
theorem norm_closedUnitExteriorDirection (point : ClosedUnitExterior) :
    ‖(closedUnitExteriorDirection point : Plane)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (closedUnitExteriorDirection point).property

theorem continuous_closedUnitExteriorDirection :
    Continuous closedUnitExteriorDirection := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_subtype_val).inv₀ fun point ↦
    norm_ne_zero_iff.mpr (closedUnitExterior_ne_zero point)).smul continuous_subtype_val

theorem norm_smul_closedUnitExteriorDirection (point : ClosedUnitExterior) :
    ‖(point : Plane)‖ • (closedUnitExteriorDirection point : Plane) = point := by
  change ‖(point : Plane)‖ • (‖(point : Plane)‖⁻¹ • (point : Plane)) = point
  rw [smul_smul, mul_inv_cancel₀
    (norm_ne_zero_iff.mpr (closedUnitExterior_ne_zero point)), one_smul]

def radialExteriorValue (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : ClosedUnitExterior) : Plane :=
  ‖(point : Plane)‖ • (homeomorph (closedUnitExteriorDirection point) : Plane)

@[simp]
theorem norm_radialExteriorValue (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : ClosedUnitExterior) :
    ‖radialExteriorValue homeomorph point‖ = ‖(point : Plane)‖ := by
  rw [radialExteriorValue, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg (point : Plane)),
    mem_sphere_zero_iff_norm.mp (homeomorph (closedUnitExteriorDirection point)).property,
    mul_one]

def radialExteriorMap (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : ClosedUnitExterior) : ClosedUnitExterior :=
  ⟨radialExteriorValue homeomorph point, fun image_mem_ball ↦ by
    have image_norm_lt : ‖radialExteriorValue homeomorph point‖ < 1 :=
      mem_ball_zero_iff.mp image_mem_ball
    rw [norm_radialExteriorValue] at image_norm_lt
    exact (not_lt_of_ge (closedUnitExterior_one_le_norm point)) image_norm_lt⟩

@[simp]
theorem coe_radialExteriorMap (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : ClosedUnitExterior) :
    (radialExteriorMap homeomorph point : Plane) = radialExteriorValue homeomorph point :=
  rfl

@[simp]
theorem norm_radialExteriorMap (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : ClosedUnitExterior) :
    ‖(radialExteriorMap homeomorph point : Plane)‖ = ‖(point : Plane)‖ :=
  norm_radialExteriorValue homeomorph point

theorem continuous_radialExteriorMap (homeomorph : UnitSphere ≃ₜ UnitSphere) :
    Continuous (radialExteriorMap homeomorph) := by
  apply Continuous.subtype_mk
  exact (continuous_norm.comp continuous_subtype_val).smul
    (continuous_subtype_val.comp
      (homeomorph.continuous.comp continuous_closedUnitExteriorDirection))

@[simp]
theorem closedUnitExteriorDirection_radialExteriorMap
    (homeomorph : UnitSphere ≃ₜ UnitSphere) (point : ClosedUnitExterior) :
    closedUnitExteriorDirection (radialExteriorMap homeomorph point) =
      homeomorph (closedUnitExteriorDirection point) := by
  apply Subtype.ext
  change ‖(radialExteriorMap homeomorph point : Plane)‖⁻¹ •
      (radialExteriorValue homeomorph point) =
    (homeomorph (closedUnitExteriorDirection point) : Plane)
  rw [norm_radialExteriorMap, radialExteriorValue, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (closedUnitExterior_ne_zero point)), one_smul]

@[simp]
theorem radialExteriorMap_symm_apply (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : ClosedUnitExterior) :
    radialExteriorMap homeomorph.symm (radialExteriorMap homeomorph point) = point := by
  apply Subtype.ext
  change radialExteriorValue homeomorph.symm (radialExteriorMap homeomorph point) = point
  rw [radialExteriorValue, norm_radialExteriorMap,
    closedUnitExteriorDirection_radialExteriorMap,
    homeomorph.symm_apply_apply, norm_smul_closedUnitExteriorDirection]

noncomputable def radialExteriorHomeomorph (homeomorph : UnitSphere ≃ₜ UnitSphere) :
    ClosedUnitExterior ≃ₜ ClosedUnitExterior where
  toFun := radialExteriorMap homeomorph
  invFun := radialExteriorMap homeomorph.symm
  left_inv := radialExteriorMap_symm_apply homeomorph
  right_inv point := by
    simpa using radialExteriorMap_symm_apply homeomorph.symm point
  continuous_toFun := continuous_radialExteriorMap homeomorph
  continuous_invFun := continuous_radialExteriorMap homeomorph.symm

@[simp]
theorem closedUnitExteriorDirection_unitSphereToClosedUnitExterior (point : UnitSphere) :
    closedUnitExteriorDirection (unitSphereToClosedUnitExterior point) = point := by
  apply Subtype.ext
  change ‖(point : Plane)‖⁻¹ • (point : Plane) = point
  rw [mem_sphere_zero_iff_norm.mp point.property, inv_one, one_smul]

@[simp]
theorem radialExteriorHomeomorph_unitSphere (homeomorph : UnitSphere ≃ₜ UnitSphere)
    (point : UnitSphere) :
    radialExteriorHomeomorph homeomorph (unitSphereToClosedUnitExterior point) =
      unitSphereToClosedUnitExterior (homeomorph point) := by
  apply Subtype.ext
  change radialExteriorValue homeomorph (unitSphereToClosedUnitExterior point) =
    (homeomorph point : Plane)
  rw [radialExteriorValue, coe_unitSphereToClosedUnitExterior,
    mem_sphere_zero_iff_norm.mp point.property,
    closedUnitExteriorDirection_unitSphereToClosedUnitExterior, one_smul]

namespace JordanInsideRiemannData

noncomputable def jordanRegionalHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) : JordanRegionalHomeomorphData domains where
  inside := data.jordanInsideHomeomorphData
  outside := data.jordanOutsideHomeomorphData

end JordanInsideRiemannData

noncomputable def jordanRegionalHomeomorphData
    {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    JordanRegionalHomeomorphData domains :=
  (jordanInsideRiemannData domains).jordanRegionalHomeomorphData

namespace JordanRegionalHomeomorphData

noncomputable def correctedOutsideHomeomorph
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanRegionalHomeomorphData domains) :
    ClosedUnitExterior ≃ₜ OutsideClosure domains :=
  (radialExteriorHomeomorph data.boundaryDiscrepancy).trans data.outside.homeomorph

theorem correctedOutsideBoundaryMap_eq_inside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanRegionalHomeomorphData domains) (point : UnitSphere) :
    outsideBoundaryMap domains data.correctedOutsideHomeomorph point =
      insideBoundaryMap domains data.inside.homeomorph point := by
  calc
    outsideBoundaryMap domains data.correctedOutsideHomeomorph point =
        outsideBoundaryMap domains data.outside.homeomorph
          (data.boundaryDiscrepancy point) := by
      simp only [outsideBoundaryMap, correctedOutsideHomeomorph, Homeomorph.trans_apply,
        radialExteriorHomeomorph_unitSphere]
    _ = insideBoundaryMap domains data.inside.homeomorph point :=
      data.outsideBoundaryMap_boundaryDiscrepancy point

theorem correctedOutsideBoundaryMap_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanRegionalHomeomorphData domains) :
    Set.range (outsideBoundaryMap domains data.correctedOutsideHomeomorph) =
      Set.range r := by
  calc
    Set.range (outsideBoundaryMap domains data.correctedOutsideHomeomorph) =
        Set.range (insideBoundaryMap domains data.inside.homeomorph) := by
      apply Set.Subset.antisymm
      · rintro target ⟨point, rfl⟩
        exact ⟨point, (data.correctedOutsideBoundaryMap_eq_inside point).symm⟩
      · rintro target ⟨point, rfl⟩
        exact ⟨point, data.correctedOutsideBoundaryMap_eq_inside point⟩
    _ = Set.range r := data.inside.boundary_range

noncomputable def correctedOutsideHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanRegionalHomeomorphData domains) :
    JordanOutsideHomeomorphData domains where
  homeomorph := data.correctedOutsideHomeomorph
  boundary_range := data.correctedOutsideBoundaryMap_range

end JordanRegionalHomeomorphData

structure JordanAgreeingHomeomorphData {r : UnitSphere → Plane}
    (domains : JordanDomainData r) where
  inside : JordanInsideHomeomorphData domains
  outside : JordanOutsideHomeomorphData domains
  boundary_eq (point : UnitSphere) :
    outsideBoundaryMap domains outside.homeomorph point =
      insideBoundaryMap domains inside.homeomorph point

namespace JordanRegionalHomeomorphData

noncomputable def correctedAgreeingHomeomorphData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanRegionalHomeomorphData domains) :
    JordanAgreeingHomeomorphData domains where
  inside := data.inside
  outside := data.correctedOutsideHomeomorphData
  boundary_eq := data.correctedOutsideBoundaryMap_eq_inside

end JordanRegionalHomeomorphData

noncomputable def jordanAgreeingHomeomorphData
    {r : UnitSphere → Plane} (domains : JordanDomainData r) :
    JordanAgreeingHomeomorphData domains :=
  (jordanRegionalHomeomorphData domains).correctedAgreeingHomeomorphData

end

end Submission
