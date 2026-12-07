import Submission.CaratheodoryDiskArcDeriv

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def unitMulLinearEquiv (unit : ℂ) (unit_ne : unit ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  { toFun := fun point => unit * point
    invFun := fun point => unit⁻¹ * point
    map_add' := fun left right => by ring
    map_smul' := fun scalar point => by
      change unit * ((scalar : ℂ) * point) = (scalar : ℂ) * (unit * point)
      ring
    left_inv := fun point => by
      dsimp
      rw [← mul_assoc, inv_mul_cancel₀ unit_ne, one_mul]
    right_inv := fun point => by
      dsimp
      rw [← mul_assoc, mul_inv_cancel₀ unit_ne, one_mul] }

noncomputable def unitMulLinearIsometryEquiv (unit : ℂ) (unit_norm : ‖unit‖ = 1) :
    ℂ ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometryEquiv.mk (unitMulLinearEquiv unit (by
    intro unit_eq
    simp [unit_eq] at unit_norm)) (fun point => by
      change ‖unit * point‖ = ‖point‖
      rw [norm_mul, unit_norm, one_mul])

noncomputable def normalizedWeightedCircleEnergy (f : ℂ → ℝ≥0∞) (center : ℂ)
    (radius : ℝ) : ℝ≥0∞ :=
  ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal radius * f (diskCircleArc center radius angle)

@[simp]
theorem unitMulLinearIsometryEquiv_apply (unit : ℂ) (unit_norm : ‖unit‖ = 1)
    (point : ℂ) : unitMulLinearIsometryEquiv unit unit_norm point = unit * point := rfl

theorem diskCircleArc_eq_center_add_rotated_polar (center : ℂ) (radius angle : ℝ) :
    diskCircleArc center radius angle =
      center + (-center) * Complex.polarCoord.symm (radius, angle) := by
  have polar_eq : Complex.polarCoord.symm (radius, angle) = circleMap 0 radius angle := by
    simpa using center_add_polarCoord_symm_eq_circleMap (0 : ℂ) radius angle
  rw [polar_eq]
  simp [diskCircleArc]
  ring

theorem lintegral_normalizedWeightedCircleEnergy (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (center : ℂ) (center_norm : ‖center‖ = 1) :
    (∫⁻ radius in Set.Ioi (0 : ℝ), normalizedWeightedCircleEnergy f center radius) =
      ∫⁻ z, f z := by
  let rotated : ℂ → ℝ≥0∞ := fun z => f (center + (-center) * z)
  have rotated_measurable : Measurable rotated := by
    exact hf.comp (measurable_const.add (measurable_const.mul measurable_id))
  have energy_eq (radius : ℝ) :
      normalizedWeightedCircleEnergy f center radius = weightedCircleEnergy rotated 0 radius := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro angle _
    change ENNReal.ofReal radius * f (diskCircleArc center radius angle) =
      ENNReal.ofReal radius * rotated (0 + Complex.polarCoord.symm (radius, angle))
    rw [diskCircleArc_eq_center_add_rotated_polar]
    simp only [zero_add, rotated]
  calc
    (∫⁻ radius in Set.Ioi (0 : ℝ), normalizedWeightedCircleEnergy f center radius) =
        ∫⁻ radius in Set.Ioi (0 : ℝ), weightedCircleEnergy rotated 0 radius := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro radius _
      exact energy_eq radius
    _ = ∫⁻ z : ℂ, rotated z := lintegral_weightedCircleEnergy rotated rotated_measurable 0
    _ = ∫⁻ z : ℂ, f (center + z) := by
      let rotation := unitMulLinearIsometryEquiv (-center) (by simpa using center_norm)
      have rotation_integral := rotation.measurePreserving.lintegral_comp_emb
        rotation.toHomeomorph.measurableEmbedding (fun z : ℂ => f (center + z))
      simpa only [rotation, unitMulLinearIsometryEquiv_apply, rotated] using rotation_integral
    _ = ∫⁻ z : ℂ, f z := lintegral_add_left_eq_self f center

namespace JordanInsideRiemannData

theorem lintegral_normalizedWeightedCircleEnergy {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideRiemannData domains)
    {center : ℂ} (center_norm : ‖center‖ = 1) :
    (∫⁻ radius in Set.Ioi (0 : ℝ),
      normalizedWeightedCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center radius) =
        volume (planeComplexHomeomorph '' domains.inside) := by
  rw [Submission.lintegral_normalizedWeightedCircleEnergy _
    (diskDerivEnergyDensity_measurable data.complexInverseMap) center center_norm]
  rw [lintegral_diskDerivEnergyDensity]
  exact data.complexInverseMap_deriv_energy

theorem lintegral_normalizedWeightedCircleEnergy_lt_top
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    (∫⁻ radius in Set.Ioi (0 : ℝ),
      normalizedWeightedCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center radius) < ∞ := by
  rw [data.lintegral_normalizedWeightedCircleEnergy center_norm]
  exact data.complexInside_isBounded.measure_lt_top

end JordanInsideRiemannData

end Submission
