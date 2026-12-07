import Submission.CaratheodoryArcCollision
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def normalizedArcPeriod (radius : ℝ) : ℝ :=
  2 * diskCircleHalfAngle radius

noncomputable def normalizedArcClosureIccHomeomorph (radius : ℝ) (radius_lt_two : radius < 2) :
    closure (normalizedArcAngleSet radius) ≃ₜ
      Set.Icc (-diskCircleHalfAngle radius)
        (-diskCircleHalfAngle radius + normalizedArcPeriod radius) :=
  Homeomorph.setCongr (by
    rw [closure_normalizedArcAngleSet radius_lt_two]
    congr 1
    dsimp [normalizedArcPeriod]
    ring)

@[simp]
theorem normalizedArcClosureIccHomeomorph_apply
    (radius : ℝ) (radius_lt_two : radius < 2)
    (point : closure (normalizedArcAngleSet radius)) :
    (normalizedArcClosureIccHomeomorph radius radius_lt_two point : ℝ) = point := rfl

@[simp]
theorem normalizedArcClosureIccHomeomorph_symm_apply
    (radius : ℝ) (radius_lt_two : radius < 2)
    (point : Set.Icc (-diskCircleHalfAngle radius)
      (-diskCircleHalfAngle radius + normalizedArcPeriod radius)) :
    ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm point : ℝ) = point := rfl

theorem normalizedArcClosureIccHomeomorph_leftEndpoint
    (radius : ℝ) (radius_lt_two : radius < 2) :
    normalizedArcClosureIccHomeomorph radius radius_lt_two
        (normalizedArcLeftEndpointAngle radius radius_lt_two) =
      ⟨-diskCircleHalfAngle radius, by
        constructor
        · exact le_rfl
        · dsimp [normalizedArcPeriod]
          linarith [diskCircleHalfAngle_pos radius_lt_two]⟩ := by
  apply Subtype.ext
  rfl

theorem normalizedArcClosureIccHomeomorph_rightEndpoint
    (radius : ℝ) (radius_lt_two : radius < 2) :
    normalizedArcClosureIccHomeomorph radius radius_lt_two
        (normalizedArcRightEndpointAngle radius radius_lt_two) =
      ⟨-diskCircleHalfAngle radius + normalizedArcPeriod radius, by
        exact Set.right_mem_Icc.mpr (by
          dsimp [normalizedArcPeriod]
          linarith [diskCircleHalfAngle_pos radius_lt_two])⟩ := by
  apply Subtype.ext
  rw [normalizedArcClosureIccHomeomorph_apply]
  change diskCircleHalfAngle radius =
    -diskCircleHalfAngle radius + normalizedArcPeriod radius
  dsimp [normalizedArcPeriod]
  ring

namespace JordanInsideRiemannData

noncomputable def normalizedInverseArcLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    AddCircle (normalizedArcPeriod radius) → closure (complexJordanInside domains) := by
  letI : Fact (0 < normalizedArcPeriod radius) :=
    ⟨by dsimp [normalizedArcPeriod]; linarith [diskCircleHalfAngle_pos radius_lt_two]⟩
  let intervalMap : Set.Icc (-diskCircleHalfAngle radius)
      (-diskCircleHalfAngle radius + normalizedArcPeriod radius) →
      closure (complexJordanInside domains) := fun point ↦
    data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm point)
  let quotientMap : Quot (AddCircle.EndpointIdent (normalizedArcPeriod radius)
      (-diskCircleHalfAngle radius)) → closure (complexJordanInside domains) :=
    Quot.lift intervalMap (by
      rintro _ _ ⟨_⟩
      change data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
          ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm
            ⟨-diskCircleHalfAngle radius, _⟩) =
        data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
          ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm
            ⟨-diskCircleHalfAngle radius + normalizedArcPeriod radius, _⟩)
      rw [show (normalizedArcClosureIccHomeomorph radius radius_lt_two).symm
          ⟨-diskCircleHalfAngle radius, _⟩ =
          normalizedArcLeftEndpointAngle radius radius_lt_two by
        apply Subtype.ext
        rw [normalizedArcClosureIccHomeomorph_symm_apply]
        rfl]
      rw [show (normalizedArcClosureIccHomeomorph radius radius_lt_two).symm
          ⟨-diskCircleHalfAngle radius + normalizedArcPeriod radius, _⟩ =
          normalizedArcRightEndpointAngle radius radius_lt_two by
        apply Subtype.ext
        rw [normalizedArcClosureIccHomeomorph_symm_apply]
        change -diskCircleHalfAngle radius + normalizedArcPeriod radius =
          diskCircleHalfAngle radius
        dsimp [normalizedArcPeriod]
        ring]
      simpa [normalizedInverseArcLeftEndpoint,
        normalizedInverseArcRightEndpoint] using endpoints_eq)
  exact quotientMap ∘
    AddCircle.homeoIccQuot (normalizedArcPeriod radius) (-diskCircleHalfAngle radius)

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcLoopMap_continuous
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Continuous (data.normalizedInverseArcLoopMap center center_norm radius radius_pos
      radius_lt_two endpoints_eq) := by
  letI : Fact (0 < normalizedArcPeriod radius) :=
    ⟨by dsimp [normalizedArcPeriod]; linarith [diskCircleHalfAngle_pos radius_lt_two]⟩
  rw [normalizedInverseArcLoopMap]
  apply Continuous.comp
  · apply continuous_quot_lift
    exact (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
      energy_lt_top).comp
      (normalizedArcClosureIccHomeomorph radius radius_lt_two).symm.continuous
  · exact (AddCircle.homeoIccQuot (normalizedArcPeriod radius)
      (-diskCircleHalfAngle radius)).continuous

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcLoopMap_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Function.Injective (data.normalizedInverseArcLoopMap center center_norm radius radius_pos
      radius_lt_two endpoints_eq) := by
  letI : Fact (0 < normalizedArcPeriod radius) :=
    ⟨by dsimp [normalizedArcPeriod]; linarith [diskCircleHalfAngle_pos radius_lt_two]⟩
  intro left right loop_eq
  rw [normalizedInverseArcLoopMap] at loop_eq
  simp only [Function.comp_apply] at loop_eq
  apply (AddCircle.homeoIccQuot (normalizedArcPeriod radius)
    (-diskCircleHalfAngle radius)).injective
  generalize left_eq : AddCircle.homeoIccQuot (normalizedArcPeriod radius)
    (-diskCircleHalfAngle radius) left = leftQuot at loop_eq ⊢
  generalize right_eq : AddCircle.homeoIccQuot (normalizedArcPeriod radius)
    (-diskCircleHalfAngle radius) right = rightQuot at loop_eq ⊢
  induction leftQuot using Quot.inductionOn with
  | _ leftPoint =>
      induction rightQuot using Quot.inductionOn with
      | _ rightPoint =>
          change data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
              ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm leftPoint) =
            data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
              ((normalizedArcClosureIccHomeomorph radius radius_lt_two).symm rightPoint) at loop_eq
          rcases data.normalizedInverseArcExtension_eq_cases center_norm radius_pos radius_lt_two
            energy_lt_top loop_eq with points_eq | endpoints | endpoints
          · have interval_points_eq : leftPoint = rightPoint :=
              (normalizedArcClosureIccHomeomorph radius radius_lt_two).symm.injective points_eq
            rw [interval_points_eq]
          · have leftPoint_eq : leftPoint =
                ⟨-diskCircleHalfAngle radius, by
                  constructor
                  · exact le_rfl
                  · dsimp [normalizedArcPeriod]
                    linarith [diskCircleHalfAngle_pos radius_lt_two]⟩ := by
              rw [← normalizedArcClosureIccHomeomorph_leftEndpoint radius radius_lt_two]
              exact congrArg (normalizedArcClosureIccHomeomorph radius radius_lt_two) endpoints.1
            have rightPoint_eq : rightPoint =
                ⟨-diskCircleHalfAngle radius + normalizedArcPeriod radius, by
                  exact Set.right_mem_Icc.mpr (by
                    dsimp [normalizedArcPeriod]
                    linarith [diskCircleHalfAngle_pos radius_lt_two])⟩ := by
              rw [← normalizedArcClosureIccHomeomorph_rightEndpoint radius radius_lt_two]
              exact congrArg (normalizedArcClosureIccHomeomorph radius radius_lt_two) endpoints.2
            rw [leftPoint_eq, rightPoint_eq]
            exact Quot.sound AddCircle.EndpointIdent.mk
          · have leftPoint_eq : leftPoint =
                ⟨-diskCircleHalfAngle radius + normalizedArcPeriod radius, by
                  exact Set.right_mem_Icc.mpr (by
                    dsimp [normalizedArcPeriod]
                    linarith [diskCircleHalfAngle_pos radius_lt_two])⟩ := by
              rw [← normalizedArcClosureIccHomeomorph_rightEndpoint radius radius_lt_two]
              exact congrArg (normalizedArcClosureIccHomeomorph radius radius_lt_two) endpoints.1
            have rightPoint_eq : rightPoint =
                ⟨-diskCircleHalfAngle radius, by
                  constructor
                  · exact le_rfl
                  · dsimp [normalizedArcPeriod]
                    linarith [diskCircleHalfAngle_pos radius_lt_two]⟩ := by
              rw [← normalizedArcClosureIccHomeomorph_leftEndpoint radius radius_lt_two]
              exact congrArg (normalizedArcClosureIccHomeomorph radius radius_lt_two) endpoints.2
            rw [leftPoint_eq, rightPoint_eq]
            exact (Quot.sound AddCircle.EndpointIdent.mk).symm

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcLoopMap_isClosedEmbedding
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Topology.IsClosedEmbedding
      (data.normalizedInverseArcLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq) := by
  letI : Fact (0 < normalizedArcPeriod radius) :=
    ⟨by dsimp [normalizedArcPeriod]; linarith [diskCircleHalfAngle_pos radius_lt_two]⟩
  apply (data.normalizedInverseArcLoopMap_continuous center_norm radius_pos radius_lt_two
    energy_lt_top endpoints_eq).isClosedEmbedding
  exact data.normalizedInverseArcLoopMap_injective center_norm radius_pos radius_lt_two
    energy_lt_top endpoints_eq

end JordanInsideRiemannData

end Submission
