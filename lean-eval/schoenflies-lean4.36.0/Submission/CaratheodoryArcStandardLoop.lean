import Submission.CaratheodoryArcLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

theorem normalizedArcPeriod_ne_zero {radius : ℝ} (radius_lt_two : radius < 2) :
    normalizedArcPeriod radius ≠ 0 := by
  exact ne_of_gt (by
    dsimp [normalizedArcPeriod]
    linarith [diskCircleHalfAngle_pos radius_lt_two])

namespace JordanInsideRiemannData

noncomputable def normalizedInverseArcStandardLoopMap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Circle → closure (complexJordanInside domains) :=
  data.normalizedInverseArcLoopMap center center_norm radius radius_pos radius_lt_two endpoints_eq ∘
    (AddCircle.homeomorphCircle (normalizedArcPeriod_ne_zero radius_lt_two)).symm

theorem normalizedInverseArcStandardLoopMap_isClosedEmbedding
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Topology.IsClosedEmbedding
      (data.normalizedInverseArcStandardLoopMap center center_norm radius radius_pos radius_lt_two
        endpoints_eq) := by
  exact (data.normalizedInverseArcLoopMap_isClosedEmbedding center_norm radius_pos radius_lt_two
    energy_lt_top endpoints_eq).comp
      (AddCircle.homeomorphCircle (normalizedArcPeriod_ne_zero radius_lt_two)).symm.isClosedEmbedding

end JordanInsideRiemannData

end Submission
