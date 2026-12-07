import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig

open LeanEval.Geometry.Equichordal
open Metric Set

namespace Geometry.Equichordal

/-- The two axial boundary endpoints of a normalized two-center configuration,
with the candidate normal multipliers and their strict bounds. -/
structure AxisEndpointData (cfg : GeneralizedConfig) where
  center : ℝ
  left : Plane
  right : Plane
  left_eq : left = axisPoint (center - 1/2)
  right_eq : right = axisPoint (center + 1/2)
  center_bound : |center| < 1/2 - cfg.b
  frontier_axis : frontier cfg.K ∩ {p | p 1 = 0} = {left, right}
  left_in_dynDomain : left ∈ dynDomain cfg.b
  right_in_dynDomain : right ∈ dynDomain cfg.b
  leftNormalMultiplier : ℝ
  rightNormalMultiplier : ℝ
  leftMultiplier_eq : leftNormalMultiplier =
    ((1/2-cfg.b)^2-center^2) / ((1/2+cfg.b)^2-center^2)
  rightMultiplier_eq : rightNormalMultiplier = leftNormalMultiplier⁻¹
  leftMultiplier_contracts : leftNormalMultiplier ∈ Set.Ioo 0 1
  rightMultiplier_expands : 1 < rightNormalMultiplier

end Geometry.Equichordal
