import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal
open Metric Set

structure EndpointStrongPlaques (cfg : GeneralizedConfig)
    (E : AxisEndpointData cfg) where
  stableData : FixedLineHornData
  stableRetraction : HornRetraction stableData
  unstableData : FixedLineHornData
  unstableRetraction : HornRetraction unstableData
  leftCoordinate : ℂ
  rightCoordinate : ℂ
  leftCoordinate_eq : complexifyPoint E.left = (leftCoordinate,0)
  rightCoordinate_eq : complexifyPoint E.right = (rightCoordinate,0)
  leftCoordinate_real : leftCoordinate.im = 0
  rightCoordinate_real : rightCoordinate.im = 0
  leftCoordinate_inner : leftCoordinate.re ∈ stableData.inner
  rightCoordinate_inner : rightCoordinate.re ∈ unstableData.inner
  left_in_horn : complexifyPoint E.left ∈ stableRetraction.horn
  right_in_horn : complexifyPoint E.right ∈ unstableRetraction.horn
  stable_real_equation : ∀ p ∈ frontier cfg.K,
    complexifyPoint p ∈ stableRetraction.horn →
      stableData.T (complexifyPoint p) =
        complexifyPoint (tdynFormula cfg.b p)
  unstable_real_equation : ∀ p ∈ frontier cfg.K,
    complexifyPoint p ∈ unstableRetraction.horn →
      unstableData.T (complexifyPoint p) =
        complexifyPoint
          (endpointFlip (axisPoint cfg.b)
            (endpointFlip (axisPoint (-cfg.b)) p))
  stableBoundaryGerm : StrongBoundaryGermAt stableData stableRetraction
    (frontier cfg.K) E.left leftCoordinate
  unstableBoundaryGerm : StrongBoundaryGermAt unstableData unstableRetraction
    (frontier cfg.K) E.right rightCoordinate


end Geometry.Equichordal
