import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal
open Topology Filter Metric Set

/-- The centered unit-chord boundary map, with its two fixed points and both orbit limits. -/
structure CenteredBoundaryOrbitData (cfg : GeneralizedConfig) where
  U : frontier cfg.K ≃ₜ frontier cfg.K
  forward_formula : ∀ p : frontier cfg.K,
    (U p : Plane) = centeredEndpointMap (axisPoint cfg.b) p
  inverse_formula : ∀ p : frontier cfg.K,
    (U.symm p : Plane) = endpointFlip (axisPoint cfg.b) (-(p : Plane))
  square_formula : ∀ p : frontier cfg.K,
    (U (U p) : Plane) = tdynFormula cfg.b p
  left_mem : axisPoint (-1/2) ∈ frontier cfg.K
  right_mem : axisPoint (1/2) ∈ frontier cfg.K
  fixed_iff : ∀ p : frontier cfg.K, U p = p ↔
    (p : Plane) = axisPoint (-1/2) ∨ (p : Plane) = axisPoint (1/2)
  forward_limit : ∀ p : frontier cfg.K, (p : Plane) ≠ axisPoint (1/2) →
    Tendsto (fun n : ℕ ↦ ((U^[n]) p : Plane)) atTop (𝓝 (axisPoint (-1/2)))
  backward_limit : ∀ p : frontier cfg.K, (p : Plane) ≠ axisPoint (-1/2) →
    Tendsto (fun n : ℕ ↦ ((U.symm^[n]) p : Plane)) atTop (𝓝 (axisPoint (1/2)))

end Geometry.Equichordal
