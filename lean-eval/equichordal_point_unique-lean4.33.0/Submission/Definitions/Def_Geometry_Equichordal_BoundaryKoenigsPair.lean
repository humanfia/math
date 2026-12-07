import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal Metric Set

/-- Normalized stable and unstable holomorphic parameters of a real invariant boundary. -/
structure BoundaryKoenigsPair (C : Set Plane) (b : ℝ) where
  μ : ℝ
  μ_eq : μ = (1 - 2 * b) / (1 + 2 * b)
  μ_mem : μ ∈ Ioo 0 1
  ε : ℝ
  ε_pos : 0 < ε
  Φs : ℂ → AffinePoint
  Φu : ℂ → AffinePoint
  Φs_analytic : AnalyticOnNhd ℂ Φs (ball 0 ε)
  Φu_analytic : AnalyticOnNhd ℂ Φu (ball 0 ε)
  Φs_center : Φs 0 = complexifyPoint (axisPoint (-1 / 2))
  Φu_center : Φu 0 = complexifyPoint (axisPoint (1 / 2))
  Φs_normalized_jet : deriv (fun z => (Φs z).2 / ((Φs z).1 - (b : ℂ))) 0 = 1
  Φu_from_Φs : ∀ z ∈ ball (0 : ℂ) ε, Φu z = -Φs (-z)
  Φs_injective : InjOn Φs (ball 0 ε)
  Φu_injective : InjOn Φu (ball 0 ε)
  Φs_real_boundary : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ε →
    ∃ p ∈ C, Φs (t : ℂ) = complexifyPoint p
  Φu_real_boundary : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ε →
    ∃ p ∈ C, Φu (t : ℂ) = complexifyPoint p
  Φs_maps_source : MapsTo Φs (ball 0 ε) (complexEndpointFlipDomain (axisPoint b))
  Φu_maps_target : MapsTo Φu (ball 0 ε) (complexEndpointFlipDomain (-axisPoint b))
  Φu_scaled_maps_source : MapsTo (fun z => Φu ((μ : ℂ) * z))
    (ball 0 ε) (complexEndpointFlipDomain (axisPoint b))
  stable_equation : ∀ z ∈ ball (0 : ℂ) ε,
    complexCenteredEndpointMap (axisPoint b) (Φs z) = Φs ((μ : ℂ) * z)
  unstable_equation : ∀ z ∈ ball (0 : ℂ) ε,
    complexCenteredEndpointMap (axisPoint b) (Φu ((μ : ℂ) * z)) = Φu z

end Geometry.Equichordal
