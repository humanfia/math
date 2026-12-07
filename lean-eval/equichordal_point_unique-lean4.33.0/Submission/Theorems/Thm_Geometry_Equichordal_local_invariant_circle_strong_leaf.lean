import Submission.P2M.Sol_51e1a69c39264c0595dae7c145c15a04
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.local_invariant_circle_strong_leaf
    (T : AffinePoint → AffinePoint) (x₀ ρ : ℝ) (hρ : 0 < ρ)
    (C : Set Plane) (hclosed : IsClosed C) (hcircle : Nonempty (C ≃ₜ Circle))
    (hp : axisPoint x₀ ∈ C)
    (hT : AnalyticAt ℂ T ((x₀ : ℂ), 0))
    (hfix : ∀ᶠ x : ℝ in 𝓝 x₀, T ((x : ℂ), 0) = ((x : ℂ), 0))
    (hreflect : ∀ z, T (z.1, -z.2) = ((T z).1, -(T z).2))
    (hnormal : ‖fderiv ℂ T ((x₀ : ℂ), 0) (0, 1)‖ < 1)
    (hrealInvariant : ∀ q ∈ C, q ∈ Metric.ball (axisPoint x₀) ρ →
      ∃ q' ∈ C, T (complexifyPoint q) = complexifyPoint q')
    (haxisUnique : C ∩ Metric.ball (axisPoint x₀) ρ ∩ {q : Plane | q 1 = 0} =
      {axisPoint x₀}) :
    ∃ D : FixedLineHornData, D.T = T ∧ D.inner = {x₀} ∧
      D.tube ⊆ realifyPoint ⁻¹' Metric.ball (axisPoint x₀) ρ ∧
      ∃ R : HornRetraction D,
        StrongBoundaryGermAt D R C (axisPoint x₀) (x₀ : ℂ) := by
  first
    | (revert T x₀ ρ hρ C hclosed hcircle hp hT hfix hreflect hnormal hrealInvariant haxisUnique; exact @_root_.P2M_Sol_51e1a69c39264c0595dae7c145c15a04.solution)
    | (revert T x₀ ρ hρ C hclosed hcircle hp hT hfix hreflect hnormal hrealInvariant haxisUnique; exact no_implicit_lambda% _root_.P2M_Sol_51e1a69c39264c0595dae7c145c15a04.solution)
    | (revert T x₀ ρ hρ C hclosed hcircle hp hT hfix hreflect hnormal hrealInvariant haxisUnique; exact _root_.P2M_Sol_51e1a69c39264c0595dae7c145c15a04.solution)
    | (apply _root_.P2M_Sol_51e1a69c39264c0595dae7c145c15a04.solution <;> assumption)
    | exact _root_.P2M_Sol_51e1a69c39264c0595dae7c145c15a04.solution
    | (intros; apply _root_.P2M_Sol_51e1a69c39264c0595dae7c145c15a04.solution <;> assumption)
