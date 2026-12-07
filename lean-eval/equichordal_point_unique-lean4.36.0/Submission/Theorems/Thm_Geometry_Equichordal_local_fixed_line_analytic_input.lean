import Submission.P2M.Sol_88ae5afb7e70479f9c51ab354c3f59a7
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Topology Filter Metric Set


set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.local_fixed_line_analytic_input
    (T : AffinePoint → AffinePoint) (x₀ ρ : ℝ) (hρ : 0 < ρ)
    (hT : AnalyticAt ℂ T ((x₀ : ℂ), 0))
    (hfix : ∀ᶠ (x : ℝ) in nhds x₀,
      T ((x : ℂ), 0) = ((x : ℂ), 0))
    (hreflect : ∀ z, T (z.1, -z.2) = ((T z).1, -(T z).2))
    (hnormal : ‖fderiv ℂ T ((x₀ : ℂ), 0) (0, 1)‖ < 1) :
    ∃ D : FixedLineAnalyticInput, D.T = T ∧ D.inner = {x₀} ∧
      D.tube ⊆ realifyPoint ⁻¹' Metric.ball (axisPoint x₀) ρ := by
  first
    | (revert T x₀ ρ hρ hT hfix hreflect hnormal; exact @_root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution)
    | (revert T x₀ ρ hρ hT hfix hreflect hnormal; exact no_implicit_lambda% _root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution)
    | (revert T x₀ ρ hρ hT hfix hreflect hnormal; exact _root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution)
    | (apply _root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution <;> assumption)
    | exact _root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution
    | (intros; apply _root_.P2M_Sol_88ae5afb7e70479f9c51ab354c3f59a7.solution <;> assumption)
