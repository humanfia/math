import Submission.P2M.Sol_084fb110adfe49788985a9bd98df9847
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.invariant_boundary_germ_holomorphic_graph
    {C : Set Plane} {a μ : ℝ}
    (R : RegularBoundaryGermAt C (axisPoint a)) (hp : axisPoint a ∈ C)
    {U : Plane → Plane} {T : AffinePoint → AffinePoint} {D : Set AffinePoint}
    (hD : D ∈ 𝓝 (complexifyPoint (axisPoint a)))
    (hT : AnalyticAt ℂ T (complexifyPoint (axisPoint a)))
    (hU : ContinuousAt U (axisPoint a)) (hfix : U (axisPoint a) = axisPoint a)
    (hmap : MapsTo U C C)
    (hcompat : ∀ p ∈ C, T (complexifyPoint p) = complexifyPoint (U p))
    (hder : ∀ v : AffinePoint,
      (fderiv ℂ T (complexifyPoint (axisPoint a)) v).2 = (μ : ℂ) * v.2) :
    ∃ r > 0, ∃ f g : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball 0 r) ∧ f 0 = (a : ℂ) ∧
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 = (μ : ℂ) ∧
      (∀ z ∈ ball (0 : ℂ) r, (f z, z) ∈ D) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r →
        (f t, (t : ℂ)) ∈ complexifyPoint '' C) ∧
      (∀ᶠ t : ℝ in 𝓝 0, (g (t : ℂ)).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) r, T (f z, z) = (f (g z), g z)) := by
  first
    | (revert C a μ R hp U T D hD hT hU hfix hmap hcompat hder; exact @_root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution)
    | (revert C a μ R hp U T D hD hT hU hfix hmap hcompat hder; exact no_implicit_lambda% _root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution)
    | (revert C a μ R hp U T D hD hT hU hfix hmap hcompat hder; exact _root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution)
    | (apply _root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution <;> assumption)
    | exact _root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution
    | (intros; apply _root_.P2M_Sol_084fb110adfe49788985a9bd98df9847.solution <;> assumption)
