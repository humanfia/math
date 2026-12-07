import Submission.P2M.Sol_5de1ce88cbe34174885e12d168c0d171
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_boundary_global_analytic_dynamics (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    ∃ T : frontier cfg.K ≃ₜ frontier cfg.K,
      (∀ z, (T z).1 = tdynFormula cfg.b z.1) ∧
      (∀ z, T z = z ↔ z.1 = E.left ∨ z.1 = E.right) ∧
      (∀ z, z.1 ≠ E.right →
        Tendsto (fun n : ℕ ↦ ((T^[n]) z).1) atTop (𝓝 E.left)) ∧
      (∀ z, z.1 ≠ E.left →
        Tendsto (fun n : ℕ ↦ ((T.symm^[n]) z).1) atTop (𝓝 E.right)) ∧
      (∀ z : frontier cfg.K,
        ∃ A : BoundaryAnalyticChart (frontier cfg.K), A.center = z) := by
  first
    | (revert cfg E; exact @_root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution)
    | (revert cfg E; exact no_implicit_lambda% _root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution)
    | (revert cfg E; exact _root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution)
    | (apply _root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution <;> assumption)
    | exact _root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution
    | (intros; apply _root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution <;> assumption)
