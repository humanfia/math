import Submission.P2M.Sol_3f9d1132e452498981afd164b53fa07a
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_boundary_dynamics (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    ∃ T : frontier cfg.K ≃ₜ frontier cfg.K,
      (∀ X : frontier cfg.K, (T X : Plane) = tdynFormula cfg.b X) ∧
      ∀ X : frontier cfg.K,
        T X = X ↔ (X : Plane) = E.left ∨ (X : Plane) = E.right := by
  first
    | (revert cfg E; exact @_root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution)
    | (revert cfg E; exact no_implicit_lambda% _root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution)
    | (revert cfg E; exact _root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution)
    | (apply _root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution <;> assumption)
    | exact _root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution
    | (intros; apply _root_.P2M_Sol_3f9d1132e452498981afd164b53fa07a.solution <;> assumption)
