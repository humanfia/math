import Submission.P2M.Sol_910f4e6b2fcb4cf5b14dad258df6a18b
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_left_boundary_eq_local_basin (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    ∀ᶠ q in 𝓝 E.left, q ∈ frontier cfg.K ↔
      Tendsto (fun n : ℕ => ((complexTdyn cfg.b)^[n]) (complexifyPoint q))
        atTop (𝓝 (complexifyPoint E.left)) := by
  first
    | (revert cfg E; exact @_root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution)
    | (revert cfg E; exact no_implicit_lambda% _root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution)
    | (revert cfg E; exact _root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution)
    | (apply _root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution <;> assumption)
    | exact _root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution
    | (intros; apply _root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution <;> assumption)
