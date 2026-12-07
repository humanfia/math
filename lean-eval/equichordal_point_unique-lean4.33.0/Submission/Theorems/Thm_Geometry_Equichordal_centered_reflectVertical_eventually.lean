import Submission.P2M.Sol_f32aae90aff547a3b94f0796c65dea60
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centered_reflectVertical_eventually (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (hcenter : E.center = 0)
    (T : frontier cfg.K ≃ₜ frontier cfg.K)
    (hT : ∀ q : frontier cfg.K, (T q).1 = tdynFormula cfg.b q.1)
    (hbackward : ∀ q : frontier cfg.K, q.1 ≠ E.left →
      Tendsto (fun n : ℕ => ((T.symm^[n]) q).1) atTop (𝓝 E.right)) :
    ∀ᶠ q in 𝓝[frontier cfg.K] E.right, reflectVertical q ∈ frontier cfg.K := by
  first
    | (revert cfg E hcenter T hT hbackward; exact @_root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution)
    | (revert cfg E hcenter T hT hbackward; exact no_implicit_lambda% _root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution)
    | (revert cfg E hcenter T hT hbackward; exact _root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution)
    | (apply _root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution <;> assumption)
    | exact _root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution
    | (intros; apply _root_.P2M_Sol_f32aae90aff547a3b94f0796c65dea60.solution <;> assumption)
