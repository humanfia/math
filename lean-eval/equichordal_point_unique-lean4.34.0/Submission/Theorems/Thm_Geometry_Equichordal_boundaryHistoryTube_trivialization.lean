import Submission.P2M.Sol_7461b5aa434440e2a1840c83ab5834c3
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryTubes
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryHistoryTube_trivialization (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    (∃ e : ((Fin n → Bool) × ball (0 : ℂ) D.r) ≃ₜ BoundaryHistoryTube D n,
      (∀ w z, boundaryHistoryTubeParameter D n (e (w, z)) = z) ∧
      ∀ w z i, anchoredHistoryPhase (e (w, z)).val i =
        affineToCP2 (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z.val i)) ∧
      IsProperMap (boundaryHistoryTubeParameter D n) ∧
      IsCoveringMap (boundaryHistoryTubeParameter D n) := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution)
    | (apply _root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution <;> assumption)
    | exact _root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution
    | (intros; apply _root_.P2M_Sol_7461b5aa434440e2a1840c83ab5834c3.solution <;> assumption)
