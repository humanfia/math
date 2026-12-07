import Submission.P2M.Sol_2410c453da85454d970df08c291c16a4
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Mathlib.Data.Set.Card

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_rescaled_parameter_fiber (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < D.r) :
    let S : Set (BoundaryAnchoredHistory D n) :=
      {x | (anchoredHistoryParameter x).val = (D.B.μ : ℂ) ^ n * z}
    (∃ e : (Fin n → Bool) ≃ S, ∀ w i,
      anchoredHistoryPhase (e w).val i = affineToCP2
        (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z i)) ∧
      S.Finite ∧ S.ncard = 2 ^ n := by
  first
    | (revert cfg D n z hz; exact @_root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution)
    | (revert cfg D n z hz; exact no_implicit_lambda% _root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution)
    | (revert cfg D n z hz; exact _root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution)
    | (apply _root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution <;> assumption)
    | exact _root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution
    | (intros; apply _root_.P2M_Sol_2410c453da85454d970df08c291c16a4.solution <;> assumption)
