import Submission.P2M.Sol_19fcd1103b494720a925ffceaf1376df
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Data.Set.Card

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_projective_finite_fiber (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < D.r) :
    let S : Set (CartesianProjectiveHistory (cfg.b : ℂ) n) :=
      {p | p.val (Fin.last n) = affineToCP2 (D.B.Φs ((D.B.μ : ℂ) ^ n * z))}
    (∃ e : (Fin n → Bool) ≃ S, ∀ w i,
      (e w).val.val i = affineToCP2
        (fanHistory (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w z i)) ∧
    S.Finite ∧ S.ncard = 2 ^ n := by
  first
    | (revert cfg D n z hz; exact @_root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution)
    | (revert cfg D n z hz; exact no_implicit_lambda% _root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution)
    | (revert cfg D n z hz; exact _root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution)
    | (apply _root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution <;> assumption)
    | exact _root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution
    | (intros; apply _root_.P2M_Sol_19fcd1103b494720a925ffceaf1376df.solution <;> assumption)
