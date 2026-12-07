import Submission.P2M.Sol_74bb0bc799074ea3b2f32bb1aae5a1b4
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_terminal_principal_invariance (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ (u v : List Bool), fanWordIndex 0 v = 0 →
        fanWordCharacteristic cfg.b v = 1 →
        ∀ z ∈ ball (0 : ℂ) r, Ψ (u ++ v) z = Ψ u z := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution)
    | (apply _root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution <;> assumption)
    | exact _root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution
    | (intros; apply _root_.P2M_Sol_74bb0bc799074ea3b2f32bb1aae5a1b4.solution <;> assumption)
