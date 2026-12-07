import Submission.P2M.Sol_c66d020e4f68442aa7ce5b9f739c9673
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_outer_word_comparison (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (u : List Bool)
    (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r L : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < L ∧
      ∀ v : List Bool, fanWordIndex 0 v = 0 →
      ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ z ∈ ball (0 : ℂ) r,
        ‖Ψ (u ++ v) z - Ψ u ((c : ℂ) * z)‖ ≤
          L * ‖Ψ v ((D.B.μ : ℂ) ^ u.length * z) -
            ψ ((c : ℂ) * ((D.B.μ : ℂ) ^ u.length * z))‖ := by
  first
    | (revert cfg D u R hR; exact @_root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution)
    | (revert cfg D u R hR; exact no_implicit_lambda% _root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution)
    | (revert cfg D u R hR; exact _root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution)
    | (apply _root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution <;> assumption)
    | exact _root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution
    | (intros; apply _root_.P2M_Sol_c66d020e4f68442aa7ce5b9f739c9673.solution <;> assumption)
