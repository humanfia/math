import Submission.P2M.Sol_3c39c0edf6ab4e368012efa03106de3f
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_reflected_separation (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
      ∀ u v : List Bool, ∀ z t : ℂ,
        semiProjectivePoint (cfg.b : ℂ)
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) u z).1
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) u z).2 =
        -semiProjectivePoint (cfg.b : ℂ)
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) v t).1
          (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) v t).2 →
        δ ≤ max ‖z‖ ‖t‖ := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution)
    | (revert cfg D; exact _root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution)
    | (apply _root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution <;> assumption)
    | exact _root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution
    | (intros; apply _root_.P2M_Sol_3c39c0edf6ab4e368012efa03106de3f.solution <;> assumption)
