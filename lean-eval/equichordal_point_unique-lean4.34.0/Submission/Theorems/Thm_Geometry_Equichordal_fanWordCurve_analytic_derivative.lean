import Submission.P2M.Sol_c7a34a720e414c3998d6423ebc07bdf3
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Basic

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCurve_analytic_derivative (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hφd : HasDerivAt φ (0, 1) 0)
    (w : List Bool) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let ψ := fanWordCurve (b : ℂ) μ φ w
    AnalyticAt ℂ ψ 0 ∧
    ψ 0 = (fanHalfCenter (fanWordIndex 0 w), 0) ∧
    HasDerivAt ψ (0, (fanWordCharacteristic b w : ℂ)) 0 := by
  first
    | (revert b hb hb' φ hφ hφ0 hφd w; exact @_root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution)
    | (revert b hb hb' φ hφ hφ0 hφd w; exact no_implicit_lambda% _root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution)
    | (revert b hb hb' φ hφ hφ0 hφd w; exact _root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution)
    | (apply _root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution <;> assumption)
    | exact _root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution
    | (intros; apply _root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution <;> assumption)
