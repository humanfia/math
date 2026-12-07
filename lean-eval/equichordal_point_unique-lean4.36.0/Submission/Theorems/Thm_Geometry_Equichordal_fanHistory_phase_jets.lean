import Submission.P2M.Sol_0ade0a90a40d45609b2781744f172fd8
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Basic

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanHistory_phase_jets (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hφd : HasDerivAt φ (0, 1) 0)
    (n : ℕ) (w : Fin n → Bool) (j : Fin (n + 1)) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let u := (List.ofFn w).drop j.val
    let a := fanHalfCenter (fanWordIndex 0 u)
    let v := (a - (b : ℂ)) * ((μ : ℂ) ^ j.val * (fanWordCharacteristic b u : ℂ))
    fanHistory (b : ℂ) μ φ w 0 j = (a, 0) ∧
      HasDerivAt (fun z ↦ fanHistory (b : ℂ) μ φ w z j) (0, v) 0 ∧ v ≠ 0 := by
  first
    | (revert b hb hb1 φ hφ hφ0 hφd n w j; exact @_root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution)
    | (revert b hb hb1 φ hφ hφ0 hφd n w j; exact no_implicit_lambda% _root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution)
    | (revert b hb hb1 φ hφ hφ0 hφd n w j; exact _root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution)
    | (apply _root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution <;> assumption)
    | exact _root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution
    | (intros; apply _root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution <;> assumption)
