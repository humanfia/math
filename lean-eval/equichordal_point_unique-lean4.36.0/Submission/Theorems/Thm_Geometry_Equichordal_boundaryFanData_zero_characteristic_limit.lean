import Submission.P2M.Sol_692ac4ad160e43c3a86f163eee17a3e7
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.UniformSpace.UniformConvergence

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_zero_characteristic_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < C ∧
      (∀ w : List Bool, AnalyticOnNhd ℂ (Ψ w) (ball 0 r) ∧
        ∀ z : ℂ, ‖z‖ < r →
          ‖(Ψ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
            C * fanWordCharacteristic cfg.b w * ‖z‖ ^ 2 ∧
          ‖(Ψ w z).2‖ ≤ C * fanWordCharacteristic cfg.b w * ‖z‖) ∧
      ∀ w : ℕ → List Bool,
        Tendsto (fun n => fanWordCharacteristic cfg.b (w n)) atTop (𝓝 0) →
        TendstoUniformlyOn
          (fun n z => Ψ (w n) z - (fanHalfCenter (fanWordIndex 0 (w n)), 0))
          (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
        TendstoUniformlyOn
          (fun n z => semiProjectivePoint (cfg.b : ℂ) (Ψ (w n) z).1 (Ψ (w n) z).2 -
            (fanHalfCenter (fanWordIndex 0 (w n)), 0))
          (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution)
    | (apply _root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution <;> assumption)
    | exact _root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution
    | (intros; apply _root_.P2M_Sol_692ac4ad160e43c3a86f163eee17a3e7.solution <;> assumption)
