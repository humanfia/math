import Submission.P2M.Sol_a0a7be16f7d84334b2a1ddde5c383000
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_principal_gap_comparison (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hφd : HasDerivAt φ (0, 1) 0)
    (R : ℝ) (hR : 0 < R) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let Ψ := fanWordCurve (b : ℂ) μ φ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ w : ℕ → List Bool, (∀ n, fanWordIndex 0 (w n) = 0) →
        (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
          ‖Ψ (List.replicate n false ++ w n) z -
            Ψ (List.replicate n false) ((fanWordCharacteristic b (w n) : ℂ) * z)‖ ≤
              C * ((1 + μ) / 2) ^ n * ‖z‖ ^ 2) ∧
        TendstoUniformlyOn
          (fun n z => Ψ (List.replicate n false ++ w n) z -
            Ψ (List.replicate n false) ((fanWordCharacteristic b (w n) : ℂ) * z))
          (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  first
    | (revert b hb hb1 φ hφ hφ0 hφd R hR; exact @_root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution)
    | (revert b hb hb1 φ hφ hφ0 hφd R hR; exact no_implicit_lambda% _root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution)
    | (revert b hb hb1 φ hφ hφ0 hφd R hR; exact _root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution)
    | (apply _root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution <;> assumption)
    | exact _root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution
    | (intros; apply _root_.P2M_Sol_a0a7be16f7d84334b2a1ddde5c383000.solution <;> assumption)
