import Submission.P2M.Sol_41722d1625d94c2696ecfe089383103b
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.UniformSpace.UniformConvergence

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_outer_principal_gap_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (u : List Bool)
    (R : ℝ) (hR : 0 < R) :
    let ψ := boundaryFanSeed D.B
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ ψ
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ 0 < C ∧
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
      ∀ w : ℕ → List Bool, (∀ n, fanWordIndex 0 (w n) = 0) →
        (∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r,
          ‖Ψ (u ++ List.replicate (N n) false ++ w n) z -
            Ψ u ((fanWordCharacteristic cfg.b (w n) : ℂ) * z)‖ ≤
              C * ((1 + D.B.μ) / 2) ^ (N n) * ‖z‖ ^ 2) ∧
        TendstoUniformlyOn
          (fun n z => Ψ (u ++ List.replicate (N n) false ++ w n) z -
            Ψ u ((fanWordCharacteristic cfg.b (w n) : ℂ) * z))
          (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
        ∀ c : ℝ, Tendsto (fun n => fanWordCharacteristic cfg.b (w n)) atTop (𝓝 c) →
          TendstoUniformlyOn
            (fun n z => Ψ (u ++ List.replicate (N n) false ++ w n) z)
            (fun z => Ψ u ((c : ℂ) * z)) atTop (ball (0 : ℂ) r) := by
  first
    | (revert cfg D u R hR; exact @_root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution)
    | (revert cfg D u R hR; exact no_implicit_lambda% _root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution)
    | (revert cfg D u R hR; exact _root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution)
    | (apply _root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution <;> assumption)
    | exact _root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution
    | (intros; apply _root_.P2M_Sol_41722d1625d94c2696ecfe089383103b.solution <;> assumption)
