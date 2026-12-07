import Submission.P2M.Sol_fbc8b7d226524b91a3ae0b347d7ed91f
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Topology.MetricSpace.UniformConvergence

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_bounded_activity_word_type_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (r : ℝ) (hr : 0 < r) (hrD : r < D.r)
    (K : ℕ) (w : ℕ → List Bool) (hK : ∀ n, (fanWordActiveTrace (w n)).length ≤ K) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    ∃ (σ : ℕ → ℕ) (u : List Bool) (c : ℝ),
      StrictMono σ ∧ c ∈ fanCharacteristicSet cfg.b ∧ 0 < c ∧ c ≤ 1 ∧
      (c = 1 → ∀ n, fanWordCore (w (σ n)) = fanWordCore u) ∧
      TendstoUniformlyOn (fun n z => Ψ (w (σ n)) z)
        (fun z => Ψ u ((c : ℂ) * z)) atTop (closedBall (0 : ℂ) r) := by
  first
    | (revert cfg D r hr hrD K w hK; exact @_root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution)
    | (revert cfg D r hr hrD K w hK; exact no_implicit_lambda% _root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution)
    | (revert cfg D r hr hrD K w hK; exact _root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution)
    | (apply _root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution <;> assumption)
    | exact _root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution
    | (intros; apply _root_.P2M_Sol_fbc8b7d226524b91a3ae0b347d7ed91f.solution <;> assumption)
