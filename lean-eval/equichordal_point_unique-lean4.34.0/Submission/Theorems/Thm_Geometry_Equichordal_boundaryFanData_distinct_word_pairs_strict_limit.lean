import Submission.P2M.Sol_5d902e5d862d4c5b8a9d10b8850f181c
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Topology.MetricSpace.UniformConvergence

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_distinct_word_pairs_strict_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (r : ℝ) (hr : 0 < r) (hrD : r < D.r)
    (K : ℕ) (u v : ℕ → List Bool)
    (hu : ∀ n, (fanWordActiveTrace (u n)).length ≤ K)
    (hv : ∀ n, (fanWordActiveTrace (v n)).length ≤ K)
    (hinj : Function.Injective (fun n => (fanWordCore (u n), fanWordCore (v n)))) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ (σ : ℕ → ℕ) (u₀ v₀ : List Bool) (cu cv : ℝ),
      StrictMono σ ∧ cu ∈ fanCharacteristicSet cfg.b ∧ cv ∈ fanCharacteristicSet cfg.b ∧
      0 < cu ∧ cu ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧
      0 < cu * cv ∧ cu * cv ≤ ν ∧
      TendstoUniformlyOn (fun n z => Ψ (u (σ n)) z)
        (fun z => Ψ u₀ ((cu : ℂ) * z)) atTop (closedBall (0 : ℂ) r) ∧
      TendstoUniformlyOn (fun n z => Ψ (v (σ n)) z)
        (fun z => Ψ v₀ ((cv : ℂ) * z)) atTop (closedBall (0 : ℂ) r) := by
  first
    | (revert cfg D r hr hrD K u v hu hv hinj; exact @_root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution)
    | (revert cfg D r hr hrD K u v hu hv hinj; exact no_implicit_lambda% _root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution)
    | (revert cfg D r hr hrD K u v hu hv hinj; exact _root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution)
    | (apply _root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution <;> assumption)
    | exact _root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution
    | (intros; apply _root_.P2M_Sol_5d902e5d862d4c5b8a9d10b8850f181c.solution <;> assumption)
