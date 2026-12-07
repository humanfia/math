import Submission.P2M.Sol_65ebd1604ad34424b6e960294e6781f5
import Submission.Definitions.Def_Geometry_Equichordal_HolomorphicEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Mathlib.Topology.Sequences

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_converging_endpoint_family_strict_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (R : ℝ) (hR : 0 < R) :
    let ν := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
      ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ {I : Type*} (S : Set I), S.Nonempty → ∀ (N : ℕ)
        (u v : ℕ → List Bool) (p : ℕ → I → ℂ × ℂ) (q : I → ℂ × ℂ),
        (∀ n, ∀ z ∈ S, ‖(p n z).1‖ ≤ r ∧ ‖(p n z).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto (fun n => p n z) atTop (𝓝 (q z))) →
        Function.Injective (fun n => (fanWordCore (u n), fanWordCore (v n))) →
        (∀ n, ∀ z ∈ S, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D (u n) (p n z).1) ∧
          H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v n) (p n z).2)) →
        ∃ (u₀ v₀ : List Bool) (cu cv : ℝ),
          cu ∈ fanCharacteristicSet cfg.b ∧ cv ∈ fanCharacteristicSet cfg.b ∧
          0 < cu ∧ cu ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧
          0 < cu * cv ∧ cu * cv ≤ ν ∧
          ∀ z ∈ S, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u₀ ((cu : ℂ) * (q z).1)) ∧
            H.val (Fin.last N) =
              affineToCP2 (boundaryFanPhase D v₀ ((cv : ℂ) * (q z).2)) := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_65ebd1604ad34424b6e960294e6781f5.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_65ebd1604ad34424b6e960294e6781f5.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_65ebd1604ad34424b6e960294e6781f5.solution)
    | (apply _root_.P2M_Sol_65ebd1604ad34424b6e960294e6781f5.solution <;> assumption)
    | exact _root_.P2M_Sol_65ebd1604ad34424b6e960294e6781f5.solution
    | (intros; apply _root_.P2M_Sol_65ebd1604ad34424b6e960294e6781f5.solution <;> assumption)
