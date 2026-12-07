import Submission.P2M.Sol_80465fbd112e4b39ba7278fe8d920d29
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Topology.Sequences
import Mathlib.Data.Set.Countable

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_uncountable_endpoint_limit_fiber (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ {I : Type*} (S : Set I), ¬ S.Countable → ∀ (N : ℕ)
        (u v : I → ℕ → List Bool) (p : I → ℕ → ℂ × ℂ) (q : I → ℂ × ℂ),
        (∀ z ∈ S, ∀ n, ‖(p z n).1‖ ≤ r ∧ ‖(p z n).2‖ ≤ r) →
        (∀ z ∈ S, Tendsto (p z) atTop (𝓝 (q z))) →
        (∀ z ∈ S, ∀ n, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
          H.val 0 = affineToCP2 (-boundaryFanPhase D (u z n) (p z n).1) ∧
          H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D (v z n) (p z n).2)) →
        ∃ (u₀ v₀ : List Bool) (cu cv : ℝ),
          cu ∈ fanCharacteristicSet cfg.b ∧ cv ∈ fanCharacteristicSet cfg.b ∧
          0 < cu ∧ cu ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧
          ¬ {z ∈ S | ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D u₀ ((cu : ℂ) * (q z).1)) ∧
            H.val (Fin.last N) =
              affineToCP2 (boundaryFanPhase D v₀ ((cv : ℂ) * (q z).2))}.Countable := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_80465fbd112e4b39ba7278fe8d920d29.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_80465fbd112e4b39ba7278fe8d920d29.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_80465fbd112e4b39ba7278fe8d920d29.solution)
    | (apply _root_.P2M_Sol_80465fbd112e4b39ba7278fe8d920d29.solution <;> assumption)
    | exact _root_.P2M_Sol_80465fbd112e4b39ba7278fe8d920d29.solution
    | (intros; apply _root_.P2M_Sol_80465fbd112e4b39ba7278fe8d920d29.solution <;> assumption)
