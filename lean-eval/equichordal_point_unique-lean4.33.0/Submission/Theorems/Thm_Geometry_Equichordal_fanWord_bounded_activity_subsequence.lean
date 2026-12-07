import Submission.P2M.Sol_829f0b2934d84b61b499f050278398be
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Order.Filter.AtTopBot.Basic

open Geometry.Equichordal Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_bounded_activity_subsequence (K : ℕ) (w : ℕ → List Bool)
    (hK : ∀ n, (fanWordActiveTrace (w n)).length ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ (u : List Bool) (N : ℕ → ℕ),
          ∀ n, w (σ n) = u ++ List.replicate (N n) false) ∨
       (∃ (u : List Bool) (N : ℕ → ℕ) (v : ℕ → List Bool),
          Tendsto N atTop atTop ∧
          ∀ n, w (σ n) = u ++ List.replicate (N n) false ++ true :: v n ∧
            fanWordIndex 0 (true :: v n) = 0 ∧
            (fanWordActiveTrace (true :: v n)).length ≤ K)) := by
  first
    | (revert K w hK; exact @_root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution)
    | (revert K w hK; exact no_implicit_lambda% _root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution)
    | (revert K w hK; exact _root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution)
    | (apply _root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution <;> assumption)
    | exact _root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution
    | (intros; apply _root_.P2M_Sol_829f0b2934d84b61b499f050278398be.solution <;> assumption)
