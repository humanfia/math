import Submission.P2M.Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb
import Mathlib.Data.List.Count
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.binary_word_bounded_true_subsequence (K : ℕ) (w : ℕ → List Bool) (hK : ∀ n, (w n).count true ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ (u : List Bool) (N : ℕ → ℕ),
          ∀ n, w (σ n) = u ++ List.replicate (N n) false) ∨
       (∃ (u : List Bool) (N : ℕ → ℕ) (v : ℕ → List Bool),
          Tendsto N atTop atTop ∧
          ∀ n, w (σ n) = u ++ List.replicate (N n) false ++ true :: v n)) := by
  first
    | (revert K w hK; exact @_root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution)
    | (revert K w hK; exact no_implicit_lambda% _root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution)
    | (revert K w hK; exact _root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution)
    | (apply _root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution <;> assumption)
    | exact _root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution
    | (intros; apply _root_.P2M_Sol_a6e9954b5ba04dc7b071cb0e59d7d3cb.solution <;> assumption)
