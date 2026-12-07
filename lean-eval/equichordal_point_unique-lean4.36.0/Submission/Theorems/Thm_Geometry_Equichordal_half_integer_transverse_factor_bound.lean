import Submission.P2M.Sol_9a0d2ba1551f406196b7fc5ed9ddb049
import Mathlib.Data.Real.Basic
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.half_integer_transverse_factor_bound (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let q := μ * ((3 + 2 * b) / (3 - 2 * b))
    0 < q ∧ q < 1 ∧
      ∀ k : ℤ,
        let x : ℝ := -1 / 2 + k
        0 < μ * ((x - b) / (x + b)) ∧
        μ * ((x - b) / (x + b)) ≤ 1 ∧
        (μ * ((x - b) / (x + b)) = 1 ↔ k = 0) ∧
        (k ≠ 0 → μ * ((x - b) / (x + b)) ≤ q) := by
  first
    | (revert b hb hb'; exact @_root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution)
    | (revert b hb hb'; exact no_implicit_lambda% _root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution)
    | (revert b hb hb'; exact _root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution)
    | (apply _root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution <;> assumption)
    | exact _root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution
    | (intros; apply _root_.P2M_Sol_9a0d2ba1551f406196b7fc5ed9ddb049.solution <;> assumption)
