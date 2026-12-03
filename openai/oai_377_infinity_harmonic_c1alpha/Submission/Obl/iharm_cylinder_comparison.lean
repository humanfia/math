import Submission.Obl.iharm_cylinder_comparison.Geometry

set_option autoImplicit false

theorem Submission.iharm_cylinder_comparison :
    ∀ (n : ℕ) (a b : ℝ), 0 < a → ∃ C : ℝ,
      ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ)
        (z w N N' : EuclideanSpace ℝ (Fin n)) (c c' H H' l : ℝ),
      0 < l → l < 1 → 0 < H → ‖N‖ = 1 → ‖N'‖ = 1 →
      a ≤ c → c ≤ b → a ≤ c' → c' ≤ b →
      (∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N (Z - z)| ≤ H →
        ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * H →
        |U Z - U z - c * inner ℝ N (Z - z)| ≤ l * H) →
      (∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N' (Z - w)| ≤ H' →
        ‖Z - w - inner ℝ N' (Z - w) • N'‖ ≤ Real.sqrt l * H' →
        |U Z - U w - c' * inner ℝ N' (Z - w)| ≤ l * H') →
      (w = z ∧ H ≤ H' ∧ H' ≤ 2 * H ∨ H' = H ∧
        |inner ℝ N (w - z)| ≤ H / 4 ∧
        ‖w - z - inner ℝ N (w - z) • N‖ ≤ Real.sqrt l * H / 4) →
      ‖c • N - c' • N'‖ + ‖N - N'‖ ≤ C * Real.sqrt l ∧ |c - c'| ≤ C * l := by
  exact Submission.Obl.iharm_cylinder_comparison.cylinder_comparison_unit
