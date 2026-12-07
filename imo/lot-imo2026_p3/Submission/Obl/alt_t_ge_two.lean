import Mathlib
import ChallengeDeps
import Submission.Obl.alt_t_eq_two
import Submission.Obl.alt_t_ge_three
set_option linter.unusedVariables false

/-!
# `Submission.alt_t_ge_two`

The glue: case split on `t = 2m - N`, i.e. on whether `N = 2m - 2` or `N ≤ 2m - 3`.
Uses `Submission.alt_t_eq_two` on the boundary and `Submission.alt_t_ge_three` below it.
-/

theorem Submission.alt_t_ge_two : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → (∀ (j : Fin m), (j : ℕ) = m - 2 → 3 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (List.ofFn G).flatten.length ≤ 2 * m - 2 → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hthree hex hlast3 hlow hsecond hIH hN
  by_cases h : (List.ofFn G).flatten.length = 2 * m - 2
  · exact Submission.alt_t_eq_two m hm G hsum hpos hlen hthree hex hlast3 hlow hsecond hIH hN h
  · exact Submission.alt_t_ge_three m hm G hsum hpos hlen hthree hex hlast3 hlow hsecond hIH hN (by omega)
