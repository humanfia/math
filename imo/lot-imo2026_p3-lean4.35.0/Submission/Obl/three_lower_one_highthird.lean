import Mathlib
import ChallengeDeps
import Submission.Obl.three_lower_one_highthird_allabove
import Submission.Obl.three_lower_one_highthird_smallestlow

/-!
# o066 glue: `Submission.three_lower_one_highthird`

The case `2*mid < A - Delta`, `t3` above the staircase range, is split by the
position of the *smallest* of the three top pieces relative to the staircase
threshold `2^(n-2)/(2^(n+1)-1)`:

* `three_lower_one_highthird_allabove`: all three top pieces above the
  staircase (the (C) pairing argument);
* `three_lower_one_highthird_smallestlow`: the smallest top piece at or below
  the staircase (the (B) staircase estimate).
-/

namespace Submission

/-- o066, from the two regime children. -/
theorem three_lower_one_highthird :
    ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < t3 → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  classical
  by_cases hcase : (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < min (min t1 t2) t3
  · exact Submission.three_lower_one_highthird_allabove n hn G t1 t2 t3
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hcase
  · exact Submission.three_lower_one_highthird_smallestlow n hn G t1 t2 t3
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (le_of_not_gt hcase)

end Submission
