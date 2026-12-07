import Mathlib
import ChallengeDeps
import Submission.Obl.smallestlow_all_pieces_ge_c
import Submission.Obl.smallestlow_top_small
import Submission.Obl.smallestlow_top_ge_small_elsewhere
set_option linter.unusedVariables false

/-!
# `Submission.three_lower_one_highthird_smallestlow`

Glue for the split of o076.  Write `c = 1/(2^(n+1)-1)`.  The three children are
o076's statement with one extra hypothesis each, and the target follows from them
by a single case split:

* every piece of every bin is at least `c`            (`smallestlow_all_pieces_ge_c`),
* else some piece is below `c`, and then either
  * the top bin `G (Fin.last n)` holds such a piece   (`smallestlow_top_small`), or
  * it does not, so some other bin does               (`smallestlow_top_ge_small_elsewhere`).

The three cases are exhaustive, and each child's conclusion is the target's
conclusion verbatim, so the applications are positional.
-/

theorem Submission.three_lower_one_highthird_smallestlow : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < t3 → min (min t1 t2) t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  by_cases hA : ∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x
  · exact Submission.smallestlow_all_pieces_ge_c n hn G t1 t2 t3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hA
  · have hex : ∃ (j : Fin (n + 1)) (x : ℝ), x ∈ G j ∧ x < 1 / ((2 : ℝ) ^ (n + 1) - 1) := by
      by_contra h
      push_neg at h
      exact hA h
    by_cases hB : ∃ (x : ℝ), x ∈ G (Fin.last n) ∧ x < 1 / ((2 : ℝ) ^ (n + 1) - 1)
    · exact Submission.smallestlow_top_small n hn G t1 t2 t3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hB
    · push_neg at hB
      exact Submission.smallestlow_top_ge_small_elsewhere n hn G t1 t2 t3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⟨hB, hex⟩
