import Mathlib
import ChallengeDeps
import Submission.Obl.mct_two_cuts_d_ge_two
import Submission.Obl.mct_two_cuts_corner_one_bin
import Submission.Obl.mct_two_cuts_corner_two_bins
set_option linter.unusedVariables false

/-!
# `Submission.many_cut_two`

The `C' = 2` case of the induction step: the first `m-1` block lengths of `G`
sum to `m+1`.  The proof is the case split of the split s0xx of this obligation:
`d = 2m - N = 1` or not, and at `d = 1` the shape of the two lower cuts.
-/

theorem Submission.many_cut_two : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hN h3 hcut hLsum h4 hIH
  by_cases hd : 2 * m - (List.ofFn G).flatten.length = 1
  · by_cases hs : ∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 3 ≤ (G j).length
    · exact Submission.mct_two_cuts_corner_one_bin m hm G hsum hpos hN h3 hcut hLsum h4 hIH hd hs
    · exact Submission.mct_two_cuts_corner_two_bins m hm G hsum hpos hN h3 hcut hLsum h4 hIH hd hs
  · exact Submission.mct_two_cuts_d_ge_two m hm G hsum hpos hN h3 hcut hLsum h4 hIH hd
