import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_three_spread
import Submission.Obl.many_cut_three_near_one
import Submission.Obl.many_cut_three_near_many
set_option linter.unusedVariables false

/-!
# `Submission.many_cut_three`

Glue of the split of `PROOF.md`.  The three children are the target itself with
extra hypotheses on the cuts lying below the largest bin:

* `Submission.many_cut_three_spread`      some bin `j < m - 2` has two pieces,
* `Submission.many_cut_three_near_one`    all bins `j < m - 2` are single pieces
                                          and the lower bins have exactly `m + 2`
                                          pieces (three cuts, all in bin `m - 2`),
* `Submission.many_cut_three_near_many`   all bins `j < m - 2` are single pieces
                                          and the lower bins do not have exactly
                                          `m + 2` pieces (at least four cuts).

The glue decides `∃ j < m - 2, 2 ≤ |G j|`; in the negative branch it derives
`|G j| = 1` for `j < m - 2` from the failure of the existential and the
nonemptiness of the bins (`(G j).sum = 2^j / (2^m - 1) > 0`), and then decides
`Lsum = m + 2`.
-/

theorem Submission.many_cut_three : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m) ∧ ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1) → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hN htop3 hcut hne htop4 hIH
  by_cases hspread : ∃ (j : Fin m), (j : ℕ) < m - 2 ∧ 2 ≤ (G j).length
  · exact Submission.many_cut_three_spread m hm G hsum hpos hN htop3 hcut hne htop4 hspread hIH
  · have hunit : ∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1 := by
      intro j hj
      have hlt : ¬ (2 ≤ (G j).length) := by
        intro h2
        exact hspread ⟨j, hj, h2⟩
      have hposj : 0 < (G j).sum := by
        rw [hsum j]
        apply div_pos (by positivity)
        have h2m : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2m
        linarith
      have hnil : (G j) ≠ [] := by
        intro h
        rw [h] at hposj
        simp at hposj
      have hlen : 0 < (G j).length := by
        by_contra h
        have h0 : (G j).length = 0 := by omega
        exact hnil (List.eq_nil_of_length_eq_zero h0)
      omega
    by_cases h2 : ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 2
    · exact Submission.many_cut_three_near_one m hm G hsum hpos hN htop3 hcut hne htop4 hunit h2 hIH
    · exact Submission.many_cut_three_near_many m hm G hsum hpos hN htop3 hcut hne htop4 hunit h2 hIH
