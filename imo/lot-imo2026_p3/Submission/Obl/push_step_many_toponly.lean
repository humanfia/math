import Mathlib
import ChallengeDeps
import Submission.Obl.toponly_all_ge
import Submission.Obl.toponly_low_three
import Submission.Obl.toponly_low_many
set_option linter.unusedVariables false

/-!
# `Submission.push_step_many_toponly`

The explicit extremal computation for the top-only (staircase) case.  The glue
is a case split on the position of the smallest piece of `G`:

* if every piece is at least `c = 1/(2^m-1)`, the statement is
  `toponly_all_ge`;
* otherwise some piece is smaller than `c`; split on the number of pieces of
  the largest bin: exactly three (`toponly_low_three`) or at least four
  (`toponly_low_many`).
-/

theorem Submission.push_step_many_toponly : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) < m - 1 → (G j).length = 1) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hlast hsingle hIH
  by_cases hge : ∀ (j : Fin m) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ m - 1) ≤ x
  · exact Submission.toponly_all_ge m hm G hsum hpos hlen hlast hsingle hge hIH
  · push_neg at hge
    obtain ⟨j0, x0, hx0, hlt0⟩ := hge
    have hm1 : m - 1 < m := by omega
    let jl : Fin m := ⟨m - 1, hm1⟩
    have hjl : (jl : ℕ) = m - 1 := rfl
    have hk : 3 ≤ (G jl).length := hlast jl hjl
    rcases lt_or_eq_of_le hk with hgt | heq
    · have htop4 : ∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length := by
        intro j hj
        have hjeq : j = jl := Fin.ext (by simpa [jl] using hj)
        rw [hjeq]
        omega
      exact Submission.toponly_low_many m hm G hsum hpos hlen hlast hsingle ⟨j0, x0, hx0, hlt0⟩ htop4 hIH
    · have htop3 : ∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3 := by
        intro j hj
        have hjeq : j = jl := Fin.ext (by simpa [jl] using hj)
        rw [hjeq]
        omega
      exact Submission.toponly_low_three m hm G hsum hpos hlen hlast hsingle ⟨j0, x0, hx0, hlt0⟩ htop3 hIH
