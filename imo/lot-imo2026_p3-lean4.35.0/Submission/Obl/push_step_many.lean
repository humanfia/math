import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_many_toponly
import Submission.Obl.push_step_many_three
import Submission.Obl.push_step_many_many
set_option linter.unusedVariables false

/-!
# `Submission.push_step_many`

Induction step of the geometric lower bound in the case where the largest bin is
cut into at least three pieces.  The glue is a case split on the number of cuts
in the bins below the largest:

* if every lower bin is a singleton, all cuts lie in the largest bin and the
  statement is the explicit extremal computation `push_step_many_toponly`;
* otherwise some lower bin has at least two pieces, and we split on whether the
  largest bin has exactly three pieces (`push_step_many_three`) or at least four
  (`push_step_many_many`).
-/

theorem Submission.push_step_many : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hlast hIH
  by_cases hsingle : ∀ (j : Fin m), (j : ℕ) < m - 1 → (G j).length = 1
  · -- All cuts are in the largest bin.
    exact Submission.push_step_many_toponly m hm G hsum hpos hlen hlast hsingle hIH
  · -- Some lower bin has at least two pieces.
    push_neg at hsingle
    obtain ⟨j0, hj0, hne⟩ := hsingle
    have hden : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
      have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m)
      norm_num at h1
      linarith
    have hmulti : ∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length := by
      refine ⟨j0, hj0, ?_⟩
      have hne0 : (G j0) ≠ [] := by
        intro hnil
        have hzero : (G j0).sum = 0 := by simp [hnil]
        have hposj : (0 : ℝ) < (G j0).sum := by
          rw [hsum j0]
          exact div_pos (by positivity) hden
        linarith
      have h1 : 1 ≤ (G j0).length := List.length_pos_iff.mpr hne0
      omega
    -- The largest bin, and the number of its pieces.
    have hm1 : m - 1 < m := by omega
    let jl : Fin m := ⟨m - 1, hm1⟩
    have hjl : (jl : ℕ) = m - 1 := rfl
    have hk : 3 ≤ (G jl).length := hlast jl hjl
    rcases lt_or_eq_of_le hk with hgt | heq
    · -- At least four pieces in the largest bin.
      have htop4 : ∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length := by
        intro j hj
        have hjeq : j = jl := Fin.ext (by simpa [jl] using hj)
        rw [hjeq]
        omega
      exact Submission.push_step_many_many m hm G hsum hpos hlen hlast hmulti htop4 hIH
    · -- Exactly three pieces in the largest bin.
      have htop3 : ∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3 := by
        intro j hj
        have hjeq : j = jl := Fin.ext (by simpa [jl] using hj)
        rw [hjeq]
        omega
      exact Submission.push_step_many_three m hm G hsum hpos hlen hlast hmulti htop3 hIH
