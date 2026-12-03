import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Core

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Set

/-- The three active conclusions, with inactive slots filled by an active
admissible tuple. -/
theorem assemble_inward_tuples
    (γ m L s p : ℝ) (c : Fin 4 → ℝ)
    (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ)
    (hL : 0 < L) (hp : 0 ≤ p)
    (hminus : 0 < p → ∃ (r : Fin 4 → ℝ) (δ : ℝ),
      RateLaw c m L s r ∧ 0 ≤ δ ∧ (∑ j, r j) - 2 ≤ 0 ∧ γ ≤ r 0 ∧
        δ = d 0 ∧ ∀ j, c j ≠ p → r j = A 0 j)
    (hplus : p < L → ∃ (r : Fin 4 → ℝ) (δ : ℝ),
      RateLaw c m L s r ∧ 0 ≤ δ ∧ 0 ≤ (∑ j, r j) - 2 ∧
        δ = d 1 ∧ ∀ j, c j ≠ p → r j = A 1 j)
    (hzero : p = 0 → ∃ (r : Fin 4 → ℝ) (δ : ℝ),
      RateLaw c m L s r ∧ 0 ≤ δ ∧ γ ≤ r 0 ∧
        δ = d 1 ∧ ∀ j, c j ≠ p → r j = A 1 j) :
    ∃ (r : Fin 3 → Fin 4 → ℝ) (δ : Fin 3 → ℝ),
      (∀ k, RateLaw c m L s (r k) ∧ 0 ≤ δ k) ∧
      (0 < p → (∑ j, r 0 j) - 2 ≤ 0 ∧ γ ≤ r 0 0 ∧
        δ 0 = d 0 ∧ ∀ j, c j ≠ p → r 0 j = A 0 j) ∧
      (p < L → 0 ≤ (∑ j, r 1 j) - 2 ∧
        δ 1 = d 1 ∧ ∀ j, c j ≠ p → r 1 j = A 1 j) ∧
      (p = 0 → γ ≤ r 2 0 ∧ δ 2 = d 1 ∧ ∀ j, c j ≠ p → r 2 j = A 1 j) := by
  by_cases hp0 : p = 0
  · obtain ⟨rP, δP, hPrate, hPnonneg, hP⟩ := hplus (by simpa only [hp0] using hL)
    obtain ⟨rZ, δZ, hZrate, hZnonneg, hZ⟩ := hzero hp0
    refine ⟨![rP, rP, rZ], ![δP, δP, δZ], ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨hPrate, hPnonneg⟩
      · exact ⟨hPrate, hPnonneg⟩
      · exact ⟨hZrate, hZnonneg⟩
    · intro hpos
      exact False.elim ((lt_irrefl 0) (hp0 ▸ hpos))
    · intro _
      exact hP
    · intro _
      exact hZ
  · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    obtain ⟨rM, δM, hMrate, hMnonneg, hM⟩ := hminus hp'
    by_cases hpL : p < L
    · obtain ⟨rP, δP, hPrate, hPnonneg, hP⟩ := hplus hpL
      refine ⟨![rM, rP, rM], ![δM, δP, δM], ?_, ?_, ?_, ?_⟩
      · intro k
        fin_cases k
        · exact ⟨hMrate, hMnonneg⟩
        · exact ⟨hPrate, hPnonneg⟩
        · exact ⟨hMrate, hMnonneg⟩
      · intro _
        exact hM
      · intro _
        exact hP
      · exact fun h => False.elim (hp0 h)
    · refine ⟨![rM, rM, rM], ![δM, δM, δM], ?_, ?_, ?_, ?_⟩
      · intro k
        fin_cases k <;> exact ⟨hMrate, hMnonneg⟩
      · intro _
        exact hM
      · exact fun h => False.elim (hpL h)
      · exact fun h => False.elim (hp0 h)

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
