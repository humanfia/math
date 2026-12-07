import ChallengeDeps
import Submission


namespace IMO2026P1

theorem statement_a_termination (B₀ : Board) (hB₀ : IsInitial B₀) :
    ¬ ∃ f : ℕ → Board, f 0 = B₀ ∧ ∀ k, Move (f k) (f (k + 1)) := by
  exact Submission.IMO2026P1.statement_a_termination B₀ hB₀

theorem statement_a_unique_large (B₀ : Board) (hB₀ : IsInitial B₀)
    (B' : Board) (hreach : Reachable B₀ B') (hterm : IsTerminal B') :
    HasUniqueLarge B' := by
  exact Submission.IMO2026P1.statement_a_unique_large B₀ hB₀ B' hreach hterm

theorem statement_b_invariance (B₀ : Board) (hB₀ : IsInitial B₀)
    (B₁ B₂ : Board) (h₁ : Reachable B₀ B₁) (h₂ : Reachable B₀ B₂)
    (t₁ : IsTerminal B₁) (t₂ : IsTerminal B₂) :
    ∀ M, (1 < M ∧ M ∈ B₁) ↔ (1 < M ∧ M ∈ B₂) := by
  exact Submission.IMO2026P1.statement_b_invariance B₀ hB₀ B₁ B₂ h₁ h₂ t₁ t₂

end IMO2026P1
