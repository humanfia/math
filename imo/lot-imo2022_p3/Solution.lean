import ChallengeDeps
import Submission

open Imo2022P3
open scoped Finset
open Fin.NatCast

theorem imo2023_p3
    {k : ℕ} (_hk : 0 < k) (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, Odd p ∧ Nat.Prime p)
    {p₁ p₂ : Fin #S ≃ S} (hp₁ : Condition k S p₁) (hp₂ : Condition k S p₂) :
    (∃ i, ∀ j, p₂ j = p₁ (j + i)) ∨ ∃ i, ∀ j, p₂ j = p₁ (Fin.rev j + i) := by
  exact Submission.imo2023_p3 _hk S hne hS hp₁ hp₂
