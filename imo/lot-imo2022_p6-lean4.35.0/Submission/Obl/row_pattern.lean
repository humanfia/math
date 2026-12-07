import Mathlib
import ChallengeDeps
import Submission.Obl.row_pattern_pointwise
import Submission.Obl.row_pattern_run_interior
import Submission.Obl.row_pattern_run_boundary
set_option linter.unusedVariables false

/-!
# `Submission.row_pattern`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.row_pattern`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/row_pattern/`
belong to this obligation.
-/

namespace Submission.Obl.row_pattern

/-- The canonical last-row pattern formula of order `m` at index `v`. -/
abbrev rowF (m : ℕ) (v : ℕ) : Prop :=
  ((v + 3 < m ∧ v % 3 = ((299637269399378450 >>> (5 * (m % 12))) &&& 3)) ∨
   (v + 3 = m ∧ Nat.testBit 299637269399378450 (5 * (m % 12) + 2) = true) ∨
   (v + 2 = m ∧ Nat.testBit 299637269399378450 (5 * (m % 12) + 3) = true) ∨
   (v + 1 = m ∧ Nat.testBit 299637269399378450 (5 * (m % 12) + 4) = true))

/-- `rowF (n+1)` at the last index is the last stored bit of the row literal. -/
lemma rowF_last {n : ℕ} : rowF (n + 1) n ↔
    Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true := by
  unfold rowF
  have h1 : ¬ (n + 3 < n + 1) := by omega
  have h2 : ¬ (n + 3 = n + 1) := by omega
  have h3 : ¬ (n + 2 = n + 1) := by omega
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, b⟩)
    · omega
    · omega
    · omega
    · exact b
  · intro b
    exact Or.inr (Or.inr (Or.inr ⟨by omega, b⟩))

/-- At the corner the last stored bit of the row literal equals the last stored bit of the
column literal, for the residue classes `r ≤ 4` and `r = 11`. -/
lemma corner_bit (r : ℕ) (hr : r ≤ 4 ∨ r = 11) :
    (Nat.testBit 299637269399378450 (5 * r + 4) = true) ↔
      (Nat.testBit 216525349815715412 (5 * r + 4) = true) := by
  rcases hr with h | h
  · interval_cases r <;> decide
  · rw [h]; decide

end Submission.Obl.row_pattern

open Submission.Obl.row_pattern

theorem Submission.row_pattern : ∀ (n : ℕ), 10 ≤ n → (n % 12 ≤ 3 ∨ n % 12 = 10 ∨ n % 12 = 11) → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → (∀ i j : Fin (n + 1), (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true)) ∧ (∀ i : Fin (n + 1), q i = true → p i = false) ∧ (∀ s : Fin (n + 1), q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false) ∧ (q (Fin.last n) = true ↔ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true) := by
  intro n hn hres p q hp hq
  obtain ⟨hE1, hE2⟩ := Submission.row_pattern_pointwise n hn hres p q hp hq
  refine ⟨hE1, hE2, ?_, ?_⟩
  · intro s hqs hsstart
    by_cases hs : (s : ℕ) + 5 ≤ n
    · exact Submission.row_pattern_run_interior n hn hres p q hp hq s hs hqs hsstart
    · exact Submission.row_pattern_run_boundary n hn hres p q hp hq s (by omega) hqs hsstart
  · have hlast : q (Fin.last n) = true ↔ rowF (n + 1) n := by
      simpa [rowF, Fin.val_last] using hq (Fin.last n)
    exact hlast.trans (rowF_last.trans (corner_bit ((n + 1) % 12) (by omega)))
