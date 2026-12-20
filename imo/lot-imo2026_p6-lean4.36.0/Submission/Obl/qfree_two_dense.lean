import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.qfree_two_dense`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.qfree_two_dense`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/qfree_two_dense/`
belong to this obligation.
-/

theorem Submission.qfree_two_dense : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → ∀ q : ℕ, Nat.Prime q → a 0 < q → ∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + 2 * (a 0) ∧ ¬ q ∣ a n := by
  intro a ha hgap q hq hqD X hX
  -- A valid sequence is strictly increasing.
  have hmono : ∀ n : ℕ, a n < a (n + 1) := fun n => (ha.2 n).1
  -- Hence it grows at least linearly: `a 0 + n ≤ a n`.
  have hlow : ∀ n : ℕ, a 0 + n ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h := hmono n
        omega
  -- Some term lies above `X`, because `a (X + 1) ≥ a 0 + X + 1 > X`.
  have hex : ∃ n : ℕ, X < a n := ⟨X + 1, by have := hlow (X + 1); omega⟩
  -- Take the least such index `n`.
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, X < a n ∧ ∀ m : ℕ, m < n → a m ≤ X := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro m hm
    have hnot := Nat.find_min hex hm
    omega
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      omega
    · exact h
  -- The previous term is `≤ X`, and the gap is at most `a 0`, so `a n ≤ X + a 0`.
  have hle : a n ≤ X + a 0 := by
    have h1 : a (n - 1) ≤ X := hmin (n - 1) (by omega)
    have h2 : a ((n - 1) + 1) ≤ a (n - 1) + a 0 := hgap (n - 1)
    have h3 : (n - 1) + 1 = n := by omega
    rw [h3] at h2
    omega
  by_cases hqd : q ∣ a n
  · -- If `q` divides `a n`, then `a (n + 1)` is also in the window and is `q`-free:
    -- otherwise `q` would divide the positive difference `a (n + 1) - a n ≤ a 0 < q`.
    have hgt' : X < a (n + 1) := by have h := hmono n; omega
    have hle' : a (n + 1) ≤ X + 2 * a 0 := by have h := hgap n; omega
    have hnd : ¬ q ∣ a (n + 1) := by
      intro hd
      have hsub : q ∣ a (n + 1) - a n := Nat.dvd_sub hd hqd
      have hpos : 0 < a (n + 1) - a n := by have h := hmono n; omega
      have hleD : a (n + 1) - a n ≤ a 0 := by have h := hgap n; omega
      have := Nat.le_of_dvd hpos hsub
      omega
    exact ⟨n + 1, hgt', hle', hnd⟩
  · exact ⟨n, hn, by omega, hqd⟩
