import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.admissible_term`

Every number `b > a 0` that shares a factor with every term of a valid sequence is a term.
Indeed `a (n + 1)` is the least admissible number above `a n` (the minimality clause of
`IsValidSeq`), `a` is unbounded, so an admissible `b > a 0` lies between two consecutive
terms and cannot be strictly inside a gap.

Helper declarations are in `namespace Submission.Obl.admissible_term`.
-/

namespace Submission.Obl.admissible_term

variable {a : ℕ → ℕ}

/-- Each term exceeds `1`. -/
lemma one_lt (ha : IsValidSeq a) (n : ℕ) : 1 < a n := ha.1 n

/-- The sequence is strictly increasing. -/
lemma strictMono_of_valid (ha : IsValidSeq a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (ha.2 n).1

/-- A valid sequence grows at least linearly: `n + 2 ≤ a n`. -/
lemma add_two_le (ha : IsValidSeq a) (n : ℕ) : n + 2 ≤ a n := by
  induction n with
  | zero => have := ha.1 0; omega
  | succ n ih =>
      have h := (ha.2 n).1
      omega

/-- Every term is admissible: it shares a factor greater than `1` with every term. -/
lemma one_lt_gcd_self (ha : IsValidSeq a) (n : ℕ) : ∀ k : ℕ, 1 < Nat.gcd (a n) (a k) := by
  intro k
  rcases lt_trichotomy k n with hk | hk | hk
  · -- `k < n`: use the step at `n - 1`.
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (ha.2 m).2.1 k (by omega)
  · rw [hk]
    simpa using ha.1 n
  · -- `n < k`: use the step at `k - 1`, with the gcd commuted.
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h := (ha.2 j).2.1 n (by omega)
    rwa [Nat.gcd_comm] at h

/-- `a (n + 1)` is the least admissible number above `a n`. -/
lemma le_of_admissible (ha : IsValidSeq a) {n b : ℕ}
    (hb : ∀ k : ℕ, 1 < Nat.gcd b (a k)) (hn : a n < b) : a (n + 1) ≤ b := by
  by_contra h
  have h' : b < a (n + 1) := by omega
  obtain ⟨i, hi, hgcd⟩ := (ha.2 n).2.2 b hn h'
  have := hb i
  omega

end Submission.Obl.admissible_term

theorem Submission.admissible_term : ∀ a : ℕ → ℕ, IsValidSeq a → ∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m := by
  intro a ha b hb hb0
  -- `k` is the least index with `b ≤ a k`.
  have hex : ∃ k : ℕ, b ≤ a k := ⟨b, by have := Submission.Obl.admissible_term.add_two_le ha b; omega⟩
  have hk : b ≤ a (Nat.find hex) := Nat.find_spec hex
  have hklt : ∀ j < Nat.find hex, a j < b := by
    intro j hj
    have := Nat.find_min hex hj
    omega
  have hkpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hk
      omega
    · exact h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hkpos)
  -- `a m < b ≤ a (m + 1)`, and `b` is admissible, so `b = a (m + 1)`.
  have hlt : a m < b := hklt m (by omega)
  rw [hm] at hk
  have hbk : b ≤ a (m + 1) := hk
  have hle : a (m + 1) ≤ b :=
    Submission.Obl.admissible_term.le_of_admissible ha hb hlt
  exact ⟨m + 1, by omega⟩
