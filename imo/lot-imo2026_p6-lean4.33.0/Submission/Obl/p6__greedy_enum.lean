import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6.greedy_enum`

Lemma 1 of the root proof: for a sequence `a` satisfying Definition 1
(`IMO2026P6.IsValidSeq`),

- `a 0` shares a factor greater than 1 with every term `a i`; and
- for `m >= a 0`, `m` is a term of `a` iff `m` shares a factor greater than 1
  with every term of `a` (`m` is "admissible").

Structure of the proof (see PROOF.md):

* Unpacking the definition gives `term_gt1` (every term exceeds 1),
  `strictly_inc` (strictly increasing), `shares_earlier` (each term shares a
  factor > 1 with every earlier term) and `gap_minimal` (nothing strictly
  between two consecutive terms shares a factor > 1 with all terms up to the
  earlier one).
* `grow` shows `a n >= a 0 + n`, so the sequence is unbounded; `exists_gap`
  locates every `m >= a 0` between two consecutive terms: `a k <= m < a (k + 1)`.
* If `m = a n` is a term, it shares a factor > 1 with `a i` for every `i`:
  with itself (`a n > 1`), with an earlier `a i` by `gcd_gt1_earlier`, with a
  later `a i` by `gcd_gt1_later`.
* If `m` is admissible and `m >= a 0`, let `k` satisfy `a k <= m < a (k + 1)`.
  If `m > a k`, then `m` is strictly between two consecutive terms while
  sharing a factor > 1 with all of `a 0, ..., a k`, contradicting
  `gap_minimal`; hence `m = a k` is a term.
-/

namespace Submission.Obl.p6__greedy_enum

/-- Every term of a valid sequence is greater than 1. -/
theorem term_gt1 (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) : 1 < a n := ha.1 n

/-- A valid sequence is strictly increasing. -/
theorem strictly_inc (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) : a n < a (n + 1) := (ha.2 n).1

/-- Each term shares a factor > 1 with every earlier term:
`i <= n -> 1 < gcd (a (n + 1)) (a i)`. -/
theorem shares_earlier (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n i : ℕ) (hi : i ≤ n) :
    1 < Nat.gcd (a (n + 1)) (a i) := (ha.2 n).2.1 i hi

/-- Minimality: nothing strictly between `a n` and `a (n + 1)` shares a factor
> 1 with all of `a 0, ..., a n`. -/
theorem gap_minimal (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n b : ℕ) (h1 : a n < b)
    (h2 : b < a (n + 1)) : ∃ i ≤ n, Nat.gcd b (a i) = 1 := (ha.2 n).2.2 b h1 h2

/-- A valid sequence grows by at least 1 at each step, hence is unbounded:
`a 0 + n <= a n`. -/
theorem grow (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) : a 0 + n ≤ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a n + 1 ≤ a (n + 1) := Nat.succ_le_of_lt (strictly_inc a ha n)
    rw [← Nat.add_assoc]
    exact le_trans (Nat.add_le_add ih (Nat.le_refl 1)) h

/-- `a n` shares a factor > 1 with an earlier term `a i` (`i < n`). -/
theorem gcd_gt1_earlier (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (i n : ℕ) (h : i < n) :
    1 < Nat.gcd (a n) (a i) := by
  cases n with
  | zero =>
    exfalso
    omega
  | succ n =>
    have h' : i ≤ n := by omega
    exact shares_earlier a ha n i h'

/-- The later term `a i` (`n < i`) shares a factor > 1 with `a n`. -/
theorem gcd_gt1_later (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n i : ℕ) (h : n < i) :
    1 < Nat.gcd (a i) (a n) := by
  cases i with
  | zero =>
    exfalso
    omega
  | succ i =>
    have h' : n ≤ i := by omega
    exact shares_earlier a ha i n h'

/-- For every `m >= a 0` there is a `k` with `a k <= m < a (k + 1)`. -/
theorem exists_gap (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (m : ℕ) (hm0 : a 0 ≤ m) :
    ∃ k, a k ≤ m ∧ m < a (k + 1) := by
  -- The sequence is unbounded, so some term exceeds m.
  have hb : ∃ n, m < a n := by
    use m
    have h1 : a 0 + m ≤ a m := grow a ha m
    have h2 : 1 < a 0 := term_gt1 a ha 0
    omega
  let k : ℕ := Nat.find hb
  have hmin : m < a k := Nat.find_spec hb
  -- k > 0, since a 0 <= m rules out k = 0.
  have hn0 : 0 < k := by
    by_contra h
    have h0 : k = 0 := by omega
    rw [h0] at hmin
    omega
  use k - 1
  constructor
  · -- a (k - 1) <= m: otherwise k - 1 would witness `m < a _` and be smaller
    -- than the least one.
    by_contra h
    have h' : m < a (k - 1) := by omega
    have hsmall : k - 1 < k := by omega
    have hfind : k ≤ k - 1 := Nat.find_min' hb h'
    exact Nat.lt_irrefl k (lt_of_le_of_lt hfind hsmall)
  · have hi1 : 1 ≤ k := by omega
    simpa [Nat.sub_add_cancel hi1] using hmin

end Submission.Obl.p6__greedy_enum

theorem Submission.p6.greedy_enum : ∀ (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a), (∀ i, 1 < Nat.gcd (a 0) (a i)) ∧ ∀ m, a 0 ≤ m → (m ∈ Set.range a ↔ (∀ i, 1 < Nat.gcd m (a i))) := by
  intro a ha
  constructor
  · -- a 0 shares a factor > 1 with every term.
    intro i
    cases i with
    | zero =>
      rw [Nat.gcd_self]
      exact Submission.Obl.p6__greedy_enum.term_gt1 a ha 0
    | succ i =>
      rw [Nat.gcd_comm]
      exact Submission.Obl.p6__greedy_enum.gcd_gt1_later a ha 0 (i + 1) (by omega : 0 < i + 1)
  · intro m hm0
    constructor
    · -- A term shares a factor > 1 with every term.
      intro hmem
      rcases hmem with ⟨n, rfl⟩
      intro i
      by_cases hlt : i < n
      -- i < n: a n was chosen to share a factor with all earlier terms.
      exact Submission.Obl.p6__greedy_enum.gcd_gt1_earlier a ha i n hlt
      by_cases heq : i = n
      -- i = n: gcd (a n) (a n) = a n > 1.
      rw [heq, Nat.gcd_self]
      exact Submission.Obl.p6__greedy_enum.term_gt1 a ha n
      -- n < i: a i was chosen later, to share a factor with a n.
      have hlt2 : n < i := by omega
      rw [Nat.gcd_comm]
      exact Submission.Obl.p6__greedy_enum.gcd_gt1_later a ha n i hlt2
    · -- An admissible `m >= a 0` is a term.
      intro hadm
      obtain ⟨k, hk, hkn⟩ := Submission.Obl.p6__greedy_enum.exists_gap a ha m hm0
      by_contra hnot
      -- m cannot equal a k (then it would be a term), so a k < m < a (k + 1).
      have hmk : a k < m := by
        by_contra h
        have heq : a k = m := by omega
        exact hnot (Exists.intro k heq)
      -- Minimality of the gap contradicts admissibility.
      obtain ⟨i, hi, hig⟩ := Submission.Obl.p6__greedy_enum.gap_minimal a ha k m hmk hkn
      have hgt : 1 < Nat.gcd m (a i) := hadm i
      rw [hig] at hgt
      exact Nat.lt_irrefl 1 hgt
