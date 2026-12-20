import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.mass`

Mass lemma: for any sequence `r` with `r i < i` and any integer-valued `F` solving
the suffix DP recurrence
`F(i,j) = (if j = r i then 2 else 1) * max (F(i+1,j)) (F(i+1,j+1))`
with bottom row `F(n,j) = 2` if `j = r n` else `1`, the total mass `F(1,0)`
at the top is at least `n+1`.

The proof is the induction of the parent's proof: writing
`S i = ∑_{j < i} F i j`, one shows `S i ≥ S (i+1)` for every `1 ≤ i < n`
(the "mass does not decrease going up" inequality, proved by a triangle-inequality
argument for the absolute differences of consecutive entries of row `i+1`),
and `S n = n+1` because exactly one entry of the bottom row is `2`.
-/

namespace Submission.Obl.mass

open Finset

/-- Telescoping bound: the absolute difference of the endpoints is at most the sum
of the absolute differences of consecutive terms. -/
lemma abs_sub_le_sum_Ico_abs_sub (g : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b) :
    |g a - g b| ≤ ∑ k ∈ Finset.Ico a b, |g k - g (k + 1)| := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    calc |g a - g (b + 1)| = |(g a - g b) + (g b - g (b + 1))| := by
          congr 1
          ring
      _ ≤ |g a - g b| + |g b - g (b + 1)| := abs_add_le _ _
      _ ≤ ∑ k ∈ Finset.Ico a b, |g k - g (k + 1)| + |g b - g (b + 1)| :=
          add_le_add_left ih _

/-- Key numerical inequality: the sum of the row maxima plus one duplicated entry
covers the mass of the current row.  In integers `2 * max x y = x + y + |x - y|`
and the absolute differences telescope. -/
lemma key (B : ℕ → ℕ) (i ρ : ℕ) (hρ : ρ < i) :
    2 * ∑ j ∈ Finset.range (i + 1), B j
      ≤ 2 * (∑ j ∈ Finset.range i, Nat.max (B j) (B (j + 1)) + Nat.max (B ρ) (B (ρ + 1))) := by
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  have hmax : ∀ j : ℕ, (2 : ℤ) * max (B j : ℤ) (B (j + 1) : ℤ)
      = (B j : ℤ) + (B (j + 1) : ℤ) + |(B j : ℤ) - (B (j + 1) : ℤ)| := by
    intro j
    rcases le_total (B j : ℤ) (B (j + 1) : ℤ) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]
      ring
  have hsum : (2 : ℤ) * (∑ j ∈ Finset.range i, max (B j : ℤ) (B (j + 1) : ℤ))
      = (∑ j ∈ Finset.range i, (B j : ℤ)) + (∑ j ∈ Finset.range i, (B (j + 1) : ℤ))
        + ∑ j ∈ Finset.range i, |(B j : ℤ) - (B (j + 1) : ℤ)| := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hmax j
  have htel1 : (∑ j ∈ Finset.range i, (B j : ℤ)) + (B i : ℤ)
      = ∑ j ∈ Finset.range (i + 1), (B j : ℤ) := by
    rw [Finset.sum_range_succ]
  have htel2 : (∑ j ∈ Finset.range i, (B (j + 1) : ℤ)) + (B 0 : ℤ)
      = ∑ j ∈ Finset.range (i + 1), (B j : ℤ) := by
    rw [Finset.sum_range_succ']
  have hsplit : |(B 0 : ℤ) - (B ρ : ℤ)| + |(B ρ : ℤ) - (B (ρ + 1) : ℤ)|
        + |(B (ρ + 1) : ℤ) - (B i : ℤ)|
      ≤ ∑ j ∈ Finset.range i, |(B j : ℤ) - (B (j + 1) : ℤ)| := by
    have h1 : |(B 0 : ℤ) - (B ρ : ℤ)|
        ≤ ∑ j ∈ Finset.Ico 0 ρ, |(B j : ℤ) - (B (j + 1) : ℤ)| :=
      abs_sub_le_sum_Ico_abs_sub _ 0 ρ (Nat.zero_le ρ)
    have h2 : |(B ρ : ℤ) - (B (ρ + 1) : ℤ)|
        ≤ ∑ j ∈ Finset.Ico ρ (ρ + 1), |(B j : ℤ) - (B (j + 1) : ℤ)| :=
      abs_sub_le_sum_Ico_abs_sub _ ρ (ρ + 1) (Nat.le_succ ρ)
    have h3 : |(B (ρ + 1) : ℤ) - (B i : ℤ)|
        ≤ ∑ j ∈ Finset.Ico (ρ + 1) i, |(B j : ℤ) - (B (j + 1) : ℤ)| :=
      abs_sub_le_sum_Ico_abs_sub _ (ρ + 1) i (by omega)
    have e1 := Finset.sum_Ico_consecutive (fun j => |(B j : ℤ) - (B (j + 1) : ℤ)|)
      (m := 0) (n := ρ) (k := ρ + 1) (Nat.zero_le ρ) (Nat.le_succ ρ)
    have e2 := Finset.sum_Ico_consecutive (fun j => |(B j : ℤ) - (B (j + 1) : ℤ)|)
      (m := 0) (n := ρ + 1) (k := i) (Nat.zero_le (ρ + 1)) (by omega)
    have e3 : Finset.range i = Finset.Ico 0 i := Finset.range_eq_Ico i
    rw [e3]
    linarith
  have hmρ : (2 : ℤ) * max (B ρ : ℤ) (B (ρ + 1) : ℤ)
      = (B ρ : ℤ) + (B (ρ + 1) : ℤ) + |(B ρ : ℤ) - (B (ρ + 1) : ℤ)| := hmax ρ
  linarith [hsum, htel1, htel2, hsplit, hmρ,
    le_abs_self ((B 0 : ℤ) - (B ρ : ℤ)),
    neg_le_abs ((B (ρ + 1) : ℤ) - (B i : ℤ)),
    abs_nonneg ((B ρ : ℤ) - (B (ρ + 1) : ℤ))]

/-- Bottom row mass: exactly one entry is `2`, all others are `1`. -/
lemma base_sum (n : ℕ) (r : ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (hrn : r n < n) (hbase : ∀ j, j < n → F n j = if j = r n then 2 else 1) :
    ∑ j ∈ Finset.range n, F n j = n + 1 := by
  have hmem : r n ∈ Finset.range n := Finset.mem_range.mpr hrn
  calc ∑ j ∈ Finset.range n, F n j
      = ∑ j ∈ Finset.range n, (if j = r n then 2 else 1) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hbase j (Finset.mem_range.mp hj)
    _ = ∑ j ∈ Finset.range n, (1 + if j = r n then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : j = r n <;> simp [h]
    _ = (∑ j ∈ Finset.range n, (1 : ℕ)) + ∑ j ∈ Finset.range n, (if j = r n then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = n + 1 := by
          rw [Finset.sum_const, Finset.card_range, Finset.sum_ite_eq']
          simp [hmem]

end Submission.Obl.mass

theorem Submission.mass : ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℕ → ℕ), (∀ (i : ℕ), 1 ≤ i → i ≤ n → r i < i) → ∀ (F : ℕ → ℕ → ℕ), (∀ (j : ℕ), j < n → F n j = if j = r n then 2 else 1) → (∀ (i : ℕ), 1 ≤ i → i < n → ∀ (j : ℕ), j < i → F i j = (if j = r i then 2 else 1) * Nat.max (F (i + 1) j) (F (i + 1) (j + 1))) → n + 1 ≤ F 1 0 := by
  intro n hn r hr F hbase hrec
  let S : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, F i j
  have hstep : ∀ i, 1 ≤ i → i < n → S (i + 1) ≤ S i := by
    intro i hi1 hin
    have hρ : r i < i := hr i hi1 (le_of_lt hin)
    have hSi : S i = (∑ j ∈ Finset.range i, Nat.max (F (i + 1) j) (F (i + 1) (j + 1)))
        + Nat.max (F (i + 1) (r i)) (F (i + 1) (r i + 1)) := by
      show ∑ j ∈ Finset.range i, F i j = _
      calc ∑ j ∈ Finset.range i, F i j
          = ∑ j ∈ Finset.range i,
              (if j = r i then 2 else 1) * Nat.max (F (i + 1) j) (F (i + 1) (j + 1)) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hrec i hi1 hin j (Finset.mem_range.mp hj)
        _ = ∑ j ∈ Finset.range i, (Nat.max (F (i + 1) j) (F (i + 1) (j + 1))
              + if j = r i then Nat.max (F (i + 1) j) (F (i + 1) (j + 1)) else 0) := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases h : j = r i <;> simp [h, two_mul]
        _ = (∑ j ∈ Finset.range i, Nat.max (F (i + 1) j) (F (i + 1) (j + 1)))
              + ∑ j ∈ Finset.range i,
                  (if j = r i then Nat.max (F (i + 1) j) (F (i + 1) (j + 1)) else 0) := by
              rw [Finset.sum_add_distrib]
        _ = (∑ j ∈ Finset.range i, Nat.max (F (i + 1) j) (F (i + 1) (j + 1)))
              + Nat.max (F (i + 1) (r i)) (F (i + 1) (r i + 1)) := by
              rw [Finset.sum_ite_eq']
              simp [Finset.mem_range.mpr hρ]
    have hkey := Submission.Obl.mass.key (fun j => F (i + 1) j) i (r i) hρ
    have h2 : 2 * S (i + 1) ≤ 2 * S i := by
      rw [hSi]
      exact hkey
    omega
  have hbaseS : n + 1 ≤ S n := by
    show n + 1 ≤ ∑ j ∈ Finset.range n, F n j
    rw [Submission.Obl.mass.base_sum n r F (hr n hn le_rfl) hbase]
  have hfin : n + 1 ≤ S 1 := by
    have hmono : ∀ i, i ≤ n → 1 ≤ i → n + 1 ≤ S i := by
      intro i hin hi1
      exact Nat.decreasingInduction (motive := fun j _ => 1 ≤ j → n + 1 ≤ S j)
        (fun k hk ih h1k => le_trans (ih (by omega)) (hstep k h1k hk)) (fun _ => hbaseS) hin hi1
    exact hmono 1 hn le_rfl
  have hS1 : S 1 = F 1 0 := by
    show ∑ j ∈ Finset.range 1, F 1 j = F 1 0
    exact Finset.sum_range_one _
  rw [hS1] at hfin
  exact hfin
