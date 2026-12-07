import Submission.ChenTheorem.Lemma9.LinearSieve.ShiftedPrimeSubsequence

set_option autoImplicit true

open Finset
open scoped Classical

namespace Chen.LinearSieve

/-!
# Logarithmic shifted-prime sums on a closed interval

The fixed-shift Chen development is phrased for prefix sums.  This file
introduces the exact interval counterparts and proves the endpoint-subtraction
identities needed to reuse its finite Rosser bounds.  No distribution estimate
is used here.
-/

/-- The shifted logarithmic prime sieve restricted to the inclusive interval
`[a,b]`. -/
noncomputable def primeShiftIntervalSiftedSum
    (h a b : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ Icc a b,
    if p.Prime ∧ (∏ r ∈ P, r).Coprime (p + h) then Real.log p else 0

/-- The middle-prime subsequence of `primeShiftIntervalSiftedSum`. -/
noncomputable def primeShiftIntervalSiftedSumAt
    (h a b k : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ Icc a b,
    if p.Prime ∧ k ∣ p + h ∧ (∏ r ∈ P, r).Coprime (p + h)
      then Real.log p else 0

theorem Icc_one_sdiff_Icc_one_pred
    {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    Icc 1 b \ Icc 1 (a - 1) = Icc a b := by
  ext n
  simp only [mem_sdiff, mem_Icc]
  omega

theorem Icc_one_pred_subset_Icc_one
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Icc 1 (a - 1) ⊆ Icc 1 b := by
  intro n hn
  simp only [mem_Icc] at hn ⊢
  omega

/-- An inclusive shifted-prime interval sum is the difference of its two
prefixes. -/
theorem primeShiftIntervalSiftedSum_eq_sub
    (h : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (P : Finset ℕ) :
    primeShiftIntervalSiftedSum h a b P =
      primeShiftSiftedSum h b P - primeShiftSiftedSum h (a - 1) P := by
  unfold primeShiftIntervalSiftedSum primeShiftSiftedSum
  rw [← Icc_one_sdiff_Icc_one_pred ha hab]
  exact Finset.sum_sdiff_eq_sub (Icc_one_pred_subset_Icc_one ha hab)

/-- The same endpoint-subtraction identity with a prescribed divisor of the
shifted argument. -/
theorem primeShiftIntervalSiftedSumAt_eq_sub
    (h : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) (P : Finset ℕ) :
    primeShiftIntervalSiftedSumAt h a b k P =
      primeShiftSiftedSumAt h b k P -
        primeShiftSiftedSumAt h (a - 1) k P := by
  unfold primeShiftIntervalSiftedSumAt primeShiftSiftedSumAt
  rw [← Icc_one_sdiff_Icc_one_pred ha hab]
  exact Finset.sum_sdiff_eq_sub (Icc_one_pred_subset_Icc_one ha hab)

theorem primeShiftIntervalSiftedSum_nonneg
    (h a b : ℕ) (P : Finset ℕ) :
    0 ≤ primeShiftIntervalSiftedSum h a b P := by
  unfold primeShiftIntervalSiftedSum
  apply Finset.sum_nonneg
  intro p _
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.1.one_le)
  · exact le_rfl

theorem primeShiftIntervalSiftedSumAt_nonneg
    (h a b k : ℕ) (P : Finset ℕ) :
    0 ≤ primeShiftIntervalSiftedSumAt h a b k P := by
  unfold primeShiftIntervalSiftedSumAt
  apply Finset.sum_nonneg
  intro p _
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.1.one_le)
  · exact le_rfl

end Chen.LinearSieve
