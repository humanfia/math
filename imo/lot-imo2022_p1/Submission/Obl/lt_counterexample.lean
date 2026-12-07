import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lt_counterexample`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lt_counterexample`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lt_counterexample/`
belong to this obligation.
-/

namespace Submission.Obl.lt_counterexample

open Imo2022P1
open scoped Finset

/-! ### The counterexample row

For `k < n` the row `A^k B^n A^(n-k)` is valid and is a fixed point of the operation:
the `k`-th coin (position `k-1`) lies in the first block, which has length `k`, so moving
that block to the front changes nothing.  Its first `n` coins are not all equal, because
position `0` is an `A` while position `k < n` is a `B`.  Hence no iterate is
`leftmostNSame`. -/

/-- The counterexample row `A^k B^n A^(n-k)`: positions `< k` are `A`, positions in
`[k, n+k)` are `B`, and the remaining positions are `A`. -/
def cexRow (n k : ℕ) : Row n :=
  fun i => if (i : ℕ) < k then Coin.A else if (i : ℕ) < n + k then Coin.B else Coin.A

lemma cexRow_of_lt {n k : ℕ} {i : Fin (2 * n)} (h : (i : ℕ) < k) : cexRow n k i = Coin.A := by
  unfold cexRow
  rw [if_pos h]

lemma cexRow_of_mid {n k : ℕ} {i : Fin (2 * n)} (h1 : k ≤ (i : ℕ)) (h2 : (i : ℕ) < n + k) :
    cexRow n k i = Coin.B := by
  have h : ¬ (i : ℕ) < k := by omega
  unfold cexRow
  rw [if_neg h, if_pos h2]

lemma cexRow_of_ge {n k : ℕ} {i : Fin (2 * n)} (h : n + k ≤ (i : ℕ)) : cexRow n k i = Coin.A := by
  have h1 : ¬ (i : ℕ) < k := by omega
  have h2 : ¬ (i : ℕ) < n + k := by omega
  unfold cexRow
  rw [if_neg h1, if_neg h2]

lemma cexRow_eq_A_iff {n k : ℕ} {i : Fin (2 * n)} :
    cexRow n k i = Coin.A ↔ (i : ℕ) < k ∨ n + k ≤ (i : ℕ) := by
  constructor
  · intro h
    by_cases hk : (i : ℕ) < k
    · exact Or.inl hk
    · refine Or.inr ?_
      by_contra hc
      push_neg at hc
      rw [cexRow_of_mid (by omega) hc] at h
      exact absurd h (by decide)
  · rintro (h | h)
    · exact cexRow_of_lt h
    · exact cexRow_of_ge h

/-- The row `A^k B^n A^(n-k)` has exactly `n` aluminium coins when `k < n`. -/
lemma cexRow_valid {n k : ℕ} (hk : k < n) : Row.valid (cexRow n k) := by
  have h2n : 0 < 2 * n := by omega
  have hk2n : k < 2 * n := by omega
  have hnk2n : n + k < 2 * n := by omega
  show #{i : Fin (2 * n) | cexRow n k i = Coin.A} = n
  have hfilter : (Finset.univ.filter fun i : Fin (2 * n) => cexRow n k i = Coin.A)
      = (Finset.univ.filter fun i : Fin (2 * n) => (i : ℕ) < k ∨ n + k ≤ (i : ℕ)) := by
    apply Finset.filter_congr
    intro i _
    exact cexRow_eq_A_iff
  rw [hfilter, Finset.filter_or]
  have h1 : #(Finset.univ.filter fun i : Fin (2 * n) => (i : ℕ) < k) = k := by
    have heq : (Finset.univ.filter fun i : Fin (2 * n) => (i : ℕ) < k)
        = Finset.Iio (⟨k, hk2n⟩ : Fin (2 * n)) := by
      ext i
      simp [Fin.lt_def]
    rw [heq, Fin.card_Iio]
  have h2 : #(Finset.univ.filter fun i : Fin (2 * n) => n + k ≤ (i : ℕ)) = n - k := by
    have heq : (Finset.univ.filter fun i : Fin (2 * n) => n + k ≤ (i : ℕ))
        = Finset.Ici (⟨n + k, hnk2n⟩ : Fin (2 * n)) := by
      ext i
      simp [Fin.le_def]
    rw [heq, Fin.card_Ici]
    simp only [Fin.val_mk]
    omega
  rw [Finset.card_union_of_disjoint, h1, h2]
  · omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

/-- Moving the chain starting at position `0` to the front leaves a row unchanged. -/
lemma move_zero {n : ℕ} (h2n : 0 < 2 * n) (c : Row n) (b : Fin (2 * n)) :
    c.move ⟨0, h2n⟩ b = c := by
  funext i
  unfold Row.move
  by_cases h : b < i
  · rw [if_pos h]
  · rw [if_neg h]
    have hib : i ≤ b := not_lt.mp h
    have hmod : (((i : ℕ) + (⟨0, h2n⟩ : Fin (2 * n)) : ℕ) % ((b : ℕ) + 1)) = (i : ℕ) := by
      simp only [Fin.val_mk, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    congr 1
    exact Fin.ext hmod

/-- The chain containing position `k-1` of `A^k B^n A^(n-k)` starts at position `0`. -/
lemma chainLeft_cex {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    (cexRow n k).chainLeft ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := by
  apply le_antisymm
  · apply Finset.min'_le
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_Iic]
      exact Fin.le_def.mpr (by simp only [Fin.val_mk, Fin.val_zero]; omega)
    · intro i hi him
      have hile : (i : ℕ) ≤ k - 1 := by
        simpa only [Fin.le_def, Fin.val_mk] using him
      rw [cexRow_of_lt (show (i : ℕ) < k by omega)]
      rw [cexRow_of_lt (show ((⟨k - 1, by omega⟩ : Fin (2 * n)) : ℕ) < k by
        simp only [Fin.val_mk]; omega)]
  · exact Fin.le_def.mpr (Nat.zero_le _)

/-- The chain containing position `k-1` of `A^k B^n A^(n-k)` ends at position `k-1`. -/
lemma chainRight_cex {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    (cexRow n k).chainRight ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
  have hk2n : k < 2 * n := by omega
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    obtain ⟨hjIci, hjprop⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_Ici] at hjIci
    by_contra hle
    push_neg at hle
    have hpj : (⟨k - 1, by omega⟩ : Fin (2 * n)) ≤ j := le_of_lt hle
    have hpk : (⟨k - 1, by omega⟩ : Fin (2 * n)) ≤ ⟨k, hk2n⟩ := by
      show k - 1 ≤ k
      omega
    have hkj : (⟨k, hk2n⟩ : Fin (2 * n)) ≤ j := by
      have h : (k - 1 : ℕ) < (j : ℕ) := hle
      show k ≤ (j : ℕ)
      omega
    have hcontra := hjprop ⟨k, hk2n⟩ hpk hkj
    have h1 : cexRow n k (⟨k, hk2n⟩ : Fin (2 * n)) = Coin.B := by
      apply cexRow_of_mid
      · simp
      · simp only [Fin.val_mk]; omega
    have h2 : cexRow n k (⟨k - 1, by omega⟩ : Fin (2 * n)) = Coin.A := by
      apply cexRow_of_lt
      simp only [Fin.val_mk]; omega
    rw [h1, h2] at hcontra
    exact absurd hcontra (by decide)
  · apply Finset.le_max'
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_Ici]
    · intro i hi hij
      have h1 : (i : ℕ) ≤ k - 1 := by simpa only [Fin.le_def, Fin.val_mk] using hij
      have h2 : k - 1 ≤ (i : ℕ) := by simpa only [Fin.le_def, Fin.val_mk] using hi
      have hEq : (i : ℕ) = ((⟨k - 1, by omega⟩ : Fin (2 * n)) : ℕ) := by
        simp only [Fin.val_mk]; omega
      rw [Fin.ext hEq]

/-- The operation fixes the row `A^k B^n A^(n-k)`. -/
lemma operationOneBased_cex {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (hk : k < n) :
    Row.operationOneBased hk1 hkn (cexRow n k) = cexRow n k := by
  have h2n : 0 < 2 * n := by omega
  rw [Row.operationOneBased, Row.operation, chainLeft_cex hk1 hk, chainRight_cex hk1 hk]
  exact move_zero h2n (cexRow n k) _

/-- The row `A^k B^n A^(n-k)` does not have its leftmost `n` coins equal. -/
lemma cexRow_not_leftmostNSame {n k : ℕ} (hk1 : 1 ≤ k) (hk : k < n) :
    ¬ (cexRow n k).leftmostNSame := by
  have hk2n : k < 2 * n := by omega
  intro h
  have hA : cexRow n k (⟨0, by omega⟩ : Fin (2 * n)) = Coin.A := by
    apply cexRow_of_lt
    simp only [Fin.val_mk]; omega
  have hB : cexRow n k (⟨k, hk2n⟩ : Fin (2 * n)) = Coin.B := by
    apply cexRow_of_mid
    · simp
    · simp only [Fin.val_mk]; omega
  have heq := h ⟨0, by omega⟩ ⟨k, hk2n⟩ (by simp only [Fin.val_mk]; omega)
    (by simpa only [Fin.val_mk] using hk)
  rw [hA, hB] at heq
  exact absurd heq (by decide)

end Submission.Obl.lt_counterexample

open Submission.Obl.lt_counterexample

theorem Submission.lt_counterexample : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n), k < n → ∃ c : Imo2022P1.Row n, Imo2022P1.Row.valid c ∧ ∀ i : ℕ, ¬ (((Imo2022P1.Row.operationOneBased hk1 hkn)^[i]) c).leftmostNSame := by
  intro n k hk1 hkn hk
  refine ⟨cexRow n k, cexRow_valid hk, ?_⟩
  have hfix : Imo2022P1.Row.operationOneBased hk1 hkn (cexRow n k) = cexRow n k :=
    operationOneBased_cex hk1 hkn hk
  intro i
  have hiter : ((Imo2022P1.Row.operationOneBased hk1 hkn)^[i]) (cexRow n k) = cexRow n k := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hiter]
  exact cexRow_not_leftmostNSame hk1 hk
