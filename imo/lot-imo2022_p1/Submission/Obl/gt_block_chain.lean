import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.gt_block_chain`

If a row is four alternating blocks `a^p b^q a^s b^t` (`a ≠ b`, all lengths positive) and the
`k`-th coin lies in the last block (`2n - t < k`), then the chain containing the `k`-th coin is
exactly the last block: its left end is position `2n - t` and its right end is position `2n - 1`.

The proof identifies the block cut points: with `p + q + s + t = 2n`, the last block is the
interval `[p + q + s, 2n - 1] = [2n - t, 2n - 1]`.  The coin at `2n - t - 1` lies in the third
block and is `a`, while every coin of the last block is `b ≠ a`; hence the maximal `b`-run
through `k - 1` cannot extend left past `2n - t`, and it clearly contains all of
`[2n - t, 2n - 1]`.
-/

namespace Submission.Obl.gt_block_chain

open Imo2022P1

variable {n : ℕ}

/-- On the first block the row equals `a`. -/
lemma block_eq_a_of_lt {p q s : ℕ} {a b : Coin} {c : Row n}
    (hc : ∀ i : Fin (2 * n),
      c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b
        else if (i : ℕ) < p + q + s then a else b)
    {i : Fin (2 * n)} (h : (i : ℕ) < p) : c i = a := by
  rw [hc i, ite_eq_left h]

/-- On the second block the row equals `b`. -/
lemma block_eq_b_of_lt {p q s : ℕ} {a b : Coin} {c : Row n}
    (hc : ∀ i : Fin (2 * n),
      c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b
        else if (i : ℕ) < p + q + s then a else b)
    {i : Fin (2 * n)} (h1 : p ≤ (i : ℕ)) (h2 : (i : ℕ) < p + q) : c i = b := by
  rw [hc i, ite_eq_right (by omega), ite_eq_left h2]

/-- On the third block the row equals `a`. -/
lemma block_eq_a_of_mid {p q s : ℕ} {a b : Coin} {c : Row n}
    (hc : ∀ i : Fin (2 * n),
      c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b
        else if (i : ℕ) < p + q + s then a else b)
    {i : Fin (2 * n)} (h1 : p + q ≤ (i : ℕ)) (h2 : (i : ℕ) < p + q + s) : c i = a := by
  rw [hc i, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

/-- On the fourth (last) block the row equals `b`. -/
lemma block_eq_b_of_ge {p q s : ℕ} {a b : Coin} {c : Row n}
    (hc : ∀ i : Fin (2 * n),
      c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b
        else if (i : ℕ) < p + q + s then a else b)
    {i : Fin (2 * n)} (h : p + q + s ≤ (i : ℕ)) : c i = b := by
  rw [hc i, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end Submission.Obl.gt_block_chain

open Submission.Obl.gt_block_chain
open Imo2022P1

theorem Submission.gt_block_chain : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (p q s t : ℕ) (a b : Imo2022P1.Coin) (c : Imo2022P1.Row n), p + q + s + t = 2 * n → 0 < p → 0 < q → 0 < s → 0 < t → a ≠ b → 2 * n - t < k → (∀ i : Fin (2 * n), c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b else if (i : ℕ) < p + q + s then a else b) → ((Imo2022P1.Row.chainLeft c ⟨k - 1, by omega⟩ : ℕ) = 2 * n - t ∧ (Imo2022P1.Row.chainRight c ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1) := by
  intro n k hk1 hkn p q s t a b c hpqs hp hq hs ht hab hk hc
  -- arithmetic facts about the cut points
  have h2n : 0 < 2 * n := by omega
  have hpt : p + q + s = 2 * n - t := by omega
  have htk : 2 * n - t ≤ k - 1 := by omega
  have hkv : k - 1 < 2 * n := by omega
  let k' : Fin (2 * n) := ⟨k - 1, hkv⟩
  change ((Row.chainLeft c k' : ℕ) = 2 * n - t ∧ (Row.chainRight c k' : ℕ) = 2 * n - 1)
  -- the left endpoint
  have hxlt : 2 * n - t < 2 * n := by omega
  let x : Fin (2 * n) := ⟨2 * n - t, hxlt⟩
  have hxval : (x : ℕ) = 2 * n - t := rfl
  have hmin : Row.chainLeft c k' = x := by
    apply le_antisymm
    · -- `x` belongs to the set of positions reachable from the left by equal coins
      apply Finset.min'_le
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_Iic]
        rw [Fin.le_def]
        simp only [x, k']
        omega
      · intro i hxi hik
        have hi : p + q + s ≤ (i : ℕ) := by
          have h := Fin.le_def.mp hxi
          simp only [x] at h
          omega
        have hk' : p + q + s ≤ (k' : ℕ) := by
          simp only [k']
          omega
        rw [block_eq_b_of_ge hc hi, block_eq_b_of_ge hc hk']
    · -- `x` is a lower bound: nothing to its left can be joined to `k'`
      apply Finset.le_min'
      intro y hy
      obtain ⟨hyIic, hyprop⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_Iic] at hyIic
      by_contra hlt
      have hlt' : y < x := not_le.mp hlt
      have hyx : (y : ℕ) < 2 * n - t := by
        have h := Fin.lt_def.mp hlt'
        simpa only [x] using h
      have hi0lt : 2 * n - t - 1 < 2 * n := by omega
      let i0 : Fin (2 * n) := ⟨2 * n - t - 1, hi0lt⟩
      have hyi0 : y ≤ i0 := by
        rw [Fin.le_def]
        simp only [i0]
        omega
      have hi0k : i0 ≤ k' := by
        rw [Fin.le_def]
        simp only [i0, k']
        omega
      have hi0a : c i0 = a := by
        apply block_eq_a_of_mid hc
        · simp only [i0]
          omega
        · simp only [i0]
          omega
      have hk'b : c k' = b := by
        apply block_eq_b_of_ge hc
        simp only [k']
        omega
      have heq : c i0 = c k' := hyprop i0 hyi0 hi0k
      exact hab (hi0a.symm.trans (heq.trans hk'b))
  -- the right endpoint
  have hx2lt : 2 * n - 1 < 2 * n := by omega
  let xR : Fin (2 * n) := ⟨2 * n - 1, hx2lt⟩
  have hmax : Row.chainRight c k' = xR := by
    apply le_antisymm
    · -- the rightmost position of the row is an upper bound
      apply Finset.max'_le
      intro y hy
      rw [Fin.le_def]
      simp only [xR]
      have := y.isLt
      omega
    · -- the rightmost position belongs to the set
      apply Finset.le_max'
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_Ici]
        rw [Fin.le_def]
        simp only [k', xR]
        omega
      · intro i hki hix
        have hi : p + q + s ≤ (i : ℕ) := by
          have h := Fin.le_def.mp hki
          simp only [k'] at h
          omega
        have hk' : p + q + s ≤ (k' : ℕ) := by
          simp only [k']
          omega
        rw [block_eq_b_of_ge hc hi, block_eq_b_of_ge hc hk']
  constructor
  · rw [hmin]
  · rw [hmax]
