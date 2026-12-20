import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.block_count_parity`

A row whose first and last coins differ has an even number of chains.

The number of chains of a row is the number of *chain starts*, i.e. of positions `i` with
`i = 0` or `c (i-1) ≠ c i`.  The proof has two ingredients:

* `even_flip_card`: scanning a row from left to right, the parity of the number of type
  changes in the prefix `[1, i]` records whether the coin at `i` equals the first coin.
  Consequently, when the first and the last coin differ, the number of type changes in
  `[1, 2n-1]` is odd.
* `card_chain_starts`: the chain starts are exactly position `0` together with the type
  changes in `[1, 2n-1]`; hence their number is one more than the (odd) number of type
  changes, so it is even.
-/

namespace Submission.Obl.block_count_parity

open Imo2022P1

/-- Two coins that both differ from a third coin are equal (there are only two coins). -/
lemma coin_eq_of_ne_of_ne {a b x : Coin} (ha : a ≠ x) (hb : b ≠ x) : a = b := by
  cases a <;> cases b <;> cases x <;> simp_all

/-- Coins at the same position, with different proofs of the position bound, are equal. -/
lemma fin_mk_congr {N : ℕ} (c : Fin N → Coin) {j : ℕ} (h1 h2 : j < N) :
    c ⟨j, h1⟩ = c ⟨j, h2⟩ := congrArg c (Fin.ext rfl)

/-- Parity of the number of type changes in the prefix `[1, i]`: it is even exactly when the
coin at position `i` equals the coin at position `0`. -/
lemma even_flip_card (d : ℕ → Coin) (i : ℕ) :
    Even (((Finset.Icc 1 i).filter (fun j => d (j - 1) ≠ d j)).card) ↔ d i = d 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hI : insert (i + 1) (Finset.Icc 1 i) = Finset.Icc 1 (i + 1) := by
      simpa using Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := i) (by omega : 1 ≤ i + 1)
    rw [← hI, Finset.filter_insert]
    by_cases hp : d (i + 1 - 1) ≠ d (i + 1)
    · rw [ite_eq_left hp]
      have hmem : i + 1 ∉ (Finset.Icc 1 i).filter (fun j => d (j - 1) ≠ d j) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [Finset.card_insert_of_notMem hmem, Nat.even_add_one, ih]
      have hp' : d i ≠ d (i + 1) := by simpa using hp
      constructor
      · intro hne
        exact (coin_eq_of_ne_of_ne (Ne.symm hne) (Ne.symm hp')).symm
      · intro heq hdi
        exact hp' (by rw [hdi, heq])
    · rw [ite_eq_right hp]
      have hii : d i = d (i + 1) := by
        have := not_not.mp hp
        simpa using this
      rw [ih, hii]

/-- Total extension of a row by `Coin.A` beyond the end. -/
def extend {n : ℕ} (c : Row n) : ℕ → Coin := fun j => if h : j < 2 * n then c ⟨j, h⟩ else Coin.A

lemma extend_of_lt {n : ℕ} (c : Row n) {j : ℕ} (h : j < 2 * n) : extend c j = c ⟨j, h⟩ := by
  simp [extend, h]

/-- Different end coins mean an odd number of type changes between positions `1` and `2n-1`. -/
lemma even_flip_card_row {n : ℕ} (c : Row n) (hn : 0 < n) :
    Even (((Finset.Icc 1 (2 * n - 1)).filter (fun j => extend c (j - 1) ≠ extend c j)).card)
      ↔ c ⟨2 * n - 1, by omega⟩ = c ⟨0, by omega⟩ := by
  have h := even_flip_card (extend c) (2 * n - 1)
  rw [h]
  constructor
  · intro hh
    rw [extend_of_lt c (by omega : 2 * n - 1 < 2 * n),
        extend_of_lt c (by omega : 0 < 2 * n)] at hh
    simpa using hh
  · intro hh
    rw [extend_of_lt c (by omega : 2 * n - 1 < 2 * n),
        extend_of_lt c (by omega : 0 < 2 * n)]
    simpa using hh

/-- The number of chain starts is one more than the number of type changes in `[1, 2n-1]`. -/
lemma card_chain_starts (n : ℕ) (hn : 0 < n) (c : Row n) :
    ((Finset.univ : Finset (Fin (2 * n))).filter
        (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)).card
      = ((Finset.Icc 1 (2 * n - 1)).filter (fun j => extend c (j - 1) ≠ extend c j)).card + 1 := by
  classical
  let z : Fin (2 * n) := ⟨0, by omega⟩
  let T' : Finset (Fin (2 * n)) :=
    (Finset.univ : Finset (Fin (2 * n))).filter
      (fun i => i.val ≠ 0 ∧ c ⟨i.val - 1, by omega⟩ ≠ c i)
  let F : Finset ℕ :=
    (Finset.Icc 1 (2 * n - 1)).filter (fun j => extend c (j - 1) ≠ extend c j)
  have hT : (Finset.univ : Finset (Fin (2 * n))).filter
      (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i) = insert z T' := by
    ext i
    by_cases hiz : i = z
    · subst hiz
      simp [T', z]
    · have hval : i.val ≠ 0 := fun h => hiz (Fin.ext (by simpa [z] using h))
      simp [T', hiz, hval]
  have hzT' : z ∉ T' := by simp [T', z]
  have hcard : T'.card = F.card := by
    refine Finset.card_bij (fun (a : Fin (2 * n)) (_ : a ∈ T') => a.val) ?_ ?_ ?_
    · intro a ha
      simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨h0, hne⟩ := ha
      simp only [F, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [extend_of_lt c (by omega : a.val - 1 < 2 * n), extend_of_lt c a.isLt]
      exact hne
    · intro a₁ _ a₂ _ heq
      exact Fin.ext heq
    · intro b hb
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hb
      obtain ⟨⟨hb1, hb2⟩, hne⟩ := hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_⟩
      rw [← extend_of_lt c (by omega : b - 1 < 2 * n),
          ← extend_of_lt c (by omega : b < 2 * n)]
      exact hne
  rw [hT, Finset.card_insert_of_notMem hzT', hcard]

end Submission.Obl.block_count_parity

theorem Submission.block_count_parity : ∀ (n : ℕ) (c : Imo2022P1.Row n) (hn : 0 < n) (hends : c ⟨0, by omega⟩ ≠ c ⟨2 * n - 1, by omega⟩), Even (((Finset.univ : Finset (Fin (2 * n))).filter (fun i : Fin (2 * n) => i.val = 0 ∨ c ⟨i.val - 1, by omega⟩ ≠ c i)).card) := by
  intro n c hn hends
  rw [Submission.Obl.block_count_parity.card_chain_starts n hn c]
  have hpar := Submission.Obl.block_count_parity.even_flip_card_row (n := n) c hn
  have hne : ¬ Even (((Finset.Icc 1 (2 * n - 1)).filter
      (fun j => Submission.Obl.block_count_parity.extend c (j - 1) ≠ Submission.Obl.block_count_parity.extend c j)).card) := by
    rw [hpar]
    exact fun h => hends h.symm
  exact Nat.even_add_one.mpr hne
