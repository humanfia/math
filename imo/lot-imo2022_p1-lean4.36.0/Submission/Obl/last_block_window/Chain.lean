import Mathlib
import ChallengeDeps

/-!
# API for `Imo2022P1.Row.chainLeft`, `Imo2022P1.Row.chainRight` and `Imo2022P1.Row.move`

Elementary consequences of the definitions, used by `Submission.last_block_window`.
-/

namespace Submission.Obl.last_block_window

open Imo2022P1
open scoped Finset

variable {n : ℕ}

/-- `chainLeft c k` lies in `Finset.Iic k` and all coins from it up to `k` are equal to `c k`. -/
lemma chainLeft_mem (c : Row n) (k : Fin (2 * n)) :
    c.chainLeft k ∈ Finset.Iic k ∧ ∀ i, c.chainLeft k ≤ i → i ≤ k → c i = c k :=
  Finset.mem_filter.mp (Finset.min'_mem _ _)

/-- `chainRight c k` lies in `Finset.Ici k` and all coins from `k` up to it are equal to `c k`. -/
lemma chainRight_mem (c : Row n) (k : Fin (2 * n)) :
    c.chainRight k ∈ Finset.Ici k ∧ ∀ i, k ≤ i → i ≤ c.chainRight k → c i = c k :=
  Finset.mem_filter.mp (Finset.max'_mem _ _)

/-- The left end of the chain containing `k` is at most `k`. -/
lemma chainLeft_le (c : Row n) (k : Fin (2 * n)) : c.chainLeft k ≤ k :=
  Finset.mem_Iic.mp (chainLeft_mem c k).1

/-- The right end of the chain containing `k` is at least `k`. -/
lemma le_chainRight (c : Row n) (k : Fin (2 * n)) : k ≤ c.chainRight k :=
  Finset.mem_Ici.mp (chainRight_mem c k).1

/-- The chain containing `k` is a nonempty interval. -/
lemma chainLeft_le_chainRight (c : Row n) (k : Fin (2 * n)) :
    c.chainLeft k ≤ c.chainRight k :=
  (chainLeft_le c k).trans (le_chainRight c k)

/-- All coins between the two ends of the chain containing `p` are equal to `c p`. -/
lemma eq_of_chainLeft_le_le_chainRight {c : Row n} {p j : Fin (2 * n)}
    (h1 : c.chainLeft p ≤ j) (h2 : j ≤ c.chainRight p) : c j = c p := by
  rcases le_total j p with h | h
  · exact (chainLeft_mem c p).2 j h1 h
  · exact (chainRight_mem c p).2 j h h2

/-- When the chain containing `p` ends at position `2 * n - 1`, `move` sends position `i` to
position `i + chainLeft p` (modulo `2 * n`, which does not wrap under the size bound). -/
lemma move_apply_of_chainRight_eq_top {c : Row n} {p : Fin (2 * n)}
    (hb : (c.chainRight p : ℕ) = 2 * n - 1) {i : Fin (2 * n)}
    (hi : (i : ℕ) + (c.chainLeft p : ℕ) < 2 * n) :
    c.move (c.chainLeft p) (c.chainRight p) i
      = c ⟨(i : ℕ) + (c.chainLeft p : ℕ), hi⟩ := by
  have hb' : ¬ (c.chainRight p < i) := by
    rw [Fin.lt_def]
    omega
  simp only [Row.move]
  rw [ite_eq_right hb']
  have hmod : ((i : ℕ) + (c.chainLeft p : ℕ)) % ((c.chainRight p : ℕ) + 1)
      = (i : ℕ) + (c.chainLeft p : ℕ) := by
    rw [hb]
    have h2n : 2 * n - 1 + 1 = 2 * n := by omega
    rw [h2n]
    exact Nat.mod_eq_of_lt hi
  simp only [hmod]


/-- Comparison of a `Fin` element with `⟨x, h⟩` in terms of `ℕ`. -/
lemma fin_le_mk {m : ℕ} {a : Fin m} {x : ℕ} (h : x < m) (hax : (a : ℕ) ≤ x) :
    a ≤ (⟨x, h⟩ : Fin m) :=
  Fin.le_def.mpr (by simpa using hax)

/-- Comparison of `⟨x, h⟩` with a `Fin` element in terms of `ℕ`. -/
lemma fin_mk_le {m : ℕ} {a : Fin m} {x : ℕ} (h : x < m) (hxa : x ≤ (a : ℕ)) :
    (⟨x, h⟩ : Fin m) ≤ a :=
  Fin.le_def.mpr (by simpa using hxa)

end Submission.Obl.last_block_window
