import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxRecDepth 100000

/-!
# `Submission.base_certs`

For every `n` from 1 to 10 we exhibit an independent set `S` of cells of the
`n × n` board together with a parent order `ord` of its complement: a list of
the complement in which every cell after the first has exactly one earlier
adjacent neighbour.  For `n = 10`, the last row and the last column of `S` are
the canonical period-3 patterns of the construction.

The boards are the explicit base boards of the proof of `good_exists`; the
orders are breadth-first orders of the complement trees, and all finite checks
are discharged by kernel computation.
-/

namespace Submission.Obl.base_certs

open Imo2022P6

/-- `Adjacent` is decidable, so that the finite checks below can be computed. -/
local instance instDecidableAdjacent {n : ℕ} : DecidableRel (Imo2022P6.Adjacent (n := n)) :=
  fun x y => by unfold Imo2022P6.Adjacent; infer_instance

/-- If the elements of a list satisfying a boolean predicate form the singleton `[p]`,
then `p` is the unique element of the list satisfying the predicate. -/
lemma existsUnique_of_filter_eq_singleton {α : Type*} {l : List α} {p : α} {f : α → Bool}
    (h : l.filter f = [p]) : ∃! x, x ∈ l ∧ f x = true := by
  have hp : p ∈ l.filter f := by rw [h]; simp
  rw [List.mem_filter] at hp
  refine ⟨p, hp, ?_⟩
  intro y hy
  have hy' : y ∈ l.filter f := by
    rw [List.mem_filter]
    exact hy
  rw [h] at hy'
  simpa using hy'

/-- A finite check for the parent-order condition: if for every position `k > 0`
in `ord` exactly one earlier entry is adjacent to the `k`-th entry, then every
split `ord = pre ++ c :: post` with nonempty `pre` has a unique earlier
neighbour of `c` in `pre`. -/
lemma c4_of_filter_len {n : ℕ} (ord : List (Imo2022P6.Cell n))
    (h : ∀ k : Fin ord.length, 0 < (k : ℕ) →
      ((ord.take (k : ℕ)).filter
        (fun q => decide (Imo2022P6.Adjacent (ord.get k) q))).length = 1) :
    ∀ (pre post : List (Imo2022P6.Cell n)) (c : Imo2022P6.Cell n),
      ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p := by
  intro pre post c heq
  subst heq
  by_cases hp : pre = []
  · exact Or.inl hp
  · right
    have hpos : 0 < pre.length := by
      cases pre with
      | nil => exact absurd rfl hp
      | cons _ _ => simp
    have hlt : pre.length < (pre ++ c :: post).length := by simp
    have hget : (pre ++ c :: post).get ⟨pre.length, hlt⟩ = c := by
      rw [List.get_eq_getElem, List.getElem_append_right (le_refl pre.length)]
      simp
    have hlen := h ⟨pre.length, hlt⟩ hpos
    rw [hget, List.take_left] at hlen
    obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp hlen
    have hres := existsUnique_of_filter_eq_singleton hp_eq
    simpa [decide_eq_true_eq] using hres

private def S1 : Finset (Imo2022P6.Cell 1) := {}
private def ord1 : List (Imo2022P6.Cell 1) := [(0, 0)]

private def S2 : Finset (Imo2022P6.Cell 2) := {(0, 0)}
private def ord2 : List (Imo2022P6.Cell 2) := [(0, 1), (1, 1), (1, 0)]

private def S3 : Finset (Imo2022P6.Cell 3) := {(0, 0), (0, 2), (2, 1)}
private def ord3 : List (Imo2022P6.Cell 3) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (2, 2)]

private def S4 : Finset (Imo2022P6.Cell 4) := {(0, 0), (0, 2), (2, 1), (2, 3), (3, 0)}
private def ord4 : List (Imo2022P6.Cell 4) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (3, 2), (3, 1), (3, 3)]

private def S5 : Finset (Imo2022P6.Cell 5) := {(0, 0), (0, 2), (0, 4), (2, 1), (2, 3), (3, 0), (3, 4), (4, 2)}
private def ord5 : List (Imo2022P6.Cell 5) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (1, 4), (3, 2), (2, 4), (3, 1), (3, 3), (4, 1), (4, 3), (4, 0), (4, 4)]

private def S6 : Finset (Imo2022P6.Cell 6) := {(0, 0), (0, 2), (0, 4), (2, 1), (2, 3), (2, 5), (3, 0), (3, 4), (4, 2), (5, 1), (5, 4)}
private def ord6 : List (Imo2022P6.Cell 6) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (1, 4), (3, 2), (1, 5), (2, 4), (3, 1), (3, 3), (0, 5), (4, 1), (4, 3), (4, 0), (4, 4), (5, 3), (5, 0), (4, 5), (5, 2), (3, 5), (5, 5)]

private def S7 : Finset (Imo2022P6.Cell 7) := {(0, 0), (0, 2), (0, 4), (1, 6), (2, 1), (2, 3), (2, 5), (3, 0), (3, 4), (4, 2), (4, 6), (5, 1), (5, 4), (6, 0), (6, 3), (6, 6)}
private def ord7 : List (Imo2022P6.Cell 7) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (1, 4), (3, 2), (1, 5), (2, 4), (3, 1), (3, 3), (0, 5), (4, 1), (4, 3), (0, 6), (4, 0), (4, 4), (5, 3), (5, 0), (4, 5), (5, 2), (3, 5), (5, 5), (6, 2), (3, 6), (5, 6), (6, 5), (6, 1), (2, 6), (6, 4)]

private def S8 : Finset (Imo2022P6.Cell 8) := {(0, 0), (0, 2), (0, 4), (0, 7), (1, 6), (2, 1), (2, 3), (2, 5), (3, 0), (3, 4), (3, 7), (4, 2), (4, 6), (5, 1), (5, 4), (6, 0), (6, 3), (6, 6), (7, 2), (7, 5)}
private def ord8 : List (Imo2022P6.Cell 8) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (1, 4), (3, 2), (1, 5), (2, 4), (3, 1), (3, 3), (0, 5), (4, 1), (4, 3), (0, 6), (4, 0), (4, 4), (5, 3), (5, 0), (4, 5), (5, 2), (3, 5), (5, 5), (6, 2), (3, 6), (5, 6), (6, 5), (6, 1), (2, 6), (5, 7), (6, 4), (7, 1), (2, 7), (4, 7), (6, 7), (7, 4), (7, 0), (1, 7), (7, 7), (7, 3), (7, 6)]

private def S9 : Finset (Imo2022P6.Cell 9) := {(0, 0), (0, 2), (0, 4), (0, 7), (1, 6), (2, 1), (2, 3), (2, 5), (2, 8), (3, 0), (3, 4), (3, 7), (4, 2), (4, 6), (5, 1), (5, 4), (5, 8), (6, 0), (6, 3), (6, 6), (7, 2), (7, 5), (7, 8), (8, 0), (8, 3), (8, 6)}
private def ord9 : List (Imo2022P6.Cell 9) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (1, 4), (3, 2), (1, 5), (2, 4), (3, 1), (3, 3), (0, 5), (4, 1), (4, 3), (0, 6), (4, 0), (4, 4), (5, 3), (5, 0), (4, 5), (5, 2), (3, 5), (5, 5), (6, 2), (3, 6), (5, 6), (6, 5), (6, 1), (2, 6), (5, 7), (6, 4), (7, 1), (2, 7), (4, 7), (6, 7), (7, 4), (7, 0), (8, 1), (1, 7), (4, 8), (6, 8), (7, 7), (7, 3), (8, 4), (8, 2), (1, 8), (3, 8), (7, 6), (8, 7), (8, 5), (0, 8), (8, 8)]

private def S10 : Finset (Imo2022P6.Cell 10) := {(0, 0), (0, 2), (0, 4), (0, 7), (0, 9), (1, 6), (2, 1), (2, 3), (2, 5), (2, 8), (3, 0), (3, 4), (3, 7), (3, 9), (4, 2), (4, 6), (5, 1), (5, 4), (5, 8), (6, 0), (6, 3), (6, 6), (6, 9), (7, 2), (7, 5), (7, 8), (8, 0), (8, 3), (8, 6), (9, 2), (9, 5), (9, 8)}
private def ord10 : List (Imo2022P6.Cell 10) := [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0), (1, 3), (2, 2), (0, 3), (1, 4), (3, 2), (1, 5), (2, 4), (3, 1), (3, 3), (0, 5), (4, 1), (4, 3), (0, 6), (4, 0), (4, 4), (5, 3), (5, 0), (4, 5), (5, 2), (3, 5), (5, 5), (6, 2), (3, 6), (5, 6), (6, 5), (6, 1), (2, 6), (5, 7), (6, 4), (7, 1), (2, 7), (4, 7), (6, 7), (7, 4), (7, 0), (8, 1), (1, 7), (4, 8), (6, 8), (7, 7), (7, 3), (8, 4), (8, 2), (9, 1), (1, 8), (3, 8), (4, 9), (7, 6), (8, 7), (8, 5), (9, 4), (9, 0), (0, 8), (1, 9), (5, 9), (8, 8), (9, 7), (9, 3), (2, 9), (8, 9), (9, 6), (7, 9), (9, 9)]
theorem cert_all :
∀ (n : ℕ), 1 ≤ n → n ≤ 10 → ∃ (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)), ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n))) (c : Imo2022P6.Cell (n)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) ∧ (n = 10 → ((∀ i j : Fin (n), (i : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((j : ℕ) + 3 < n ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true))) ∧ (∀ i j : Fin (n), (j : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((i : ℕ) + 3 < n ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true))))) := by
  intro n h1 h10
  interval_cases n
  · refine ⟨S1, ord1, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord1 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S2, ord2, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord2 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S3, ord3, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord3 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S4, ord4, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord4 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S5, ord5, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord5 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S6, ord6, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord6 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S7, ord7, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord7 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S8, ord8, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord8 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S9, ord9, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord9 ?_⟩ <;> decide
    · intro h
      exact absurd h (by decide)
  · refine ⟨S10, ord10, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, c4_of_filter_len ord10 ?_⟩ <;> decide
    · intro _
      refine ⟨?_, ?_⟩ <;> decide

end Submission.Obl.base_certs

open Submission.Obl.base_certs

theorem Submission.base_certs :
∀ (n : ℕ), 1 ≤ n → n ≤ 10 → ∃ (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)), ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n))) (c : Imo2022P6.Cell (n)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) ∧ (n = 10 → ((∀ i j : Fin (n), (i : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((j : ℕ) + 3 < n ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true))) ∧ (∀ i j : Fin (n), (j : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((i : ℕ) + 3 < n ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true))))) := cert_all
