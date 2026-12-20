import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackOne__rigid_counts_inc
import Submission.Obl.SlackTwo__meet.Basic

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Inserting a cell into a chain

If the chain cells with row below a point `u` form a prefix of the chain (which is what `a = p`
gives, both sets being prefixes), then `(u, v)` can be inserted into the chain, producing a
chain one longer.  This contradicts the maximality of the chain lengths.
-/

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- Comparison of `Fin` values built from natural numbers. -/
theorem fin_lt_mk {k p q : ℕ} (hp : p < k) (hq : q < k) (h : p < q) :
    (⟨p, hp⟩ : Fin k) < ⟨q, hq⟩ := by
  rw [Fin.lt_iff_val_lt_val]
  simpa using h

/-- A downward closed finset of `Fin k` is the prefix of its own cardinality. -/
theorem downward_closed_eq_prefix {k : ℕ} {s : Finset (Fin k)}
    (hinit : ∀ i ∈ s, ∀ j : Fin k, j < i → j ∈ s) :
    s = Finset.univ.filter (fun i : Fin k => i.val < s.card) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    have hsub : Finset.Iio i ⊆ s := by
      intro j hj
      rw [Finset.mem_Iio] at hj
      exact hinit i hi j hj
    have hsub' : insert i (Finset.Iio i) ⊆ s := by
      intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hi
      · exact hsub hj
    have hcard := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem (by simp), Fin.card_Iio] at hcard
    omega
  · intro hi
    exact Submission.Obl.FoolingSlackOne__rigid_counts_inc.mem_of_lt_card hinit hi

/-- The insertion of `u` at the prefix position `a` into a strictly monotone family `f` is
strictly monotone. -/
theorem insert_mono {k : ℕ} {f : Fin k → Fin n} {u : Fin n} {a : ℕ}
    (hf : ∀ i j : Fin k, i < j → f i < f j) (ha : a ≤ k)
    (hfu : ∀ i : Fin k, f i < u ↔ i.val < a)
    (hfree : ∀ i : Fin k, f i ≠ u) :
    ∀ t t' : Fin (k+1), t < t' →
      (if ht : t.val < a then f ⟨t.val, by omega⟩
       else if he : t.val = a then u else f ⟨t.val - 1, by omega⟩) <
      (if ht : t'.val < a then f ⟨t'.val, by omega⟩
       else if he : t'.val = a then u else f ⟨t'.val - 1, by omega⟩) := by
  intro t t' hlt
  have hvv : t.val < t'.val := hlt
  -- a chain index at or beyond position `a` has value above `u`
  have hge : ∀ i : Fin k, a ≤ i.val → u < f i := by
    intro i hi
    have hnot : ¬ f i < u := by
      rw [hfu i]; omega
    exact lt_of_le_of_ne (by omega) (fun he => hfree i he.symm)
  by_cases ht : t.val < a
  · by_cases ht' : t'.val < a
    · rw [dif_pos ht, dif_pos ht']
      exact hf _ _ (fin_lt_mk _ _ (by omega))
    · by_cases he' : t'.val = a
      · rw [dif_pos ht, dif_neg ht', dif_pos he']
        exact (hfu _).mpr ht
      · rw [dif_pos ht, dif_neg ht', dif_neg he']
        have h1 : f ⟨t.val, by omega⟩ < u := (hfu _).mpr ht
        have hgei : a ≤ (⟨t'.val - 1, by omega⟩ : Fin k).val := by
          show a ≤ t'.val - 1; omega
        have h2 : u < f ⟨t'.val - 1, by omega⟩ := hge _ hgei
        exact lt_trans h1 h2
  · by_cases he : t.val = a
    · by_cases ht' : t'.val < a
      · omega
      · by_cases he' : t'.val = a
        · omega
        · rw [dif_neg ht, dif_pos he, dif_neg ht', dif_neg he']
          have hgei : a ≤ (⟨t'.val - 1, by omega⟩ : Fin k).val := by
            show a ≤ t'.val - 1; omega
          exact hge _ hgei
    · have htgt : a < t.val := by omega
      by_cases ht' : t'.val < a
      · omega
      · by_cases he' : t'.val = a
        · omega
        · rw [dif_neg ht, dif_neg he, dif_neg ht', dif_neg he']
          exact hf _ _ (fin_lt_mk _ _ (by omega))

/-- The insertion of `w` at the prefix position `a` into a strictly *decreasing* family `f`
(rows increasing, columns decreasing: `f j < f i` for `i < j`) is strictly decreasing. -/
theorem insert_mono_dec {k : ℕ} {f : Fin k → Fin n} {w : Fin n} {a : ℕ}
    (hf : ∀ i j : Fin k, i < j → f j < f i) (ha : a ≤ k)
    (hfw : ∀ i : Fin k, w < f i ↔ i.val < a)
    (hfree : ∀ i : Fin k, f i ≠ w) :
    ∀ t t' : Fin (k+1), t < t' →
      (if ht : t.val < a then f ⟨t.val, by omega⟩
       else if he : t.val = a then w else f ⟨t.val - 1, by omega⟩) >
      (if ht : t'.val < a then f ⟨t'.val, by omega⟩
       else if he : t'.val = a then w else f ⟨t'.val - 1, by omega⟩) := by
  intro t t' hlt
  have hvv : t.val < t'.val := hlt
  -- in the suffix (position at least `a`) the value is below `w`
  have hle : ∀ i : Fin k, a ≤ i.val → f i < w := by
    intro i hi
    have hnot : ¬ w < f i := by
      intro h
      have h2 : i.val < a := (hfw i).mp h
      omega
    exact lt_of_le_of_ne (by omega) (fun he => hfree i he)
  by_cases ht : t.val < a
  · by_cases ht' : t'.val < a
    · rw [dif_pos ht, dif_pos ht']
      exact hf _ _ (fin_lt_mk _ _ (by omega))
    · by_cases he' : t'.val = a
      · rw [dif_pos ht, dif_neg ht', dif_pos he']
        exact (hfw ⟨t.val, by omega⟩).mpr ht
      · rw [dif_pos ht, dif_neg ht', dif_neg he']
        have hv1 : (⟨t'.val - 1, by omega⟩ : Fin k).val = t'.val - 1 := rfl
        have h1 : f ⟨t'.val - 1, by omega⟩ < w := hle _ (by omega)
        have h2 : w < f ⟨t.val, by omega⟩ := (hfw _).mpr ht
        exact lt_trans h1 h2
  · by_cases he : t.val = a
    · by_cases ht' : t'.val < a
      · omega
      · by_cases he' : t'.val = a
        · omega
        · rw [dif_neg ht, dif_pos he, dif_neg ht', dif_neg he']
          have hv1 : (⟨t'.val - 1, by omega⟩ : Fin k).val = t'.val - 1 := rfl
          exact hle _ (by omega)
    · have htgt : a < t.val := by omega
      by_cases ht' : t'.val < a
      · omega
      · by_cases he' : t'.val = a
        · omega
        · rw [dif_neg ht, dif_neg he, dif_neg ht', dif_neg he']
          exact hf _ _ (fin_lt_mk _ _ (by omega))

/-- Inserting a cell into a strictly *decreasing* chain at the prefix position `a` gives a
strictly decreasing chain one longer. -/
theorem chain_insert_dec {k : ℕ} {row col : Fin k → Fin n} {u v : Fin n} {a : ℕ}
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col j < col i)
    (ha : a ≤ k)
    (hrowu : ∀ i : Fin k, row i < u ↔ i.val < a)
    (hcolu : ∀ i : Fin k, v < col i ↔ i.val < a)
    (hufree : ∀ i : Fin k, row i ≠ u) (hvfree : ∀ i : Fin k, col i ≠ v) :
    ∃ (row' col' : Fin (k+1) → Fin n),
      (∀ i j : Fin (k+1), i < j → row' i < row' j) ∧
      (∀ i j : Fin (k+1), i < j → col' j < col' i) := by
  classical
  let row' : Fin (k+1) → Fin n := fun t =>
    if ht : t.val < a then row ⟨t.val, by omega⟩
    else if he : t.val = a then u
    else row ⟨t.val - 1, by omega⟩
  let col' : Fin (k+1) → Fin n := fun t =>
    if ht : t.val < a then col ⟨t.val, by omega⟩
    else if he : t.val = a then v
    else col ⟨t.val - 1, by omega⟩
  refine ⟨row', col', ?_, ?_⟩
  · intro i j h
    exact insert_mono hrow ha hrowu hufree i j h
  · intro i j h
    exact insert_mono_dec hcol ha hcolu hvfree i j h

/-- Inserting a cell into a strictly monotone chain at the prefix position `a` gives a strictly
monotone chain one longer. -/
theorem chain_insert {k : ℕ} {row col : Fin k → Fin n} {u v : Fin n} {a : ℕ}
    (hrow : ∀ i j : Fin k, i < j → row i < row j)
    (hcol : ∀ i j : Fin k, i < j → col i < col j)
    (ha : a ≤ k)
    (hrowu : ∀ i : Fin k, row i < u ↔ i.val < a)
    (hcolu : ∀ i : Fin k, col i < v ↔ i.val < a)
    (hufree : ∀ i : Fin k, row i ≠ u) (hvfree : ∀ i : Fin k, col i ≠ v) :
    ∃ (row' col' : Fin (k+1) → Fin n),
      (∀ i j : Fin (k+1), i < j → row' i < row' j) ∧
      (∀ i j : Fin (k+1), i < j → col' i < col' j) := by
  classical
  let row' : Fin (k+1) → Fin n := fun t =>
    if ht : t.val < a then row ⟨t.val, by omega⟩
    else if he : t.val = a then u
    else row ⟨t.val - 1, by omega⟩
  let col' : Fin (k+1) → Fin n := fun t =>
    if ht : t.val < a then col ⟨t.val, by omega⟩
    else if he : t.val = a then v
    else col ⟨t.val - 1, by omega⟩
  refine ⟨row', col', ?_, ?_⟩
  · intro i j h
    exact insert_mono hrow ha hrowu hufree i j h
  · intro i j h
    exact insert_mono hcol ha hcolu hvfree i j h

end Submission.Obl.SlackTwo__meet
