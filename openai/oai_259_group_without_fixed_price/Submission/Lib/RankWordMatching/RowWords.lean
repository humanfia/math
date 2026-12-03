/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Words
import Submission.Lib.FixedPriceRankInfrastructure.RelativeRows

/-! The signed versions of rows, and their short complements. -/

namespace Submission.Lib.RankWordMatching

open Submission.Lib.FixedPriceRankInfrastructure

variable {n : ℕ}

/-- A row read in its positive direction, in the original alphabet. -/
def rowWord (c : Fin n → Fin 100 → Fin n) (t : Fin n) : Word (Fin n) :=
  List.ofFn (fun i : Fin 100 => (c t i, true))

@[simp] theorem length_rowWord (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    (rowWord c t).length = 100 := by simp only [rowWord, List.length_ofFn]

@[simp] theorem value_rowWord_free (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    value FreeGroup.of (rowWord c t) = rowRelator c t := by
  simp only [value, rowWord, rowRelator, List.map_ofFn]
  rfl

theorem value_rowWord (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) (rowWord c t) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rowRelations c) (Set.mem_range_self t)
  unfold value rowWord
  rw [List.map_ofFn]
  change (List.ofFn (fun i : Fin 100 => PresentedGroup.of (c t i))).prod = 1
  simpa only [rowRelator, map_list_prod, List.map_ofFn, Function.comp_def,
    PresentedGroup.of] using h

theorem nodup_rowWord_indices (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (hi : Function.Injective (c t)) : ((rowWord c t).map Prod.fst).Nodup := by
  simpa only [rowWord, List.map_ofFn, Function.comp_def] using List.nodup_ofFn.mpr hi

theorem rowWord_indices_toFinset (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    ((rowWord c t).map Prod.fst).toFinset = rowColumns c t := by
  simp only [rowWord, List.map_ofFn]
  ext v
  simp only [List.mem_toFinset, List.mem_ofFn, rowColumns, Finset.mem_image,
    Finset.mem_univ, true_and]
  rfl

theorem exterior_rowWord_length (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
    (t : Fin n) (hi : Function.Injective (c t)) :
    (exterior A (rowWord c t)).length = (rowColumns c t \ A).card := by
  have hn := nodup_exterior_indices A (rowWord c t) (nodup_rowWord_indices c t hi)
  have he : ((exterior A (rowWord c t)).map Prod.fst).toFinset = rowColumns c t \ A := by
    ext v
    simp only [exterior, rowWord, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_ofFn, rowColumns, Finset.mem_sdiff,
      Finset.mem_image, Finset.mem_univ, true_and]
    aesop
  rw [← he, List.toFinset_card_of_nodup hn, List.length_map]

/-- A row may be read in either direction and started at any original
letter position. -/
def orientedRow (c : Fin n → Fin 100 → Fin n) (t : Fin n) (positive : Bool)
    (start : ℕ) : Word (Fin n) :=
  (if positive then rowWord c t else inverseWord (rowWord c t)).rotate start

@[simp] theorem length_orientedRow (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (positive : Bool) (start : ℕ) :
    (orientedRow c t positive start).length = 100 := by
  cases positive <;> simp [orientedRow]

theorem exterior_orientedRow_length (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (t : Fin n) (hi : Function.Injective (c t))
    (positive : Bool) (start : ℕ) :
    (exterior A (orientedRow c t positive start)).length = (rowColumns c t \ A).card := by
  unfold orientedRow
  rw [length_exterior_rotate]
  cases positive <;> simp [exterior_inverseWord, exterior_rowWord_length c A t hi]

theorem nodup_orientedRow_indices (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (hi : Function.Injective (c t)) (positive : Bool) (start : ℕ) :
    ((orientedRow c t positive start).map Prod.fst).Nodup := by
  have hn := nodup_rowWord_indices c t hi
  cases positive <;> simp [orientedRow, List.map_rotate, inverseWord,
    List.map_map, inverseLetter, Function.comp_def, List.map_reverse, hn]

theorem value_orientedRow (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (positive : Bool) (start : ℕ) :
    value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c))
      (orientedRow c t positive start) = 1 := by
  let w := if positive then rowWord c t else inverseWord (rowWord c t)
  have hw : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) w = 1 := by
    cases positive <;> simp [w, value_rowWord]
  change value _ (w.rotate start) = 1
  rw [List.rotate_eq_drop_append_take_mod]
  apply value_rotate_of_value_eq_one
  simpa only [List.take_append_drop] using hw

theorem value_orientedRow_of_value_eq_one {G : Type*} [Group G]
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (x : Fin n → G)
    (hrow : value x (rowWord c t) = 1) (positive : Bool) (start : ℕ) :
    value x (orientedRow c t positive start) = 1 := by
  let w := if positive then rowWord c t else inverseWord (rowWord c t)
  have hw : value x w = 1 := by cases positive <;> simp [w, hrow]
  change value x (w.rotate start) = 1
  rw [List.rotate_eq_drop_append_take_mod]
  apply value_rotate_of_value_eq_one
  simpa only [List.take_append_drop] using hw

/-- The short replacement for a proper interval of an oriented row. -/
theorem orientedRow_interval_shortening (c : Fin n → Fin 100 → Fin n)
    (t : Fin n) (positive : Bool) (start : ℕ) (a q b : Word (Fin n))
    (hrow : orientedRow c t positive start = a ++ q ++ b)
    (hlong : 88 ≤ q.length) (hproper : q.length < 100) :
    ∃ z : Word (Fin n), 1 ≤ z.length ∧ z.length ≤ 12 ∧
      value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) z =
        value PresentedGroup.of q := by
  refine ⟨inverseWord (b ++ a), ?_, ?_, ?_⟩
  · exact (short_complement a q b (by rw [← hrow, length_orientedRow]) hlong hproper).1
  · exact (short_complement a q b (by rw [← hrow, length_orientedRow]) hlong hproper).2
  · exact value_interval_complement _ a q b (by rw [← hrow]; exact value_orientedRow c t positive start)

theorem orientedRow_interval_shortening_of_value_eq_one {G : Type*} [Group G]
    (c : Fin n → Fin 100 → Fin n) (t : Fin n) (x : Fin n → G)
    (hrel : value x (rowWord c t) = 1)
    (positive : Bool) (start : ℕ) (a q b : Word (Fin n))
    (hrow : orientedRow c t positive start = a ++ q ++ b)
    (hlong : 88 ≤ q.length) (hproper : q.length < 100) :
    ∃ z : Word (Fin n), 1 ≤ z.length ∧ z.length ≤ 12 ∧ value x z = value x q := by
  refine ⟨inverseWord (b ++ a), ?_, ?_, ?_⟩
  · exact (short_complement a q b (by rw [← hrow, length_orientedRow]) hlong hproper).1
  · exact (short_complement a q b (by rw [← hrow, length_orientedRow]) hlong hproper).2
  · exact value_interval_complement x a q b (by
      rw [← hrow]
      exact value_orientedRow_of_value_eq_one c t x hrel positive start)

end Submission.Lib.RankWordMatching
