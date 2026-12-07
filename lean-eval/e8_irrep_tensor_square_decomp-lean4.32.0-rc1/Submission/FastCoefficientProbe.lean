import Submission.TensorRecurrenceData

namespace Submission.FastCoefficientProbe

open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def coefficient (d j : Fin 40) : Int :=
  ∑ a ∈ HighestWeightData.positiveRoots,
    ∑ k ∈ Finset.range 16,
      if shiftedIndex d a k = some j then
        2 * shiftedValue d a (k + 1)
      else 0

def termValue (d j : Fin 40)
    (term : E8RootSystem.Index × Nat) : Int :=
  if shiftedIndex d term.1 term.2 = some j.val then
    2 * shiftedValue d term.1 (term.2 + 1)
  else 0

def coefficientTerms : List (E8RootSystem.Index × Nat) :=
  positiveRootArray.toList.flatMap fun a =>
    (List.range 16).map fun k => (a, k)

def coefficientRow (d : Fin 40) : Array Int :=
  coefficientTerms.foldl (addRecurrenceTerm d)
    (Array.replicate 40 0)

theorem positiveRootArray_nodup :
    positiveRootArray.toList.Nodup := by
  decide

theorem positiveRootArray_toFinset :
    positiveRootArray.toList.toFinset =
      HighestWeightData.positiveRoots := by
  decide

theorem addRecurrenceTerm_size (d : Fin 40) (row : Array Int)
    (term : E8RootSystem.Index × Nat) :
    (addRecurrenceTerm d row term).size = row.size := by
  simp [addRecurrenceTerm]

theorem addRecurrenceTerm_get (d j : Fin 40) (row : Array Int)
    (hsize : row.size = 40)
    (term : E8RootSystem.Index × Nat) :
    (addRecurrenceTerm d row term)[j.val]! =
      row[j.val]! + termValue d j term := by
  rcases term with ⟨a, k⟩
  cases hindex : shiftedIndex d a k with
  | none =>
      simp [addRecurrenceTerm, termValue, hindex]
  | some q =>
      by_cases hqj : q = j.val
      · subst q
        have hjlt : j.val < row.size := by omega
        simp [addRecurrenceTerm, termValue, hindex, hjlt]
      · rw [addRecurrenceTerm, hindex,
          ← Array.set!_eq_setIfInBounds,
          Array.getElem!_set!_ne _ _ _ _ hqj]
        simp [termValue, hindex, hqj]

theorem foldl_addRecurrenceTerm_get (d j : Fin 40)
    (terms : List (E8RootSystem.Index × Nat))
    (row : Array Int) (hsize : row.size = 40) :
    (terms.foldl (addRecurrenceTerm d) row)[j.val]! =
      row[j.val]! + (terms.map (termValue d j)).sum := by
  induction terms generalizing row with
  | nil => simp
  | cons term terms ih =>
      rw [List.foldl_cons,
        ih (addRecurrenceTerm d row term)
          (by rw [addRecurrenceTerm_size]; exact hsize),
        addRecurrenceTerm_get d j row hsize term]
      simp only [List.map_cons, List.sum_cons]
      ring

theorem sum_map_flatMap {α β : Type*} (xs : List α)
    (ys : α → List β) (f : β → Int) :
    ((xs.flatMap ys).map f).sum =
      (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp [ih]

theorem range_sum_eq (f : Nat → Int) :
    ((List.range 16).map f).sum =
      ∑ k ∈ Finset.range 16, f k := by
  rw [← List.sum_toFinset f List.nodup_range]
  rfl

theorem coefficientTerms_sum (d j : Fin 40) :
    (coefficientTerms.map (termValue d j)).sum =
      coefficient d j := by
  calc
    (coefficientTerms.map (termValue d j)).sum =
        (positiveRootArray.toList.map fun a =>
          ((List.range 16).map fun k =>
            if shiftedIndex d a k = some j.val then
              2 * shiftedValue d a (k + 1)
            else 0).sum).sum := by
      rw [coefficientTerms, sum_map_flatMap]
      simp only [List.map_map, Function.comp_apply, termValue]
    _ = (positiveRootArray.toList.map fun a =>
          ∑ k ∈ Finset.range 16,
            if shiftedIndex d a k = some j.val then
              2 * shiftedValue d a (k + 1)
            else 0).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      exact range_sum_eq _
    _ = ∑ a ∈ HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range 16,
            if shiftedIndex d a k = some j.val then
              2 * shiftedValue d a (k + 1)
            else 0 := by
      rw [← List.sum_toFinset _ positiveRootArray_nodup,
        positiveRootArray_toFinset]
    _ = coefficient d j := rfl

theorem coefficientRow_get (d j : Fin 40) :
    (coefficientRow d)[j.val]! = coefficient d j := by
  rw [coefficientRow,
    foldl_addRecurrenceTerm_get d j coefficientTerms
      (Array.replicate 40 0) (by simp),
    coefficientTerms_sum]
  simp

end Submission.FastCoefficientProbe
