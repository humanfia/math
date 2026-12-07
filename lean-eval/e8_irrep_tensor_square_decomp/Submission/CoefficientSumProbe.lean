import Submission.TensorRecurrenceData
import Mathlib.Data.Multiset.Fold

namespace Submission.CoefficientSumProbe

open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def coefficient (d j : Fin 40) : Int :=
  ∑ a ∈ HighestWeightData.positiveRoots,
    ∑ k ∈ Finset.range 16,
      if shiftedIndex d a k = some j then
        2 * shiftedValue d a (k + 1)
      else 0

abbrev SparseTerm := Nat × Int

def sparseContribution (d : Fin 40) (a : E8RootSystem.Index)
    (k : Nat) : Multiset SparseTerm :=
  match shiftedIndex d a k with
  | none => 0
  | some j => {(j, 2 * shiftedValue d a (k + 1))}

def coefficientTerms (d : Fin 40) : Multiset SparseTerm :=
  (Finset.range 16).1.bind fun k =>
    HighestWeightData.positiveRoots.1.bind fun a =>
      sparseContribution d a k

def termValue (j : Fin 40) (term : SparseTerm) : Int :=
  if term.1 = j.val then term.2 else 0

theorem sparseContribution_sum (d j : Fin 40)
    (a : E8RootSystem.Index) (k : Nat) :
    ((sparseContribution d a k).map (termValue j)).sum =
      if shiftedIndex d a k = some j.val then
        2 * shiftedValue d a (k + 1)
      else 0 := by
  cases hindex : shiftedIndex d a k with
  | none =>
      simp [sparseContribution, hindex]
  | some q =>
      by_cases hqj : q = j.val
      · subst q
        simp [sparseContribution, hindex, termValue]
      · simp [sparseContribution, hindex, termValue, hqj]

theorem map_bind_sum {α β : Type*} (s : Multiset α)
    (t : α → Multiset β) (f : β → Int) :
    ((s.bind t).map f).sum =
      (s.map fun a => ((t a).map f).sum).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind]

theorem coefficientTerms_sum (d j : Fin 40) :
    ((coefficientTerms d).map (termValue j)).sum =
      coefficient d j := by
  calc
    ((coefficientTerms d).map (termValue j)).sum =
        ((Finset.range 16).1.map fun k =>
          (HighestWeightData.positiveRoots.1.map fun a =>
            if shiftedIndex d a k = some j.val then
              2 * shiftedValue d a (k + 1)
            else 0).sum).sum := by
      rw [coefficientTerms, map_bind_sum]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro k _
      rw [map_bind_sum]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro a _
      exact sparseContribution_sum d j a k
    _ = ∑ k ∈ Finset.range 16,
          ∑ a ∈ HighestWeightData.positiveRoots,
            if shiftedIndex d a k = some j.val then
              2 * shiftedValue d a (k + 1)
            else 0 := rfl
    _ = ∑ a ∈ HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range 16,
            if shiftedIndex d a k = some j.val then
              2 * shiftedValue d a (k + 1)
            else 0 := by
      rw [Finset.sum_comm]
    _ = coefficient d j := rfl

end Submission.CoefficientSumProbe
