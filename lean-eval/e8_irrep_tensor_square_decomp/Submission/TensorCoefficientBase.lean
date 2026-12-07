import Submission.TensorRecurrenceData
import Mathlib.Data.Multiset.Fold

namespace Submission.TensorCoefficientCertificate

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

def addSparseTerm (row : Array Int) (term : SparseTerm) : Array Int :=
  row.setIfInBounds term.1 (row[term.1]! + term.2)

theorem addSparseTerm_size (row : Array Int) (term : SparseTerm) :
    (addSparseTerm row term).size = row.size := by
  simp [addSparseTerm]

theorem addSparseTerm_eq_of_size_le (row : Array Int)
    (term : SparseTerm) (h : row.size ≤ term.1) :
    addSparseTerm row term = row := by
  exact Array.setIfInBounds_eq_of_size_le h

theorem addSparseTerm_get (row : Array Int) (hsize : row.size = 40)
    (term : SparseTerm) (j : Fin 40) :
    (addSparseTerm row term)[j.val]! =
      row[j.val]! + termValue j term := by
  by_cases htj : term.1 = j.val
  · rcases term with ⟨i, value⟩
    simp only at htj
    subst i
    have hjlt : j.val < row.size := by omega
    simp [addSparseTerm, termValue, hjlt]
  · rw [addSparseTerm, ← Array.set!_eq_setIfInBounds,
      Array.getElem!_set!_ne _ _ _ _ htj]
    simp [termValue, htj]

theorem addSparseTerm_comm :
    RightCommutative addSparseTerm := by
  apply RightCommutative.mk
  rintro row ⟨i, x⟩ ⟨j, y⟩
  by_cases hi : i < row.size
  · by_cases hj : j < row.size
    · by_cases hij : i = j
      · subst j
        unfold addSparseTerm
        have hgetx :
            (row.setIfInBounds i (row[i]! + x))[i]! =
              row[i]! + x := by
          rw [← Array.set!_eq_setIfInBounds,
            Array.getElem!_set!_self _ _ _ hi]
        have hgety :
            (row.setIfInBounds i (row[i]! + y))[i]! =
              row[i]! + y := by
          rw [← Array.set!_eq_setIfInBounds,
            Array.getElem!_set!_self _ _ _ hi]
        rw [hgetx, hgety]
        rw [Array.setIfInBounds_setIfInBounds,
          Array.setIfInBounds_setIfInBounds]
        apply congrArg (row.setIfInBounds i)
        ring
      · unfold addSparseTerm
        have hji : j ≠ i := Ne.symm hij
        have hgetj :
            (row.setIfInBounds i (row[i]! + x))[j]! =
              row[j]! := by
          rw [← Array.set!_eq_setIfInBounds,
            Array.getElem!_set!_ne _ _ _ _ hij]
        have hgeti :
            (row.setIfInBounds j (row[j]! + y))[i]! =
              row[i]! := by
          rw [← Array.set!_eq_setIfInBounds,
            Array.getElem!_set!_ne _ _ _ _ hji]
        rw [hgetj, hgeti]
        exact Array.setIfInBounds_comm _ _ hij
    · have hjle : row.size ≤ j := Nat.le_of_not_gt hj
      have hjle' : (addSparseTerm row (i, x)).size ≤ j := by
        rw [addSparseTerm_size]
        exact hjle
      have hzero :
          addSparseTerm row (j, y) = row :=
        addSparseTerm_eq_of_size_le row (j, y) hjle
      have houter :
          addSparseTerm (addSparseTerm row (i, x)) (j, y) =
            addSparseTerm row (i, x) :=
        addSparseTerm_eq_of_size_le
          (addSparseTerm row (i, x)) (j, y) hjle'
      calc
        addSparseTerm (addSparseTerm row (i, x)) (j, y) =
            addSparseTerm row (i, x) := houter
        _ = addSparseTerm (addSparseTerm row (j, y)) (i, x) :=
          (congrArg (fun r => addSparseTerm r (i, x)) hzero).symm
  · have hile : row.size ≤ i := Nat.le_of_not_gt hi
    have hile' : (addSparseTerm row (j, y)).size ≤ i := by
      rw [addSparseTerm_size]
      exact hile
    have hzero :
        addSparseTerm row (i, x) = row :=
      addSparseTerm_eq_of_size_le row (i, x) hile
    have houter :
        addSparseTerm (addSparseTerm row (j, y)) (i, x) =
          addSparseTerm row (j, y) :=
      addSparseTerm_eq_of_size_le
        (addSparseTerm row (j, y)) (i, x) hile'
    calc
      addSparseTerm (addSparseTerm row (i, x)) (j, y) =
          addSparseTerm row (j, y) :=
        congrArg (fun r => addSparseTerm r (j, y)) hzero
      _ = addSparseTerm (addSparseTerm row (j, y)) (i, x) :=
        houter.symm

local instance addSparseTermRightCommutative :
    RightCommutative addSparseTerm :=
  addSparseTerm_comm

def coefficientRow (d : Fin 40) : Array Int :=
  Multiset.foldl addSparseTerm (Array.replicate 40 0)
    (coefficientTerms d)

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

theorem foldl_addSparseTerm_get (terms : Multiset SparseTerm)
    (row : Array Int) (hsize : row.size = 40) (j : Fin 40) :
    (Multiset.foldl addSparseTerm row terms)[j.val]! =
      row[j.val]! + (terms.map (termValue j)).sum := by
  induction terms using Multiset.induction_on generalizing row with
  | empty => simp
  | @cons term terms ih =>
      rw [Multiset.foldl_cons,
        ih (addSparseTerm row term)
          (by rw [addSparseTerm_size]; exact hsize),
        addSparseTerm_get row hsize term j]
      simp only [Multiset.map_cons, Multiset.sum_cons]
      ring

theorem coefficientRow_get (d j : Fin 40) :
    (coefficientRow d)[j.val]! = coefficient d j := by
  rw [coefficientRow,
    foldl_addSparseTerm_get (coefficientTerms d)
      (Array.replicate 40 0) (by simp) j,
    coefficientTerms_sum]
  simp

abbrev RowStatement (d : Fin 40) : Prop :=
  coefficientRow d = recurrenceCoefficientMatrix[d.val]!

abbrev TriangularStatement (d : Fin 40) : Prop :=
  ∀ j : Fin 40,
    (recurrenceCoefficientMatrix[d.val]!)[j.val]! ≠ 0 →
      casimir d < casimir j

end Submission.TensorCoefficientCertificate
