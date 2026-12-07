import Mathlib.Tactic
import Mathlib.Data.Multiset.Fold

namespace Submission.CheckProbe

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev SparseTerm := Nat × Int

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

end Submission.CheckProbe
