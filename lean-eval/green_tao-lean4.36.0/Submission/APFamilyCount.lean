import Submission.APHybridDiscrepancy
import Submission.APBoundedCut

noncomputable section

open scoped BigOperators

namespace Submission.APFamilyCount

open Finset
open Submission.FiniteAverage
open Submission.Transference
open Submission.GeneralizedVonNeumann
open Submission.CutConvolutionClosure
open Submission.ClosedTestDenseModel
open Submission.APBoundedCut

def familyAPProduct {length modulus : ℕ}
    (functions : Fin length → ZMod modulus → ℝ)
    (start step : ZMod modulus) : ℝ :=
  ∏ index : Fin length,
    functions index (start + (index.val : ZMod modulus) * step)

noncomputable def familyAPCount {length modulus : ℕ} (hModulus : 0 < modulus)
    (functions : Fin length → ZMod modulus → ℝ) : ℝ :=
  zmodProductAverage hModulus (familyAPProduct functions)

def familyHybridFunctions {length modulus : ℕ} (cut : ℕ)
    (sparse model : Fin length → ZMod modulus → ℝ) :
    Fin length → ZMod modulus → ℝ :=
  fun index => if index.val < cut then model index else sparse index

noncomputable def familyHybridAPCount {length modulus : ℕ} (hModulus : 0 < modulus)
    (cut : ℕ) (sparse model : Fin length → ZMod modulus → ℝ) : ℝ :=
  familyAPCount hModulus (familyHybridFunctions cut sparse model)

lemma familyHybridFunctions_zero {length modulus : ℕ}
    (sparse model : Fin length → ZMod modulus → ℝ) :
    familyHybridFunctions 0 sparse model = sparse := by
  funext index value
  simp [familyHybridFunctions]

lemma familyHybridFunctions_length {length modulus : ℕ}
    (sparse model : Fin length → ZMod modulus → ℝ) :
    familyHybridFunctions length sparse model = model := by
  funext index value
  simp [familyHybridFunctions, index.isLt]

lemma familyHybridAPCount_zero {length modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model : Fin length → ZMod modulus → ℝ) :
    familyHybridAPCount hModulus 0 sparse model = familyAPCount hModulus sparse := by
  rw [familyHybridAPCount, familyHybridFunctions_zero]

lemma familyHybridAPCount_length {length modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model : Fin length → ZMod modulus → ℝ) :
    familyHybridAPCount hModulus length sparse model = familyAPCount hModulus model := by
  rw [familyHybridAPCount, familyHybridFunctions_length]

lemma familyHybridFunctions_succ_of_ne {length modulus cut : ℕ}
    (hCut : cut < length) (sparse model : Fin length → ZMod modulus → ℝ)
    (index : Fin length) (hIndex : index ≠ ⟨cut, hCut⟩) :
    familyHybridFunctions (cut + 1) sparse model index =
      familyHybridFunctions cut sparse model index := by
  have hValue : index.val ≠ cut := by
    intro hEqual
    exact hIndex (Fin.ext hEqual)
  by_cases hBefore : index.val < cut
  · simp [familyHybridFunctions, hBefore, show index.val < cut + 1 by omega]
  · have hAfter : cut + 1 ≤ index.val := by omega
    simp [familyHybridFunctions, hBefore, show ¬index.val < cut + 1 by omega]

lemma familyAPProduct_hybrid_succ {length modulus cut : ℕ} (hCut : cut < length)
    (sparse model : Fin length → ZMod modulus → ℝ)
    (start step : ZMod modulus) :
    familyAPProduct (familyHybridFunctions cut sparse model) start step -
        familyAPProduct (familyHybridFunctions (cut + 1) sparse model) start step =
      (sparse ⟨cut, hCut⟩ (start + (cut : ZMod modulus) * step) -
          model ⟨cut, hCut⟩ (start + (cut : ZMod modulus) * step)) *
        ∏ index ∈ (Finset.univ : Finset (Fin length)).erase ⟨cut, hCut⟩,
          familyHybridFunctions cut sparse model index
            (start + (index.val : ZMod modulus) * step) := by
  let coordinate : Fin length := ⟨cut, hCut⟩
  let point : Fin length → ZMod modulus := fun index =>
    start + (index.val : ZMod modulus) * step
  let rest := ∏ index ∈ (Finset.univ : Finset (Fin length)).erase coordinate,
    familyHybridFunctions cut sparse model index (point index)
  have hCurrent : familyAPProduct (familyHybridFunctions cut sparse model) start step =
      rest * sparse coordinate (point coordinate) := by
    rw [familyAPProduct, ← Finset.prod_erase_mul Finset.univ
      (fun index => familyHybridFunctions cut sparse model index (point index))
      (Finset.mem_univ coordinate)]
    simp [rest, coordinate, point, familyHybridFunctions]
  have hRest :
      (∏ index ∈ (Finset.univ : Finset (Fin length)).erase coordinate,
        familyHybridFunctions (cut + 1) sparse model index (point index)) = rest := by
    apply Finset.prod_congr rfl
    intro index hIndex
    rw [familyHybridFunctions_succ_of_ne hCut sparse model index
      (Finset.ne_of_mem_erase hIndex)]
  have hNext : familyAPProduct (familyHybridFunctions (cut + 1) sparse model)
      start step = rest * model coordinate (point coordinate) := by
    rw [familyAPProduct, ← Finset.prod_erase_mul Finset.univ
      (fun index => familyHybridFunctions (cut + 1) sparse model index (point index))
      (Finset.mem_univ coordinate)]
    rw [hRest]
    simp [coordinate, point, familyHybridFunctions]
  rw [hCurrent, hNext]
  simp only [rest, coordinate, point]
  ring

lemma familyHybridFunction_recenter {length modulus cut : ℕ} (hCut : cut < length)
    (sparse model : Fin length → ZMod modulus → ℝ)
    (value step : ZMod modulus) (index : Fin length) :
    familyHybridFunctions cut sparse model index
        (value - (cut : ZMod modulus) * step + (index.val : ZMod modulus) * step) =
      familyHybridFunctions cut sparse model index
        (value + apOffset (⟨cut, hCut⟩ : Fin length) index * step) := by
  congr 1
  simp only [apOffset, apOffsetInt]
  push_cast
  ring

lemma familyHybridAPDifference_as_dual {length modulus cut : ℕ}
    (hModulus : 0 < modulus) (hCut : cut < length)
    (sparse model : Fin length → ZMod modulus → ℝ) :
    familyHybridAPCount hModulus cut sparse model -
        familyHybridAPCount hModulus (cut + 1) sparse model =
      zmodAverage hModulus fun value =>
        (sparse ⟨cut, hCut⟩ value - model ⟨cut, hCut⟩ value) *
          dualAP hModulus (⟨cut, hCut⟩ : Fin length)
            (familyHybridFunctions cut sparse model) value := by
  rw [familyHybridAPCount, familyHybridAPCount, familyAPCount, familyAPCount,
    ← zmodProductAverage_sub]
  rw [show (fun start step =>
      familyAPProduct (familyHybridFunctions cut sparse model) start step -
        familyAPProduct (familyHybridFunctions (cut + 1) sparse model) start step) =
      (fun start step =>
        (sparse ⟨cut, hCut⟩ (start + (cut : ZMod modulus) * step) -
          model ⟨cut, hCut⟩ (start + (cut : ZMod modulus) * step)) *
        ∏ index ∈ (Finset.univ : Finset (Fin length)).erase ⟨cut, hCut⟩,
          familyHybridFunctions cut sparse model index
            (start + (index.val : ZMod modulus) * step)) by
    funext start step
    exact familyAPProduct_hybrid_succ hCut sparse model start step]
  rw [zmodProductAverage_recenter hModulus
    (fun step => (cut : ZMod modulus) * step)]
  unfold zmodProductAverage dualAP
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [← zmodAverage_smul]
  apply congrArg (zmodAverage hModulus)
  funext step
  simp only [sub_add_cancel]
  congr 1
  apply Finset.prod_congr rfl
  intro index _hIndex
  exact familyHybridFunction_recenter hCut sparse model value step index

lemma familyHybridFunctions_mem_Icc
    {length modulus cut : ℕ} {sparse model : Fin length → ZMod modulus → ℝ}
    (hSparse : ∀ index value, sparse index value ∈ Set.Icc (0 : ℝ) 1)
    (hModel : ∀ index value, model index value ∈ Set.Icc (0 : ℝ) 1) :
    ∀ index value,
      familyHybridFunctions (length := length) (modulus := modulus)
        cut sparse model index value ∈ Set.Icc (0 : ℝ) 1 := by
  intro index value
  by_cases hBefore : index.val < cut
  · simpa [familyHybridFunctions, hBefore] using hModel index value
  · simpa [familyHybridFunctions, hBefore] using hSparse index value

theorem familyAPCount_sub_le_of_discrepancy
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ} {tolerance : ℝ}
    (hSparse : ∀ index value, sparse index value ∈ Set.Icc (0 : ℝ) 1)
    (hModel : ∀ index value, model index value ∈ Set.Icc (0 : ℝ) 1)
    (hDiscrepancy : ∀ coordinate,
      TestDiscrepancy (Fact.out : modulus.Prime).pos
        (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
        (sparse coordinate) (model coordinate) tolerance) :
    |familyAPCount (Fact.out : modulus.Prime).pos sparse -
        familyAPCount (Fact.out : modulus.Prime).pos model| ≤
      (rank + 2 : ℕ) * tolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let hybrid : ℕ → ℝ := fun cut => familyHybridAPCount hModulus cut sparse model
  have hStep : ∀ cut ∈ Finset.range (rank + 2),
      |hybrid cut - hybrid (cut + 1)| ≤ tolerance := by
    intro cut hCut
    have hCutLength : cut < rank + 2 := Finset.mem_range.mp hCut
    let coordinate : Fin (rank + 2) := ⟨cut, hCutLength⟩
    have hTest : dualAP hModulus coordinate
        (familyHybridFunctions cut sparse model) ∈
        cutTestSet rank modulus hModulus := by
      rw [← apDual_eq_dualAP]
      exact apDual_mem_cutTestSet hRank hLengthModulus coordinate
        (familyHybridFunctions cut sparse model)
        (familyHybridFunctions_mem_Icc hSparse hModel)
    rw [familyHybridAPDifference_as_dual hModulus hCutLength]
    exact hDiscrepancy coordinate _ hTest
  have hTelescope :
      (∑ cut ∈ Finset.range (rank + 2), (hybrid cut - hybrid (cut + 1))) =
        familyAPCount hModulus sparse - familyAPCount hModulus model := by
    rw [Finset.sum_range_sub']
    exact congrArg₂ (· - ·)
      (familyHybridAPCount_zero hModulus sparse model)
      (familyHybridAPCount_length hModulus sparse model)
  rw [← hTelescope]
  calc
    |∑ cut ∈ Finset.range (rank + 2), (hybrid cut - hybrid (cut + 1))| ≤
        ∑ cut ∈ Finset.range (rank + 2), |hybrid cut - hybrid (cut + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _cut ∈ Finset.range (rank + 2), tolerance := by
      exact Finset.sum_le_sum fun cut hCut => hStep cut hCut
    _ = (rank + 2 : ℕ) * tolerance := by simp

end Submission.APFamilyCount
