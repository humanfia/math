import Submission.APFamilyDenseModel
import Submission.Varnavides

namespace Submission.APFamilyVarnavides

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APFamilyCount
open Submission.APFamilyDenseModel
open Submission.Varnavides

lemma familyAPCount_const_eq_weightedProgressionCount
    {length modulus : ℕ} (hModulus : 0 < modulus)
    (weight : ZMod modulus → ℝ) :
    familyAPCount hModulus (fun _ : Fin length => weight) =
      weightedProgressionCount hModulus length weight := by
  rfl

theorem exists_sparseProgressionCount_parameters
    (rank : ℕ) (hRank : 0 < rank) {density : ℝ}
    (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∃ modulusThreshold : ℕ, ∃ lowerBound errorThreshold : ℝ,
      0 < lowerBound ∧ 0 < errorThreshold ∧
      ∀ (modulus : ℕ) [Fact modulus.Prime], modulusThreshold < modulus →
      ∀ {error : ℝ} {majorant sparse : ZMod modulus → ℝ},
        0 ≤ error → error ≤ errorThreshold →
        (∀ value, 0 ≤ majorant value) →
        LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
          error modulus (Fact.out : modulus.Prime).pos majorant →
        (∀ value, 0 ≤ sparse value) →
        (∀ value, sparse value ≤ majorant value) →
        density ≤ zmodAverage (Fact.out : modulus.Prime).pos sparse →
        lowerBound ≤ weightedProgressionCount
          (Fact.out : modulus.Prime).pos (rank + 2) sparse := by
  have hLength : 2 ≤ rank + 2 := by omega
  have hHalfDensity : 0 < density / 2 := by positivity
  have hHalfDensityUpper : density / 2 ≤ 1 := by linarith
  obtain ⟨denseThreshold, denseLower, hDenseLower, hVarnavides⟩ :=
    bounded_weight_varnavides hLength hHalfDensity hHalfDensityUpper
  obtain ⟨errorThreshold, hErrorThreshold, hDenseModel⟩ :=
    exists_model_with_familyAPCount_close rank hRank hDensity
      (show 0 < denseLower / 2 by positivity)
  let modulusThreshold := max denseThreshold (rank + 2)
  let lowerBound := denseLower / 2
  refine ⟨modulusThreshold, lowerBound, errorThreshold, by positivity,
    hErrorThreshold, ?_⟩
  intro modulus _inst hModulus error majorant sparse hErrorNonnegative hError
    hMajorantNonnegative hLinearForms hSparseNonnegative hSparseMajorized hSparseMean
  have hDenseThreshold : denseThreshold < modulus :=
    (le_max_left _ _).trans_lt hModulus
  have hLengthModulus : rank + 2 < modulus :=
    (le_max_right _ _).trans_lt hModulus
  obtain ⟨model, hModelNonnegative, hModelBounded, hModelMean, hCountClose⟩ :=
    hDenseModel hLengthModulus hErrorNonnegative hError hMajorantNonnegative
      hLinearForms hSparseNonnegative hSparseMajorized hSparseMean
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  have hModelLower := hVarnavides modulus hDenseThreshold model hModelNonnegative
    hModelBounded hModelMean
  rw [familyAPCount_const_eq_weightedProgressionCount,
    familyAPCount_const_eq_weightedProgressionCount] at hCountClose
  dsimp only [lowerBound]
  rw [abs_le] at hCountClose
  linarith

end

end Submission.APFamilyVarnavides
