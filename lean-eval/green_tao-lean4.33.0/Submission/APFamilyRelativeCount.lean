import Submission.APFamilyVarnavides
import Submission.GeneralizedVonNeumann

namespace Submission.APFamilyRelativeCount

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APFamilyVarnavides
open Submission.Varnavides
open Submission.GeneralizedVonNeumann

def familyRelativeBudget (rank : ℕ) : ComplexityBudget :=
  { apLinearFormsBudget (rank + 2) with
    correlationTermCount := rank + 2 }

theorem exists_positive_nontrivial_count_parameters
    (rank : ℕ) (hRank : 0 < rank) {density : ℝ}
    (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∃ modulusThreshold : ℕ, ∃ errorThreshold : ℝ, 0 < errorThreshold ∧
      ∀ (modulus : ℕ) [Fact modulus.Prime], modulusThreshold < modulus →
      ∀ {error : ℝ} {majorant sparse : ZMod modulus → ℝ},
        IsPseudorandomWithin (rank + 2) (familyRelativeBudget rank)
          error modulus (Fact.out : modulus.Prime).pos majorant →
        error ≤ errorThreshold →
        (∀ value, 0 ≤ sparse value) →
        (∀ value, sparse value ≤ majorant value) →
        density ≤ zmodAverage (Fact.out : modulus.Prime).pos sparse →
        0 < nontrivialWeightedProgressionCount
          (Fact.out : modulus.Prime).pos (rank + 2) sparse := by
  obtain ⟨sparseThreshold, lowerBound, errorThreshold, hLowerBound,
      hErrorThreshold, hSparseLower⟩ :=
    exists_sparseProgressionCount_parameters rank hRank hDensity hDensityUpper
  let lengthReal : ℝ := rank + 2
  let diagonalRatio := lengthReal ^ 2 / lowerBound
  let diagonalThreshold := ⌈diagonalRatio ^ 2⌉₊
  let modulusThreshold := max sparseThreshold diagonalThreshold
  refine ⟨modulusThreshold, errorThreshold, hErrorThreshold, ?_⟩
  intro modulus _inst hModulus error majorant sparse hPseudorandom hError
    hSparseNonnegative hSparseMajorized hSparseMean
  have hSparseThreshold : sparseThreshold < modulus :=
    (le_max_left _ _).trans_lt hModulus
  have hDiagonalThreshold : diagonalThreshold < modulus :=
    (le_max_right _ _).trans_lt hModulus
  have hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant := by
    apply hPseudorandom.linear_forms.mono
    exact {
      variableCount := le_rfl
      formCount := le_rfl
      coefficientBound := le_rfl
      correlationTermCount := by simp [familyRelativeBudget, apLinearFormsBudget]
      momentOrder := le_rfl
      momentValueBound := le_rfl
    }
  have hWeightedLower := hSparseLower modulus hSparseThreshold
    hPseudorandom.error_nonnegative hError hPseudorandom.majorant_nonnegative
    hLinearForms hSparseNonnegative hSparseMajorized hSparseMean
  have hModulusReal : (0 : ℝ) < modulus := by exact_mod_cast (Fact.out : modulus.Prime).pos
  have hSqrtPositive : 0 < Real.sqrt modulus := Real.sqrt_pos.2 hModulusReal
  have hSqrtSquare : Real.sqrt (modulus : ℝ) ^ 2 = modulus :=
    Real.sq_sqrt hModulusReal.le
  have hRatioNonnegative : 0 ≤ diagonalRatio := by
    dsimp only [diagonalRatio, lengthReal]
    positivity
  have hRatioSquare : diagonalRatio ^ 2 < (modulus : ℝ) := by
    calc
      diagonalRatio ^ 2 ≤ (diagonalThreshold : ℕ) := by
        dsimp only [diagonalThreshold]
        exact Nat.le_ceil (diagonalRatio ^ 2)
      _ < modulus := by exact_mod_cast hDiagonalThreshold
  have hRatioSqrt : diagonalRatio < Real.sqrt modulus := by
    apply (sq_lt_sq₀ hRatioNonnegative hSqrtPositive.le).mp
    simpa only [hSqrtSquare] using hRatioSquare
  have hDiagonalFraction : lengthReal ^ 2 / Real.sqrt modulus < lowerBound := by
    apply (div_lt_iff₀ hSqrtPositive).2
    have hRatioExpanded : lengthReal ^ 2 < Real.sqrt modulus * lowerBound := by
      exact (div_lt_iff₀ hLowerBound).mp hRatioSqrt
    simpa only [mul_comm] using hRatioExpanded
  have hDiagonal := diagonalProgressionContribution_le
    (Fact.out : modulus.Prime).pos hPseudorandom
    (show rank + 2 ≤ (familyRelativeBudget rank).correlationTermCount by
      simp [familyRelativeBudget]) hSparseNonnegative hSparseMajorized
  have hDiagonalSmall : diagonalProgressionContribution
      (Fact.out : modulus.Prime).pos (rank + 2) sparse < lowerBound := by
    exact hDiagonal.trans_lt (by
      simpa only [lengthReal, Nat.cast_add, Nat.cast_ofNat] using hDiagonalFraction)
  rw [weightedProgressionCount_eq_diagonal_add_nontrivial
    (Fact.out : modulus.Prime).pos sparse] at hWeightedLower
  linarith

end

end Submission.APFamilyRelativeCount
