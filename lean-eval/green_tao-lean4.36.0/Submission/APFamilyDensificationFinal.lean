import Submission.APFamilyMonotone

namespace Submission.APFamilyDensificationFinal

noncomputable section

open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APFamilyCount
open Submission.APMaskedFamily
open Submission.APFamilyRecursiveBound
open Submission.APFamilyMonotone

theorem exists_fullFamily_countComparison
    (rank : ℕ) (hRank : 0 < rank) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ errorThreshold pairTolerance : ℝ,
      0 < errorThreshold ∧ 0 < pairTolerance ∧ pairTolerance ≤ 1 ∧
      ∀ {modulus : ℕ} [Fact modulus.Prime], rank + 2 < modulus →
      ∀ {error : ℝ} {majorant : ZMod modulus → ℝ}
        {sparse model : Fin (rank + 2) → ZMod modulus → ℝ},
        0 ≤ error → error ≤ errorThreshold →
        (∀ value, 0 ≤ majorant value) →
        LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
          error modulus (Fact.out : modulus.Prime).pos majorant →
        IsMaskedFamily (Fact.out : modulus.Prime).pos Finset.univ
          majorant sparse model pairTolerance →
        |familyAPCount (Fact.out : modulus.Prime).pos sparse -
          familyAPCount (Fact.out : modulus.Prime).pos model| ≤ tolerance := by
  obtain ⟨boxScale, hBoxScale, hBox⟩ :=
    exists_familyCountingBox_le rank (rank + 2) hTolerance
  let parameter := min boxScale 1
  have hParameter : 0 < parameter := by
    dsimp only [parameter]
    positivity
  have hParameterBox : parameter ≤ boxScale := min_le_left _ _
  have hParameterOne : parameter ≤ 1 := min_le_right _ _
  let power := 2 ^ (rank + 1)
  let coefficient := (2 : ℝ) ^ (power - 1) *
    (centeredBoxExpansionCount (rank + 2) : ℝ)
  have hCoefficient : 0 ≤ coefficient := by
    dsimp only [coefficient]
    positivity
  have hCoefficientDenominator : 0 < coefficient + 1 := by linarith
  let errorThreshold := min 1 (min parameter
    (min (parameter ^ 2 / 21) (parameter ^ power / (coefficient + 1))))
  have hErrorThreshold : 0 < errorThreshold := by
    dsimp only [errorThreshold]
    positivity
  refine ⟨errorThreshold, parameter, hErrorThreshold, hParameter, hParameterOne, ?_⟩
  intro modulus _inst hLengthModulus error majorant sparse model
    hErrorNonnegative hError hMajorantNonnegative hLinearForms hFamily
  have hThresholdOne : errorThreshold ≤ 1 := by
    exact min_le_left _ _
  have hThresholdParameter : errorThreshold ≤ parameter := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hThresholdSquare : errorThreshold ≤ parameter ^ 2 / 21 := by
    exact (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_left _ _)
  have hThresholdPower : errorThreshold ≤ parameter ^ power / (coefficient + 1) := by
    exact (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_right _ _)
  have hErrorOne : error ≤ 1 := hError.trans (hThresholdOne)
  have hErrorParameter : error ≤ parameter := hError.trans hThresholdParameter
  have hCapSquare : 21 * error ≤ parameter ^ 2 := by
    have hErrorSquare : error ≤ parameter ^ 2 / 21 := hError.trans hThresholdSquare
    linarith
  have hRatio : coefficient / (coefficient + 1) ≤ 1 := by
    apply (div_le_iff₀ hCoefficientDenominator).2
    linarith
  have hCoefficientFraction :
      coefficient * (parameter ^ power / (coefficient + 1)) ≤ parameter ^ power := by
    calc
      coefficient * (parameter ^ power / (coefficient + 1)) =
          (coefficient / (coefficient + 1)) * parameter ^ power := by ring
      _ ≤ 1 * parameter ^ power :=
        mul_le_mul_of_nonneg_right hRatio (by positivity)
      _ = parameter ^ power := one_mul _
  have hStrongPower : coefficient * error ≤ parameter ^ power := by
    calc
      coefficient * error ≤
          coefficient * (parameter ^ power / (coefficient + 1)) :=
        mul_le_mul_of_nonneg_left (hError.trans hThresholdPower) hCoefficient
      _ ≤ parameter ^ power := hCoefficientFraction
  have hPowerTolerance : ∀ coordinate : Fin (rank + 2),
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        parameter ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card) := by
    intro coordinate
    have hCard : ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card =
        rank + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ coordinate)]
      simp
    rw [hCard]
    dsimp only [power, coefficient] at hStrongPower
    simpa only [mul_assoc] using hStrongPower
  have hRecursive := maskedCountingBound_recursive hRank hLengthModulus
    hErrorNonnegative hErrorOne hParameter.le hCapSquare hParameter.le
    hMajorantNonnegative hLinearForms hPowerTolerance Finset.univ parameter hParameter.le
  have hCount := hRecursive sparse model hFamily
  have hCard : (Finset.univ : Finset (Fin (rank + 2))).card = rank + 2 := by simp
  apply hCount.trans
  rw [hCard]
  exact hBox error parameter parameter parameter (hErrorParameter.trans hParameterBox) hParameterBox
    hParameterBox hParameterBox

end

end Submission.APFamilyDensificationFinal
