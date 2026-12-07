import Submission.APFamilyRecurrenceGeneral

namespace Submission.APFamilyRecursiveBound

noncomputable section

open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APMaskedDualMoment
open Submission.APFamilyCount
open Submission.APMaskedFamily
open Submission.APFamilyRecurrenceGeneral

def familyCountingBound (rank : ℕ) (error capTolerance strongTolerance : ℝ) :
    ℕ → ℝ → ℝ
  | 0, pairTolerance => (rank + 2 : ℕ) * pairTolerance
  | stage + 1, pairTolerance =>
      let comparisonCount :=
        familyCountingBound rank error capTolerance strongTolerance stage pairTolerance
      let cappedPairTolerance := max pairTolerance (capTolerance + comparisonCount)
      let cappedCount := familyCountingBound rank error capTolerance strongTolerance
        stage cappedPairTolerance
      pairTolerance + Real.sqrt (2 *
        (((3 * error + 2 * Real.sqrt (3 * error)) + cappedCount +
          2 * comparisonCount + capTolerance) + 4 * strongTolerance))

theorem familyCountingBound_nonnegative
    (rank : ℕ) (error capTolerance strongTolerance : ℝ) :
    ∀ stage pairTolerance, 0 ≤ pairTolerance →
      0 ≤ familyCountingBound rank error capTolerance strongTolerance
        stage pairTolerance := by
  intro stage
  induction stage with
  | zero =>
      intro pairTolerance hPairTolerance
      simp only [familyCountingBound]
      exact mul_nonneg (by positivity) hPairTolerance
  | succ stage induction =>
      intro pairTolerance hPairTolerance
      let comparisonCount := familyCountingBound rank error capTolerance strongTolerance
        stage pairTolerance
      let cappedPairTolerance := max pairTolerance (capTolerance + comparisonCount)
      have hCappedPairTolerance : 0 ≤ cappedPairTolerance := by
        exact hPairTolerance.trans (le_max_left _ _)
      have hCappedCount := induction cappedPairTolerance hCappedPairTolerance
      simp only [familyCountingBound]
      exact add_nonneg hPairTolerance (Real.sqrt_nonneg _)

theorem maskedCountingBound_recursive
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error capTolerance strongTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hStrongTolerance : 0 ≤ strongTolerance)
    {majorant : ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hPowerTolerance : ∀ coordinate : Fin (rank + 2),
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        strongTolerance ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card)) :
    ∀ (active : Finset (Fin (rank + 2))) (pairTolerance : ℝ),
      0 ≤ pairTolerance →
      MaskedCountingBound (Fact.out : modulus.Prime).pos active majorant pairTolerance
        (familyCountingBound rank error capTolerance strongTolerance
          active.card pairTolerance) := by
  intro active
  induction active using Finset.induction_on with
  | empty =>
      intro pairTolerance hPairTolerance sparse model hFamily
      apply (familyAPCount_sub_le_of_discrepancy hRank hLengthModulus
        (fun index value => ⟨hFamily.sparse_nonnegative index value, ?_⟩)
        (fun index value => ⟨hFamily.model_nonnegative index value,
          hFamily.model_bounded index value⟩) hFamily.discrepancy)
      simpa [maskedMajorant] using hFamily.sparse_majorized index value
  | @insert coordinate current hCoordinate induction =>
      intro pairTolerance hPairTolerance
      let comparisonCount := familyCountingBound rank error capTolerance strongTolerance
        current.card pairTolerance
      let cappedPairTolerance := max pairTolerance (capTolerance + comparisonCount)
      let cappedCount := familyCountingBound rank error capTolerance strongTolerance
        current.card cappedPairTolerance
      have hCappedPairTolerance : 0 ≤ cappedPairTolerance :=
        hPairTolerance.trans (le_max_left _ _)
      have hComparisonSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
          ((insert coordinate current).erase coordinate) majorant pairTolerance
          comparisonCount := by
        simpa [hCoordinate, comparisonCount] using induction pairTolerance hPairTolerance
      have hCappedSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
          ((insert coordinate current).erase coordinate) majorant cappedPairTolerance
          cappedCount := by
        simpa [hCoordinate, cappedPairTolerance, cappedCount] using
          induction cappedPairTolerance hCappedPairTolerance
      have hLift := maskedCountingBound_of_erase_general hRank hLengthModulus
        (error := error) (capTolerance := capTolerance)
        (pairTolerance := pairTolerance) (comparisonTolerance := pairTolerance)
        (comparisonCountTolerance := comparisonCount)
        (cappedCountTolerance := cappedCount)
        (strongTolerance := strongTolerance)
        hErrorNonnegative hError hCapTolerance hErrorTolerance hPairTolerance le_rfl
        hStrongTolerance hMajorantNonnegative hLinearForms coordinate (by simp)
        hComparisonSmaller (by
          simpa only [cappedPairTolerance] using hCappedSmaller)
        (hPowerTolerance coordinate)
      have hCard : (insert coordinate current).card = current.card + 1 :=
        Finset.card_insert_of_notMem hCoordinate
      intro sparse model hFamily
      have hBound := hLift sparse model hFamily
      simpa only [hCard, familyCountingBound, comparisonCount, cappedPairTolerance,
        cappedCount] using hBound

end

end Submission.APFamilyRecursiveBound
