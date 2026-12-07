import Submission.APFamilyRecurrence

namespace Submission.APFamilyIteration

noncomputable section

open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APMaskedDualMoment
open Submission.APFamilyCount
open Submission.APMaskedFamily
open Submission.APFamilyRecurrence

theorem maskedCountingBound_of_card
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
    (pairTolerance countTolerance : ℕ → ℝ)
    (hPairNonnegative : ∀ stage, 0 ≤ pairTolerance stage)
    (hCountNonnegative : ∀ stage, 0 ≤ countTolerance stage)
    (hPairAntitone : ∀ stage, pairTolerance (stage + 1) ≤ pairTolerance stage)
    (hCapCount : ∀ stage,
      capTolerance + countTolerance stage ≤ pairTolerance stage)
    (hCountBase : (rank + 2 : ℕ) * pairTolerance 0 ≤ countTolerance 0)
    (hCountStep : ∀ stage,
      pairTolerance (stage + 1) + Real.sqrt (2 *
        (((3 * error + 2 * Real.sqrt (3 * error)) +
          2 * countTolerance stage + pairTolerance stage) + 4 * strongTolerance)) ≤
        countTolerance (stage + 1))
    (hPowerTolerance : ∀ coordinate : Fin (rank + 2),
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        strongTolerance ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card)) :
    ∀ active : Finset (Fin (rank + 2)),
      MaskedCountingBound (Fact.out : modulus.Prime).pos active majorant
        (pairTolerance active.card) (countTolerance active.card) := by
  intro active
  refine Finset.induction_on active ?_ ?_
  · intro sparse model hFamily
    apply (familyAPCount_sub_le_of_discrepancy hRank hLengthModulus
      (fun index value => ⟨hFamily.sparse_nonnegative index value, ?_⟩)
      (fun index value => ⟨hFamily.model_nonnegative index value,
        hFamily.model_bounded index value⟩) hFamily.discrepancy).trans hCountBase
    simpa [maskedMajorant] using hFamily.sparse_majorized index value
  · intro coordinate current hCoordinate induction
    have hCard : (insert coordinate current).card = current.card + 1 :=
      Finset.card_insert_of_notMem hCoordinate
    have hSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
        ((insert coordinate current).erase coordinate) majorant
        (pairTolerance current.card) (countTolerance current.card) := by
      simpa [hCoordinate] using induction
    have hLift := maskedCountingBound_of_erase hRank hLengthModulus
      (error := error) (capTolerance := capTolerance)
      (pairTolerance := pairTolerance (current.card + 1))
      (nextTolerance := pairTolerance current.card)
      (countTolerance := countTolerance current.card)
      (strongTolerance := strongTolerance)
      hErrorNonnegative hError hCapTolerance hErrorTolerance
      (hPairNonnegative current.card) (hCountNonnegative current.card)
      (hPairAntitone current.card) (hCapCount current.card) hStrongTolerance
      hMajorantNonnegative hLinearForms coordinate (by simp) hSmaller
      (hPowerTolerance coordinate)
    intro sparse model hFamily
    have hFamily' : IsMaskedFamily (Fact.out : modulus.Prime).pos
        (insert coordinate current) majorant sparse model
        (pairTolerance (current.card + 1)) := by
      simpa only [hCard] using hFamily
    have hBound := hLift sparse model hFamily'
    have hScheduled := hBound.trans (hCountStep current.card)
    simpa only [hCard] using hScheduled

end

end Submission.APFamilyIteration
