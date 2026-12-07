import Submission.APFamilyDualComparison

noncomputable section

namespace Submission.APMaskedFamily

open Submission.FiniteAverage
open Submission.Transference
open Submission.APMaskedDualMoment
open Submission.APFamilyCount
open Submission.APFamilyDualComparison
open Submission.CutConvolution
open Submission.CutConvolutionClosure
open Submission.ClosedTestDenseModel

structure IsMaskedFamily
    {rank modulus : ℕ} (hModulus : 0 < modulus)
    (active : Finset (Fin (rank + 2)))
    (majorant : ZMod modulus → ℝ)
    (sparse model : Fin (rank + 2) → ZMod modulus → ℝ)
    (tolerance : ℝ) : Prop where
  sparse_nonnegative : ∀ index value, 0 ≤ sparse index value
  sparse_majorized : ∀ index value,
    sparse index value ≤ maskedMajorant active majorant index value
  model_nonnegative : ∀ index value, 0 ≤ model index value
  model_bounded : ∀ index value, model index value ≤ 1
  discrepancy : ∀ coordinate,
    TestDiscrepancy hModulus
      (cutTestSet rank modulus hModulus)
      (sparse coordinate) (model coordinate) tolerance

def MaskedCountingBound
    {rank modulus : ℕ} (hModulus : 0 < modulus)
    (active : Finset (Fin (rank + 2))) (majorant : ZMod modulus → ℝ)
    (pairTolerance countTolerance : ℝ) : Prop :=
  ∀ sparse model, IsMaskedFamily hModulus active majorant sparse model pairTolerance →
    |familyAPCount hModulus sparse - familyAPCount hModulus model| ≤ countTolerance

lemma erase_card_lt {rank : ℕ} {active : Finset (Fin (rank + 2))}
    {coordinate : Fin (rank + 2)} (hCoordinate : coordinate ∈ active) :
    (active.erase coordinate).card < active.card :=
  Finset.card_erase_lt_of_mem hCoordinate

lemma update_generator_isMaskedFamily
    {rank modulus : ℕ} [Fact modulus.Prime]
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    {pairTolerance : ℝ} (hPairTolerance : 0 ≤ pairTolerance)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2))
    {test : ZMod modulus → ℝ}
    (hTest : test ∈ cutGeneratorSet rank modulus (Fact.out : modulus.Prime).pos) :
    IsMaskedFamily (Fact.out : modulus.Prime).pos (active.erase coordinate) majorant
      (Function.update sparse coordinate test)
      (Function.update model coordinate test) pairTolerance := by
  classical
  have hTestBounds := cutGeneratorSet_bounded (Fact.out : modulus.Prime).pos hTest
  refine {
    sparse_nonnegative := ?_
    sparse_majorized := ?_
    model_nonnegative := ?_
    model_bounded := ?_
    discrepancy := ?_ }
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa using (hTestBounds value).1
    · simpa [Function.update, hIndex] using hFamily.sparse_nonnegative index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simp [Function.update, maskedMajorant, (hTestBounds value).2]
    · simpa [Function.update, maskedMajorant, hIndex] using
        hFamily.sparse_majorized index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa using (hTestBounds value).1
    · simpa [Function.update, hIndex] using hFamily.model_nonnegative index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa using (hTestBounds value).2
    · simpa [Function.update, hIndex] using hFamily.model_bounded index value
  · intro index
    by_cases hIndex : index = coordinate
    · subst index
      intro candidate hCandidate
      simpa [Function.update] using hPairTolerance
    · simpa [Function.update, hIndex] using hFamily.discrepancy index

theorem dualAP_discrepancy_of_smallerMask
    {rank modulus : ℕ} [Fact modulus.Prime]
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    {pairTolerance countTolerance : ℝ}
    (hPairTolerance : 0 ≤ pairTolerance)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2))
    (hSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant pairTolerance countTolerance) :
    TestDiscrepancy (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      (dualAP (Fact.out : modulus.Prime).pos coordinate sparse)
      (dualAP (Fact.out : modulus.Prime).pos coordinate model)
      countTolerance := by
  apply dualAP_discrepancy_of_generator_countComparison coordinate sparse model
  intro test hTest
  exact hSmaller _ _
    (update_generator_isMaskedFamily hPairTolerance hFamily coordinate hTest)

end Submission.APMaskedFamily
