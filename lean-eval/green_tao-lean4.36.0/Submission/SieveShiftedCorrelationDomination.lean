import Submission.SieveShiftedCorrelationZero

open scoped BigOperators

namespace Submission.SieveShiftedCorrelationDomination

open Finset
open Submission.Pseudorandom
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedCorrelationEnvelope
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerSeparation

lemma shiftedPairPoweredEulerEnvelope_le_correlationEnvelope
    {ambient level termBound terms : ℕ} (hTerms : 2 ≤ terms)
    (hTermsBound : terms ≤ termBound) (difference : ZMod ambient) :
    shiftedPairPoweredEulerEnvelope level terms difference ≤
      shiftedCorrelationEulerEnvelope level termBound difference := by
  unfold shiftedCorrelationEulerEnvelope
  exact Finset.single_le_sum
    (fun other hOther =>
      shiftedPairPoweredEulerEnvelope_nonnegative level other difference)
    (by simpa only [Finset.mem_Icc] using And.intro hTerms hTermsBound)

lemma shiftedCorrelationEulerScale_mul_pairCorrelationSum_le_witness
    {ambient level termBound momentBound terms : ℕ}
    (hTerms : 2 ≤ terms) (hTermsBound : terms ≤ termBound)
    (shifts : Fin terms → ZMod ambient) :
    shiftedCorrelationEulerScale termBound momentBound *
        PairCorrelationSum (shiftedPairPoweredEulerEnvelope level terms) shifts ≤
      PairCorrelationSum
        (shiftedCorrelationWitness level termBound momentBound) shifts := by
  unfold PairCorrelationSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro first hFirst
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro second hSecond
  unfold shiftedCorrelationWitness
  have hScaleNonnegative :
      0 ≤ shiftedCorrelationEulerScale termBound momentBound :=
    (shiftedCorrelationEulerScale_pos termBound momentBound).le
  have hEnvelope := shiftedPairPoweredEulerEnvelope_le_correlationEnvelope
    (level := level) hTerms hTermsBound (shifts first - shifts second)
  calc
    shiftedCorrelationEulerScale termBound momentBound *
        shiftedPairPoweredEulerEnvelope level terms
          (shifts first - shifts second) ≤
      shiftedCorrelationEulerScale termBound momentBound *
        shiftedCorrelationEulerEnvelope level termBound
          (shifts first - shifts second) :=
        mul_le_mul_of_nonneg_left hEnvelope hScaleNonnegative
    _ ≤ 2 + shiftedCorrelationEulerScale termBound momentBound *
        shiftedCorrelationEulerEnvelope level termBound
          (shifts first - shifts second) := by linarith

theorem shiftedCorrelationScale_mul_pairCollisionProduct_le_witness
    {ambient level termBound momentBound terms : ℕ} (hAmbient : 0 < ambient)
    (hTerms : 2 ≤ terms) (hTermsBound : terms ≤ termBound)
    (shifts : Fin terms → ZMod ambient) :
    (shiftedCorrelationEulerScale termBound momentBound / 2) *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2)) ≤
      PairCorrelationSum
        (shiftedCorrelationWitness level termBound momentBound) shifts := by
  have hProduct := shifted_pairCollisionEulerProduct_prod_le_pairCorrelationSum
    hAmbient hTerms level shifts
  have hScaleNonnegative :
      0 ≤ shiftedCorrelationEulerScale termBound momentBound / 2 := by
    exact div_nonneg
      (shiftedCorrelationEulerScale_pos termBound momentBound).le (by norm_num)
  calc
    (shiftedCorrelationEulerScale termBound momentBound / 2) *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2)) ≤
      (shiftedCorrelationEulerScale termBound momentBound / 2) *
        (2 * PairCorrelationSum
          (shiftedPairPoweredEulerEnvelope level terms) shifts) :=
        mul_le_mul_of_nonneg_left hProduct hScaleNonnegative
    _ = shiftedCorrelationEulerScale termBound momentBound *
        PairCorrelationSum
          (shiftedPairPoweredEulerEnvelope level terms) shifts := by ring
    _ ≤ PairCorrelationSum
        (shiftedCorrelationWitness level termBound momentBound) shifts :=
      shiftedCorrelationEulerScale_mul_pairCorrelationSum_le_witness
        hTerms hTermsBound shifts

end Submission.SieveShiftedCorrelationDomination
