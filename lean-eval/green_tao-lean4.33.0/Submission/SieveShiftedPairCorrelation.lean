import Submission.SieveShiftedZModEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedPairCorrelation

open Finset
open Submission.Pseudorandom
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedPairAllocation
open Submission.SieveShiftedZModEnvelope

lemma shiftedZModExceptionalEnvelope_neg
    (level terms wModulus : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    shiftedZModExceptionalEnvelope level terms wModulus (-difference) =
      shiftedZModExceptionalEnvelope level terms wModulus difference := by
  unfold shiftedZModExceptionalEnvelope
  rw [neg_neg, add_comm]

lemma orderedDistinctPairSum_eq_two_mul_pairCorrelationSum
    {terms modulus : ℕ} (witness : ZMod modulus → ℝ)
    (hEven : ∀ difference, witness (-difference) = witness difference)
    (shifts : Fin terms → ZMod modulus) :
    (∑ pair ∈ distinctFormPairs terms,
        witness (shifts pair.1 - shifts pair.2)) =
      2 * PairCorrelationSum witness shifts := by
  let upperPairs : Finset (Fin terms × Fin terms) :=
    (Finset.univ ×ˢ Finset.univ).filter fun pair => pair.1 < pair.2
  let lowerPairs : Finset (Fin terms × Fin terms) :=
    (Finset.univ ×ˢ Finset.univ).filter fun pair => pair.2 < pair.1
  have hDistinct : distinctFormPairs terms = upperPairs ∪ lowerPairs := by
    ext pair
    simp only [distinctFormPairs, upperPairs, lowerPairs, mem_filter, mem_product,
      mem_univ, true_and, mem_union]
    omega
  have hDisjoint : Disjoint upperPairs lowerPairs := by
    rw [Finset.disjoint_left]
    intro pair hUpper hLower
    simp only [upperPairs, lowerPairs, mem_filter, mem_product, mem_univ, true_and] at hUpper hLower
    omega
  have hUpper :
      (∑ pair ∈ upperPairs, witness (shifts pair.1 - shifts pair.2)) =
        PairCorrelationSum witness shifts := by
    unfold upperPairs PairCorrelationSum
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro first _
    have hIoi : Ioi first = Finset.univ.filter fun second => first < second := by
      ext second
      simp
    rw [hIoi, Finset.sum_filter]
  have hLower :
      (∑ pair ∈ lowerPairs, witness (shifts pair.1 - shifts pair.2)) =
        PairCorrelationSum witness shifts := by
    unfold lowerPairs PairCorrelationSum
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    have hIoi : Ioi first = Finset.univ.filter fun second => first < second := by
      ext second
      simp
    rw [hIoi, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro second _
    split_ifs
    · rw [show shifts second - shifts first = -(shifts first - shifts second) by abel,
        hEven]
    · rfl
  rw [hDistinct, Finset.sum_union hDisjoint, hUpper, hLower]
  ring

theorem shiftedSignedPairExceptionalBound_le_pairCorrelationSum
    {ambient terms : ℕ} (hAmbient : 0 < ambient) (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSignedPairExceptionalBound level wModulus shifts ≤
      2 * PairCorrelationSum
        (shiftedZModExceptionalEnvelope level terms wModulus) shifts := by
  exact (shiftedSignedPairExceptionalBound_le_zmodPairEnvelopes
    hAmbient level wModulus shifts).trans_eq
      (orderedDistinctPairSum_eq_two_mul_pairCorrelationSum
        (shiftedZModExceptionalEnvelope level terms wModulus)
        (shiftedZModExceptionalEnvelope_neg level terms wModulus) shifts)

end Submission.SieveShiftedPairCorrelation
