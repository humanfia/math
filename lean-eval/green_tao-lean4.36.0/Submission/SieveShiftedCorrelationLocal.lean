import Submission.SieveShiftedCorrelationDomination
import Submission.SieveIndependentMain

open scoped BigOperators

namespace Submission.SieveShiftedCorrelationLocal

open Finset
open Submission.Pseudorandom
open Submission.SieveCollisionPairBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveShiftedCorrelationDomination
open Submission.SieveShiftedCorrelationEnvelope
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedFamilyLocal
open Submission.SieveSignedPattern

noncomputable def shiftedCorrelationExceptionalWitness
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  shiftedCorrelationEulerScale termBound momentBound *
    shiftedCorrelationEulerEnvelope level termBound difference

lemma shiftedCorrelationExceptionalWitness_nonnegative
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ shiftedCorrelationExceptionalWitness level termBound momentBound difference := by
  unfold shiftedCorrelationExceptionalWitness
  exact mul_nonneg (shiftedCorrelationEulerScale_pos termBound momentBound).le
    (shiftedCorrelationEulerEnvelope_nonnegative level termBound difference)

theorem shiftedCorrelationScale_mul_pairCollisionProduct_le_exceptional
    {ambient level termBound momentBound terms : ℕ} (hAmbient : 0 < ambient)
    (hTerms : 2 ≤ terms) (hTermsBound : terms ≤ termBound)
    (shifts : Fin terms → ZMod ambient) :
    (shiftedCorrelationEulerScale termBound momentBound / 2) *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2)) ≤
      PairCorrelationSum
        (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts := by
  have hProduct := shifted_pairCollisionEulerProduct_prod_le_pairCorrelationSum
    hAmbient hTerms level shifts
  have hScaleNonnegative :
      0 ≤ shiftedCorrelationEulerScale termBound momentBound / 2 :=
    div_nonneg (shiftedCorrelationEulerScale_pos termBound momentBound).le (by norm_num)
  have hEnvelope : PairCorrelationSum
      (shiftedPairPoweredEulerEnvelope level terms) shifts ≤
      PairCorrelationSum
        (shiftedCorrelationEulerEnvelope level termBound) shifts := by
    unfold PairCorrelationSum
    apply Finset.sum_le_sum
    intro first hFirst
    apply Finset.sum_le_sum
    intro second hSecond
    exact shiftedPairPoweredEulerEnvelope_le_correlationEnvelope
      (level := level) hTerms hTermsBound (shifts first - shifts second)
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
    _ ≤ shiftedCorrelationEulerScale termBound momentBound *
        PairCorrelationSum
          (shiftedCorrelationEulerEnvelope level termBound) shifts :=
      mul_le_mul_of_nonneg_left hEnvelope
        (shiftedCorrelationEulerScale_pos termBound momentBound).le
    _ = PairCorrelationSum
        (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts := by
      unfold PairCorrelationSum shiftedCorrelationExceptionalWitness
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro first hFirst
      rw [Finset.mul_sum]

lemma two_le_pairCorrelationSum_const_two
    {ambient terms : ℕ} (hTerms : 2 ≤ terms)
    (shifts : Fin terms → ZMod ambient) :
    2 ≤ PairCorrelationSum (fun _difference => 2) shifts := by
  let first : Fin terms := ⟨0, by omega⟩
  let second : Fin terms := ⟨1, by omega⟩
  have hInner : (2 : ℝ) ≤ ∑ other ∈ Ioi first, (2 : ℝ) := by
    have hSecond : second ∈ Ioi first := by simp [first, second]
    exact Finset.single_le_sum
      (s := Ioi first) (f := fun _other : Fin terms => (2 : ℝ))
      (fun _other _hOther => by norm_num) hSecond
  unfold PairCorrelationSum
  have hOuter : (∑ other ∈ Ioi first, (2 : ℝ)) ≤
      ∑ index : Fin terms, ∑ other ∈ Ioi index, (2 : ℝ) := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun index : Fin terms => ∑ other ∈ Ioi index, (2 : ℝ))
      (fun index _hIndex => Finset.sum_nonneg fun _other _hOther => by norm_num)
      (Finset.mem_univ first)
  exact hInner.trans hOuter

lemma two_add_exceptional_le_pairCorrelationSum_witness
    {ambient level termBound momentBound terms : ℕ} (hTerms : 2 ≤ terms)
    (shifts : Fin terms → ZMod ambient) :
    2 + PairCorrelationSum
        (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts ≤
      PairCorrelationSum
        (shiftedCorrelationWitness level termBound momentBound) shifts := by
  have hBaseline := two_le_pairCorrelationSum_const_two hTerms shifts
  have hDecomposition : PairCorrelationSum
      (shiftedCorrelationWitness level termBound momentBound) shifts =
      PairCorrelationSum (fun _difference => 2) shifts +
        PairCorrelationSum
          (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts := by
    unfold PairCorrelationSum shiftedCorrelationWitness
      shiftedCorrelationExceptionalWitness
    simp_rw [Finset.sum_add_distrib]
  rw [hDecomposition]
  simpa only [add_comm] using add_le_add_right hBaseline
    (PairCorrelationSum
      (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts)

theorem normalized_shiftedAssignmentLocalTerm_le_pairCorrelationSum
    {ambient terms level termBound momentBound wModulus residue : ℕ}
    (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    (hTermsBound : terms ≤ termBound) (shifts : Fin terms → ZMod ambient)
    (hIndependent : majorantNormalizer wModulus level ^ terms *
        independentSignedMainTerm level terms wModulus ≤ 2)
    (hInteraction : |majorantNormalizer wModulus level ^ terms *
        signedAssignmentInteractionError level wModulus residue
          (shiftedFamily shifts)| ≤
      (shiftedCorrelationEulerScale termBound momentBound / 2) *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2))) :
    majorantNormalizer wModulus level ^ terms *
        signedAssignmentLocalTerm level wModulus residue (shiftedFamily shifts) ≤
      PairCorrelationSum
        (shiftedCorrelationWitness level termBound momentBound) shifts := by
  have hExceptional :=
    shiftedCorrelationScale_mul_pairCollisionProduct_le_exceptional
      (level := level) (momentBound := momentBound)
      hAmbient hTerms hTermsBound shifts
  have hLocal : majorantNormalizer wModulus level ^ terms *
        signedAssignmentLocalTerm level wModulus residue (shiftedFamily shifts) ≤
      2 + PairCorrelationSum
        (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts := by
    rw [signedAssignmentLocalTerm_eq_independent_add_error, mul_add]
    calc
      majorantNormalizer wModulus level ^ terms *
            independentSignedMainTerm level terms wModulus +
          majorantNormalizer wModulus level ^ terms *
            signedAssignmentInteractionError level wModulus residue
              (shiftedFamily shifts) ≤
        majorantNormalizer wModulus level ^ terms *
            independentSignedMainTerm level terms wModulus +
          |majorantNormalizer wModulus level ^ terms *
            signedAssignmentInteractionError level wModulus residue
              (shiftedFamily shifts)| := by
          gcongr
          exact le_abs_self _
      _ ≤ 2 + PairCorrelationSum
          (shiftedCorrelationExceptionalWitness level termBound momentBound) shifts :=
        add_le_add hIndependent (hInteraction.trans hExceptional)
  exact hLocal.trans <|
    two_add_exceptional_le_pairCorrelationSum_witness hTerms shifts

end Submission.SieveShiftedCorrelationLocal
