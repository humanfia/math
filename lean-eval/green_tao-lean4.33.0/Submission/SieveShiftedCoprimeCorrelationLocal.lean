import Submission.SieveShiftedCoprimeCenteredAggregate
import Submission.SieveShiftedCorrelationInteractionDecomposition
import Submission.SieveShiftedCorrelationLocal

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeCorrelationLocal

open Filter Finset
open Submission.Pseudorandom
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveCollisionPairBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeCenteredAggregate
open Submission.SieveShiftedCoprimeCenteredProduct
open Submission.SieveShiftedCoprimeEulerSeparation
open Submission.SieveShiftedCorrelationDomination
open Submission.SieveShiftedCorrelationEnvelope
open Submission.SieveShiftedCorrelationInteractionDecomposition
open Submission.SieveShiftedCorrelationLocal
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedFamilyLocal
open Submission.SieveSignedPattern

noncomputable def shiftedCoprimeCorrelationGenericWitness
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  (shiftedCorrelationEulerScale termBound momentBound / 2) *
    shiftedCorrelationEulerEnvelope level termBound difference

noncomputable def shiftedCoprimeCorrelationWitness
    (cutoff level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  2 + shiftedCoprimeCorrelationGenericWitness
      level termBound momentBound difference +
    normalizedCoprimeShiftedCollisionEnvelope
      cutoff level termBound difference

lemma shiftedCoprimeCorrelationGenericWitness_nonnegative
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ shiftedCoprimeCorrelationGenericWitness
      level termBound momentBound difference := by
  unfold shiftedCoprimeCorrelationGenericWitness
  exact mul_nonneg
    (div_nonneg (shiftedCorrelationEulerScale_pos termBound momentBound).le
      (by norm_num))
    (shiftedCorrelationEulerEnvelope_nonnegative level termBound difference)

lemma shiftedCoprimeCorrelationWitness_nonnegative
    (cutoff level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ shiftedCoprimeCorrelationWitness
      cutoff level termBound momentBound difference := by
  unfold shiftedCoprimeCorrelationWitness
  exact add_nonneg
    (add_nonneg (by norm_num)
      (shiftedCoprimeCorrelationGenericWitness_nonnegative
        level termBound momentBound difference))
    (normalizedCoprimeShiftedCollisionEnvelope_nonnegative
      cutoff level termBound difference)

lemma shiftedCoprimeCorrelationWitness_neg
    (cutoff level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    shiftedCoprimeCorrelationWitness
        cutoff level termBound momentBound (-difference) =
      shiftedCoprimeCorrelationWitness
        cutoff level termBound momentBound difference := by
  unfold shiftedCoprimeCorrelationWitness
    shiftedCoprimeCorrelationGenericWitness
  rw [shiftedCorrelationEulerEnvelope_neg,
    normalizedCoprimeShiftedCollisionEnvelope_neg]

theorem shiftedCorrelationQuarter_mul_pairCollisionProduct_le_genericWitness
    {ambient level termBound momentBound terms : ℕ} (hAmbient : 0 < ambient)
    (hTerms : 2 ≤ terms) (hTermsBound : terms ≤ termBound)
    (shifts : Fin terms → ZMod ambient) :
    (shiftedCorrelationEulerScale termBound momentBound / 4) *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2)) ≤
      PairCorrelationSum
        (shiftedCoprimeCorrelationGenericWitness
          level termBound momentBound) shifts := by
  have hProduct := shifted_pairCollisionEulerProduct_prod_le_pairCorrelationSum
    hAmbient hTerms level shifts
  have hScaleNonnegative :
      0 ≤ shiftedCorrelationEulerScale termBound momentBound / 4 :=
    div_nonneg (shiftedCorrelationEulerScale_pos termBound momentBound).le
      (by norm_num)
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
    (shiftedCorrelationEulerScale termBound momentBound / 4) *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2)) ≤
      (shiftedCorrelationEulerScale termBound momentBound / 4) *
        (2 * PairCorrelationSum
          (shiftedPairPoweredEulerEnvelope level terms) shifts) :=
      mul_le_mul_of_nonneg_left hProduct hScaleNonnegative
    _ = (shiftedCorrelationEulerScale termBound momentBound / 2) *
        PairCorrelationSum
          (shiftedPairPoweredEulerEnvelope level terms) shifts := by ring
    _ ≤ (shiftedCorrelationEulerScale termBound momentBound / 2) *
        PairCorrelationSum
          (shiftedCorrelationEulerEnvelope level termBound) shifts :=
      mul_le_mul_of_nonneg_left hEnvelope
        (div_nonneg (shiftedCorrelationEulerScale_pos termBound momentBound).le
          (by norm_num))
    _ = PairCorrelationSum
        (shiftedCoprimeCorrelationGenericWitness
          level termBound momentBound) shifts := by
      unfold PairCorrelationSum shiftedCoprimeCorrelationGenericWitness
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro first hFirst
      rw [Finset.mul_sum]

lemma normalizedCoprimeShiftedCollisionWitness_le_envelope
    {ambient termBound terms : ℕ} (hTerms : 2 ≤ terms)
    (hTermsBound : terms ≤ termBound) (cutoff level : ℕ)
    (difference : ZMod ambient) :
    normalizedCoprimeShiftedCollisionWitness cutoff level terms difference ≤
      normalizedCoprimeShiftedCollisionEnvelope
        cutoff level termBound difference := by
  unfold normalizedCoprimeShiftedCollisionEnvelope
  exact Finset.single_le_sum
    (fun other hOther =>
      normalizedCoprimeShiftedCollisionWitness_nonnegative
        cutoff level other difference)
    (by simpa only [Finset.mem_Icc] using And.intro hTerms hTermsBound)

theorem normalized_coprimeShiftedCollisionProduct_sub_one_le_envelope
    {ambient terms : ℕ} (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    {termBound : ℕ} (hTermsBound : terms ≤ termBound)
    (cutoff level : ℕ) (shifts : Fin terms → ZMod ambient) :
    normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ terms *
        ((∏ pair ∈ distinctFormPairs terms,
          coprimeShiftedPairCollisionEulerProduct
            (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)) - 1) ≤
      PairCorrelationSum
        (normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound) shifts := by
  have hCollision :=
    normalized_coprimeShiftedCollisionProduct_sub_one_le_pairCorrelationSum
      hAmbient hTerms cutoff level shifts
  refine hCollision.trans ?_
  unfold PairCorrelationSum
  apply Finset.sum_le_sum
  intro first hFirst
  apply Finset.sum_le_sum
  intro second hSecond
  exact normalizedCoprimeShiftedCollisionWitness_le_envelope
    hTerms hTermsBound cutoff level (shifts first - shifts second)

lemma two_add_component_pairCorrelationSums_le_witness
    {ambient terms : ℕ} (hTerms : 2 ≤ terms)
    (cutoff level termBound momentBound : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    2 + PairCorrelationSum
          (shiftedCoprimeCorrelationGenericWitness level termBound momentBound) shifts +
        PairCorrelationSum
          (normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound) shifts ≤
      PairCorrelationSum
        (shiftedCoprimeCorrelationWitness cutoff level termBound momentBound) shifts := by
  have hBaseline := two_le_pairCorrelationSum_const_two hTerms shifts
  have hDecomposition : PairCorrelationSum
      (shiftedCoprimeCorrelationWitness cutoff level termBound momentBound) shifts =
      PairCorrelationSum (fun _difference => 2) shifts +
        PairCorrelationSum
          (shiftedCoprimeCorrelationGenericWitness level termBound momentBound) shifts +
        PairCorrelationSum
          (normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound) shifts := by
    unfold PairCorrelationSum shiftedCoprimeCorrelationWitness
    simp_rw [Finset.sum_add_distrib]
  rw [hDecomposition]
  linarith

theorem normalized_shiftedAssignmentLocalTerm_le_coprimePairCorrelationSum
    {ambient terms level termBound momentBound cutoff residue : ℕ}
    (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    (hTermsBound : terms ≤ termBound) (shifts : Fin terms → ZMod ambient)
    (hIndependent : majorantNormalizer (primorial cutoff) level ^ terms *
        independentSignedMainTerm level terms (primorial cutoff) ≤ 2)
    (hInteraction : |majorantNormalizer (primorial cutoff) level ^ terms *
        signedAssignmentInteractionError level (primorial cutoff) residue
          (shiftedFamily shifts)| ≤
      (shiftedCorrelationEulerScale termBound momentBound / 4) *
          (∏ pair ∈ distinctFormPairs terms,
            shiftedPairCollisionEulerProduct level terms
              (shifts pair.1) (shifts pair.2)) +
        normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ terms *
          ((∏ pair ∈ distinctFormPairs terms,
            coprimeShiftedPairCollisionEulerProduct
              (primorial cutoff) level terms
                (shifts pair.1) (shifts pair.2)) - 1)) :
    majorantNormalizer (primorial cutoff) level ^ terms *
        signedAssignmentLocalTerm level (primorial cutoff) residue
          (shiftedFamily shifts) ≤
      PairCorrelationSum
        (shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound) shifts := by
  have hGeneric := shiftedCorrelationQuarter_mul_pairCollisionProduct_le_genericWitness
    (level := level) (momentBound := momentBound)
    hAmbient hTerms hTermsBound shifts
  have hCollision :=
    normalized_coprimeShiftedCollisionProduct_sub_one_le_envelope
      hAmbient hTerms hTermsBound cutoff level shifts
  have hComponents := two_add_component_pairCorrelationSums_le_witness
    hTerms cutoff level termBound momentBound shifts
  rw [signedAssignmentLocalTerm_eq_independent_add_error, mul_add]
  calc
    majorantNormalizer (primorial cutoff) level ^ terms *
          independentSignedMainTerm level terms (primorial cutoff) +
        majorantNormalizer (primorial cutoff) level ^ terms *
          signedAssignmentInteractionError level (primorial cutoff) residue
            (shiftedFamily shifts) ≤
      2 + |majorantNormalizer (primorial cutoff) level ^ terms *
          signedAssignmentInteractionError level (primorial cutoff) residue
            (shiftedFamily shifts)| :=
      add_le_add hIndependent (le_abs_self _)
    _ ≤ 2 +
        ((shiftedCorrelationEulerScale termBound momentBound / 4) *
            (∏ pair ∈ distinctFormPairs terms,
              shiftedPairCollisionEulerProduct level terms
                (shifts pair.1) (shifts pair.2)) +
          normalizedAllocationFixedKernel (primorial cutoff)
              (primorialTransformEnvelopeConstant cutoff) ^ terms *
            ((∏ pair ∈ distinctFormPairs terms,
              coprimeShiftedPairCollisionEulerProduct
                (primorial cutoff) level terms
                  (shifts pair.1) (shifts pair.2)) - 1)) :=
      by linarith
    _ ≤ 2 + PairCorrelationSum
          (shiftedCoprimeCorrelationGenericWitness level termBound momentBound) shifts +
        PairCorrelationSum
          (normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound) shifts := by
      linarith
    _ ≤ PairCorrelationSum
        (shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound) shifts := hComponents

theorem eventually_normalized_shiftedAssignmentLocalTerm_le_coprimePairCorrelationSum
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient level residue : ℕ} (shifts : Fin terms → ZMod ambient),
          0 < ambient → 3 ≤ level → residue.Coprime (primorial cutoff) →
          majorantNormalizer (primorial cutoff) level ^ terms *
              independentSignedMainTerm level terms (primorial cutoff) ≤ 2 →
          majorantNormalizer (primorial cutoff) level ^ terms *
              signedAssignmentLocalTerm level (primorial cutoff) residue
                (shiftedFamily shifts) ≤
            PairCorrelationSum
              (shiftedCoprimeCorrelationWitness
                cutoff level termBound momentBound) shifts := by
  filter_upwards
      [eventually_normalized_shiftedInteraction_le_genericQuarter_add_collision
        termBound momentBound] with cutoff hInteraction
  intro terms hTerms ambient level residue shifts hAmbient hLevel hResidue hIndependent
  have hTermsBounds : 2 ≤ terms ∧ terms ≤ termBound := by
    simpa only [Finset.mem_Icc] using hTerms
  exact normalized_shiftedAssignmentLocalTerm_le_coprimePairCorrelationSum
    hAmbient hTermsBounds.1 hTermsBounds.2 shifts hIndependent
      (hInteraction terms hTerms shifts hLevel hResidue)

end Submission.SieveShiftedCoprimeCorrelationLocal
