import Submission.SieveShiftedAssignmentEuler

open scoped BigOperators

namespace Submission.SieveShiftedTotalEuler

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveShiftedAssignmentEuler
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairChoiceEnvelope
open Submission.SieveShiftedRefinedAssignmentSum
open Submission.SieveSignedPattern

noncomputable def shiftedTotalDecayedEulerCoefficient
    (level terms wModulus : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    |assignmentCoefficient level assignment| *
      shiftedAssignmentDecayedEulerCoefficient assignment

lemma shiftedTotalDecayedEulerCoefficient_nonnegative
    (level terms wModulus : ℕ) :
    0 ≤ shiftedTotalDecayedEulerCoefficient level terms wModulus := by
  unfold shiftedTotalDecayedEulerCoefficient
  exact Finset.sum_nonneg fun assignment hAssignment =>
    mul_nonneg (abs_nonneg _)
      (shiftedAssignmentDecayedEulerCoefficient_nonnegative assignment)

theorem shiftedRefinedSignedAssignmentInteractionBound_le_totalEuler
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    shiftedRefinedSignedAssignmentInteractionBound level wModulus shifts ≤
      shiftedTotalDecayedEulerCoefficient level terms wModulus *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  unfold shiftedRefinedSignedAssignmentInteractionBound
    shiftedTotalDecayedEulerCoefficient
  calc
    (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
        |assignmentCoefficient level assignment| *
          shiftedRefinedAssignmentInteractionTerm shifts assignment) ≤
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
          (|assignmentCoefficient level assignment| *
            shiftedAssignmentDecayedEulerCoefficient assignment) *
              shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      apply Finset.sum_le_sum
      intro assignment hAssignment
      calc
        |assignmentCoefficient level assignment| *
            shiftedRefinedAssignmentInteractionTerm shifts assignment ≤
            |assignmentCoefficient level assignment| *
              (shiftedAssignmentDecayedEulerCoefficient assignment *
                shiftedSqrtPairDivisorEnvelopeProduct shifts) :=
          mul_le_mul_of_nonneg_left
            (shiftedRefinedAssignmentInteractionTerm_le_assignmentEuler
              shifts assignment) (abs_nonneg _)
        _ = (|assignmentCoefficient level assignment| *
              shiftedAssignmentDecayedEulerCoefficient assignment) *
                shiftedSqrtPairDivisorEnvelopeProduct shifts := by
          ring
    _ = (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
          |assignmentCoefficient level assignment| *
            shiftedAssignmentDecayedEulerCoefficient assignment) *
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      rw [Finset.sum_mul]

theorem abs_shifted_signedAssignmentInteractionError_le_totalEuler
    {ambient terms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (shifts : Fin terms → ZMod ambient) :
    |signedAssignmentInteractionError level wModulus residue
        (shiftedFamily shifts)| ≤
      shiftedTotalDecayedEulerCoefficient level terms wModulus *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  exact (abs_shifted_signedAssignmentInteractionError_le_refined
    hResidue shifts).trans
      (shiftedRefinedSignedAssignmentInteractionBound_le_totalEuler
        level wModulus shifts)

theorem abs_normalized_shifted_signedAssignmentInteractionError_le_totalEuler
    {ambient terms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (shifts : Fin terms → ZMod ambient)
    (hNormalizer : 0 ≤ majorantNormalizer wModulus level) :
    |majorantNormalizer wModulus level ^ terms *
        signedAssignmentInteractionError level wModulus residue
          (shiftedFamily shifts)| ≤
      (majorantNormalizer wModulus level ^ terms *
        shiftedTotalDecayedEulerCoefficient level terms wModulus) *
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  calc
    |majorantNormalizer wModulus level ^ terms *
        signedAssignmentInteractionError level wModulus residue
          (shiftedFamily shifts)| ≤
        majorantNormalizer wModulus level ^ terms *
          shiftedRefinedSignedAssignmentInteractionBound level wModulus shifts :=
      abs_normalized_shifted_signedAssignmentInteractionError_le_refined
        hResidue shifts hNormalizer
    _ ≤ majorantNormalizer wModulus level ^ terms *
          (shiftedTotalDecayedEulerCoefficient level terms wModulus *
            shiftedSqrtPairDivisorEnvelopeProduct shifts) := by
      exact mul_le_mul_of_nonneg_left
        (shiftedRefinedSignedAssignmentInteractionBound_le_totalEuler
          level wModulus shifts)
        (pow_nonneg hNormalizer terms)
    _ = (majorantNormalizer wModulus level ^ terms *
          shiftedTotalDecayedEulerCoefficient level terms wModulus) *
            shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      ring

end Submission.SieveShiftedTotalEuler
