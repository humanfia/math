import Submission.SieveShiftedPrimeProduct

open scoped BigOperators

namespace Submission.SieveShiftedAssignmentSum

open Finset
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedPrimeProduct
open Submission.SieveSignedPattern

noncomputable def shiftedSignedAssignmentInteractionBound
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    |assignmentCoefficient level assignment| *
      ∑ prime ∈ Submission.SieveCollisionDensityBound.collisionPrimeSupport assignment,
        shiftedPrimeLocalInteractionBound prime shifts assignment *
          ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
            shiftedPrimeLocalMajorant other assignment

lemma shiftedSignedAssignmentInteractionBound_nonnegative
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedSignedAssignmentInteractionBound level wModulus shifts := by
  unfold shiftedSignedAssignmentInteractionBound
  apply Finset.sum_nonneg
  intro assignment hAssignment
  apply mul_nonneg (abs_nonneg _)
  apply Finset.sum_nonneg
  intro prime hPrime
  apply mul_nonneg
  · exact shiftedPrimeLocalInteractionBound_nonnegative shifts assignment
  · exact Finset.prod_nonneg fun other hOther =>
      shiftedPrimeLocalMajorant_nonnegative assignment

theorem shifted_signedAssignmentInteractionAbsoluteBound_le
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) :
    signedAssignmentInteractionAbsoluteBound level wModulus residue
        (shiftedFamily shifts) ≤
      shiftedSignedAssignmentInteractionBound level wModulus shifts := by
  unfold signedAssignmentInteractionAbsoluteBound
    shiftedSignedAssignmentInteractionBound
  apply Finset.sum_le_sum
  intro assignment hAssignment
  have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [totalAssignmentLocalDensity_eq (shiftedFamily shifts) assignment
    (mem_squarefreeDivisorAssignments.mp hData.1).1]
  exact shifted_assignmentDensityDifference_le_primeSum shifts assignment
    hData.1 hData.2

theorem abs_shifted_signedAssignmentInteractionError_le
    {ambient terms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (shifts : Fin terms → ZMod ambient) :
    |signedAssignmentInteractionError level wModulus residue
        (shiftedFamily shifts)| ≤
      shiftedSignedAssignmentInteractionBound level wModulus shifts := by
  exact (abs_signedAssignmentInteractionError_le hResidue (shiftedFamily shifts)).trans
    (shifted_signedAssignmentInteractionAbsoluteBound_le shifts)

theorem abs_normalized_shifted_signedAssignmentInteractionError_le
    {ambient terms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (shifts : Fin terms → ZMod ambient)
    (hNormalizer : 0 ≤ majorantNormalizer wModulus level) :
    |majorantNormalizer wModulus level ^ terms *
        signedAssignmentInteractionError level wModulus residue
          (shiftedFamily shifts)| ≤
      majorantNormalizer wModulus level ^ terms *
        shiftedSignedAssignmentInteractionBound level wModulus shifts := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hNormalizer terms)]
  exact mul_le_mul_of_nonneg_left
    (abs_shifted_signedAssignmentInteractionError_le hResidue shifts)
    (pow_nonneg hNormalizer terms)

end Submission.SieveShiftedAssignmentSum
