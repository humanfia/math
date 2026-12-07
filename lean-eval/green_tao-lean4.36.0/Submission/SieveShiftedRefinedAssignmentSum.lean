import Submission.SieveShiftedDistinguishedSubset
import Submission.SieveShiftedAssignmentSum

open scoped BigOperators

namespace Submission.SieveShiftedRefinedAssignmentSum

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveShiftedDistinguishedSubset
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedRefinedPrimeProduct
open Submission.SieveSignedPattern

noncomputable def shiftedRefinedAssignmentInteractionTerm
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  ∑ prime ∈ collisionPrimeSupport assignment,
    ∑ subset ∈ ((assignmentLcm assignment).primeFactors.erase prime).powerset,
      (shiftedDistinguishedGenericSubsetFactor
          (assignmentLcm assignment).primeFactors prime subset shifts assignment +
        shiftedDistinguishedCollisionSubsetFactor
          (assignmentLcm assignment).primeFactors prime subset shifts assignment)

noncomputable def shiftedRefinedSignedAssignmentInteractionBound
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    |assignmentCoefficient level assignment| *
      shiftedRefinedAssignmentInteractionTerm shifts assignment

lemma shiftedRefinedAssignmentInteractionTerm_nonnegative
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedRefinedAssignmentInteractionTerm shifts assignment := by
  unfold shiftedRefinedAssignmentInteractionTerm
  exact Finset.sum_nonneg fun prime hPrime =>
    Finset.sum_nonneg fun subset hSubset =>
      add_nonneg
        (shiftedDistinguishedGenericSubsetFactor_nonnegative _ _ _ shifts assignment)
        (shiftedDistinguishedCollisionSubsetFactor_nonnegative _ _ _ shifts assignment)

lemma shiftedRefinedSignedAssignmentInteractionBound_nonnegative
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedRefinedSignedAssignmentInteractionBound level wModulus shifts := by
  unfold shiftedRefinedSignedAssignmentInteractionBound
  exact Finset.sum_nonneg fun assignment hAssignment =>
    mul_nonneg (abs_nonneg _)
      (shiftedRefinedAssignmentInteractionTerm_nonnegative shifts assignment)

theorem shifted_signedAssignmentInteractionAbsoluteBound_le_refined
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) :
    signedAssignmentInteractionAbsoluteBound level wModulus residue
        (shiftedFamily shifts) ≤
      shiftedRefinedSignedAssignmentInteractionBound level wModulus shifts := by
  unfold signedAssignmentInteractionAbsoluteBound
    shiftedRefinedSignedAssignmentInteractionBound
  apply Finset.sum_le_sum
  intro assignment hAssignment
  have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [totalAssignmentLocalDensity_eq (shiftedFamily shifts) assignment
    (mem_squarefreeDivisorAssignments.mp hData.1).1]
  calc
    |assignmentLocalDensity wModulus residue (shiftedFamily shifts) assignment
          (mem_squarefreeDivisorAssignments.mp hData.1).1 -
        independentAssignmentDensity wModulus assignment| ≤
      ∑ prime ∈ collisionPrimeSupport assignment,
        Submission.SieveShiftedLocalBound.shiftedPrimeLocalInteractionBound
            prime shifts assignment *
          ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
            Submission.SieveShiftedRefinedMajorant.shiftedPrimeRefinedMajorant
              other shifts assignment :=
      shifted_assignmentDensityDifference_le_refinedPrimeSum shifts assignment
        hData.1 hData.2
    _ ≤ shiftedRefinedAssignmentInteractionTerm shifts assignment := by
      unfold shiftedRefinedAssignmentInteractionTerm
      exact Finset.sum_le_sum fun prime hPrime =>
        shifted_interaction_mul_refinedProduct_le_distinguishedSubsetSum
          shifts assignment hPrime

theorem abs_shifted_signedAssignmentInteractionError_le_refined
    {ambient terms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (shifts : Fin terms → ZMod ambient) :
    |signedAssignmentInteractionError level wModulus residue
        (shiftedFamily shifts)| ≤
      shiftedRefinedSignedAssignmentInteractionBound level wModulus shifts := by
  exact (abs_signedAssignmentInteractionError_le hResidue (shiftedFamily shifts)).trans
    (shifted_signedAssignmentInteractionAbsoluteBound_le_refined shifts)

theorem abs_normalized_shifted_signedAssignmentInteractionError_le_refined
    {ambient terms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (shifts : Fin terms → ZMod ambient)
    (hNormalizer : 0 ≤ majorantNormalizer wModulus level) :
    |majorantNormalizer wModulus level ^ terms *
        signedAssignmentInteractionError level wModulus residue
          (shiftedFamily shifts)| ≤
      majorantNormalizer wModulus level ^ terms *
        shiftedRefinedSignedAssignmentInteractionBound level wModulus shifts := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hNormalizer terms)]
  exact mul_le_mul_of_nonneg_left
    (abs_shifted_signedAssignmentInteractionError_le_refined hResidue shifts)
    (pow_nonneg hNormalizer terms)

end Submission.SieveShiftedRefinedAssignmentSum
