import Submission.SieveCollisionDensityBound

open scoped BigOperators

namespace Submission.SieveCollisionInteractionBound

open Finset
open Submission.LinearForms
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveEulerLocalProduct
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime
open Submission.SieveSignedPattern

noncomputable def signedAssignmentCollisionPrimeBound
    (level forms wModulus : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
    |assignmentCoefficient level assignment| *
      ∑ prime ∈ collisionPrimeSupport assignment,
        (2 * ((1 : ℝ) / prime) ^ 2) *
          ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
            primeLocalCardinalityBound other assignment

lemma signedAssignmentCollisionPrimeBound_nonnegative
    (level forms wModulus : ℕ) :
    0 ≤ signedAssignmentCollisionPrimeBound level forms wModulus := by
  unfold signedAssignmentCollisionPrimeBound
  apply sum_nonneg
  intro assignment hAssignment
  apply mul_nonneg (abs_nonneg _)
  apply sum_nonneg
  intro prime hPrime
  apply mul_nonneg
  · positivity
  · exact prod_nonneg fun other hOther =>
      primeLocalCardinalityBound_nonnegative assignment

theorem signedAssignmentInteractionAbsoluteBound_le_collisionPrimeBound
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family) :
    signedAssignmentInteractionAbsoluteBound level (primorial w) residue family ≤
      signedAssignmentCollisionPrimeBound level forms (primorial w) := by
  unfold signedAssignmentInteractionAbsoluteBound
    signedAssignmentCollisionPrimeBound
  apply sum_le_sum
  intro assignment hAssignment
  have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [totalAssignmentLocalDensity_eq family assignment
    (mem_squarefreeDivisorAssignments.mp hData.1).1]
  exact assignmentDensityDifference_le_collisionPrimeSum hBound hResidue family
    hBounded hAmbient assignment hData.1 hData.2

theorem abs_signedAssignmentInteractionError_le_collisionPrimeBound
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family) :
    |signedAssignmentInteractionError level (primorial w) residue family| ≤
      signedAssignmentCollisionPrimeBound level forms (primorial w) := by
  calc
    |signedAssignmentInteractionError level (primorial w) residue family| ≤
        signedAssignmentInteractionAbsoluteBound level (primorial w) residue family :=
      abs_signedAssignmentInteractionError_le hResidue family
    _ ≤ signedAssignmentCollisionPrimeBound level forms (primorial w) :=
      signedAssignmentInteractionAbsoluteBound_le_collisionPrimeBound hBound hResidue
        family hBounded hAmbient

theorem abs_normalized_signedAssignmentInteractionError_le_collisionPrimeBound
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (hNormalizer : 0 ≤ majorantNormalizer (primorial w) level) :
    |majorantNormalizer (primorial w) level ^ forms *
        signedAssignmentInteractionError level (primorial w) residue family| ≤
      majorantNormalizer (primorial w) level ^ forms *
        signedAssignmentCollisionPrimeBound level forms (primorial w) := by
  calc
    |majorantNormalizer (primorial w) level ^ forms *
        signedAssignmentInteractionError level (primorial w) residue family| ≤
        majorantNormalizer (primorial w) level ^ forms *
          signedAssignmentInteractionAbsoluteBound level (primorial w) residue family :=
      abs_normalized_signedAssignmentInteractionError_le hResidue family hNormalizer
    _ ≤ majorantNormalizer (primorial w) level ^ forms *
        signedAssignmentCollisionPrimeBound level forms (primorial w) :=
      mul_le_mul_of_nonneg_left
        (signedAssignmentInteractionAbsoluteBound_le_collisionPrimeBound hBound hResidue
          family hBounded hAmbient)
        (pow_nonneg hNormalizer forms)

end Submission.SieveCollisionInteractionBound
