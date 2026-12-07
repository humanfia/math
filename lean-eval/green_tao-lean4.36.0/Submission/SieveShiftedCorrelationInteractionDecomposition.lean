import Submission.SievePrimorialLocalTerm
import Submission.SieveShiftedCorrelationGenericTail

open scoped BigOperators Topology

namespace Submission.SieveShiftedCorrelationInteractionDecomposition

open Filter Finset
open Submission.SieveAllocationCoprimeOuter
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePrimorialLocalTerm
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeEulerSeparation
open Submission.SieveShiftedCoprimeSubsetEuler
open Submission.SieveShiftedCorrelationGenericTail
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedFamilyLocal
open Submission.SieveSignedPrimeOuter

theorem normalized_shiftedInteraction_le_generic_add_collision
    {ambient terms level cutoff residue : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime (primorial cutoff)) :
    |majorantNormalizer (primorial cutoff) level ^ terms *
        signedAssignmentInteractionError level (primorial cutoff) residue
          (shiftedFamily shifts)| ≤
      normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ terms *
          ((∏ prime ∈ assignmentPrimeRange level terms,
            (1 + coprimeAllocationPrimeDecayWeight
              (primorial cutoff) terms prime)) - 1) *
          (∏ pair ∈
              Submission.SieveCollisionPairBound.distinctFormPairs terms,
            coprimeShiftedPairCollisionEulerProduct
              (primorial cutoff) level terms
                (shifts pair.1) (shifts pair.2)) +
        normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ terms *
          ((∏ pair ∈
              Submission.SieveCollisionPairBound.distinctFormPairs terms,
            coprimeShiftedPairCollisionEulerProduct
              (primorial cutoff) level terms
                (shifts pair.1) (shifts pair.2)) - 1) := by
  let kernel := normalizedAllocationFixedKernel (primorial cutoff)
      (primorialTransformEnvelopeConstant cutoff) ^ terms
  let generic := ∏ prime ∈ assignmentPrimeRange level terms,
    (1 + coprimeAllocationPrimeDecayWeight
      (primorial cutoff) terms prime)
  let collision := ∏ pair ∈
      Submission.SieveCollisionPairBound.distinctFormPairs terms,
    coprimeShiftedPairCollisionEulerProduct
      (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)
  have hActual := normalizedSignedAssignmentInteractionError_abs_le_amplified
    (cutoff := cutoff) (residue := residue) (shiftedFamily shifts) hLevel
  have hEuler :=
    normalized_shifted_signedAssignmentInteractionError_abs_le_coprimeEulerProduct
      shifts hLevel hResidue (primorial_pos cutoff)
        (primorialTransformEnvelopeConstant_nonnegative cutoff)
        (fixedModulusTransformErrorEnvelope_primorial_le cutoff)
  have hKernelNonnegative : 0 ≤ kernel := by
    unfold kernel
    exact pow_nonneg
      (normalizedAllocationFixedKernel_nonnegative
        (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) terms
  have hSeparated :
      (∏ prime ∈ assignmentPrimeRange level terms,
          (1 + coprimeShiftedAllocationPrimeDecayWeight
            (primorial cutoff) prime shifts)) - 1 ≤
        generic * collision - 1 := by
    simpa only [generic, collision] using
      coprimeShifted_decayEulerProduct_sub_one_le_generic_mul_pairProducts_sub_one
        (primorial cutoff) level shifts
  calc
    |majorantNormalizer (primorial cutoff) level ^ terms *
        signedAssignmentInteractionError level (primorial cutoff) residue
          (shiftedFamily shifts)| ≤
      (((((primorial cutoff : ℕ) : ℝ) /
            Nat.totient (primorial cutoff)) ^ 2 *
          majorantNormalizer (primorial cutoff) level) ^ terms) *
        |signedAssignmentInteractionError level (primorial cutoff) residue
          (shiftedFamily shifts)| := hActual
    _ ≤ kernel *
        ((∏ prime ∈ assignmentPrimeRange level terms,
          (1 + coprimeShiftedAllocationPrimeDecayWeight
            (primorial cutoff) prime shifts)) - 1) := by
      simpa only [kernel] using hEuler
    _ ≤ kernel * (generic * collision - 1) :=
      mul_le_mul_of_nonneg_left hSeparated hKernelNonnegative
    _ = kernel * (generic - 1) * collision +
        kernel * (collision - 1) := by ring
    _ = _ := by rfl

theorem eventually_normalized_shiftedInteraction_le_genericQuarter_add_collision
    (termBound momentBound : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ terms ∈ Icc 2 termBound,
        ∀ {ambient level residue : ℕ}
          (shifts : Fin terms → ZMod ambient),
          3 ≤ level →
          residue.Coprime (primorial cutoff) →
          |majorantNormalizer (primorial cutoff) level ^ terms *
              signedAssignmentInteractionError level
                (primorial cutoff) residue (shiftedFamily shifts)| ≤
            (shiftedCorrelationEulerScale termBound momentBound / 4) *
                (∏ pair ∈
                    Submission.SieveCollisionPairBound.distinctFormPairs terms,
                  shiftedPairCollisionEulerProduct
                    level terms (shifts pair.1) (shifts pair.2)) +
              normalizedAllocationFixedKernel (primorial cutoff)
                  (primorialTransformEnvelopeConstant cutoff) ^ terms *
                ((∏ pair ∈
                    Submission.SieveCollisionPairBound.distinctFormPairs terms,
                  coprimeShiftedPairCollisionEulerProduct
                    (primorial cutoff) level terms
                      (shifts pair.1) (shifts pair.2)) - 1) := by
  filter_upwards
      [eventually_primorialGenericTail_mul_coprimeShiftedPairProducts_le
        termBound momentBound] with cutoff hTail
  intro terms hTerms ambient level residue shifts hLevel hResidue
  have hDecomposition := normalized_shiftedInteraction_le_generic_add_collision
    shifts hLevel hResidue
  have hGeneric := hTail terms hTerms level shifts
  exact hDecomposition.trans (add_le_add hGeneric le_rfl)

end Submission.SieveShiftedCorrelationInteractionDecomposition
