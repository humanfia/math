import Submission.SieveAllocationSubsetOuter
import Submission.SieveShiftedFixedSubsetPrimeDecay

open scoped BigOperators

namespace Submission.SieveShiftedSignedSubsetEuler

open Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveSelectionDensityDecay
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedFixedSubsetPrimeDecay
open Submission.SieveShiftedPairCollisionBonus
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion

noncomputable def shiftedAllocationPrimeDecayWeight
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  normalizedAllocationLocalWeightConstant terms *
    (((1 : ℝ) / prime) ^ 2 +
      shiftedPrimePairCollisionEnvelope prime shifts)

lemma shiftedAllocationPrimeDecayWeight_nonnegative
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedAllocationPrimeDecayWeight prime shifts := by
  unfold shiftedAllocationPrimeDecayWeight
  exact mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
    (add_nonneg (sq_nonneg _)
      (shiftedPrimePairCollisionEnvelope_nonnegative prime shifts))

theorem normalized_shifted_signedAssignmentInteractionError_abs_le_subsetSum
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime wModulus)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) ^ terms) *
      |signedAssignmentInteractionError level wModulus residue
        (shiftedFamily shifts)| ≤
      normalizedAllocationFixedKernel wModulus constant ^ terms *
        ∑ subset ∈ assignmentPrimeSubsetRange level terms,
          ∏ prime ∈ subset,
            shiftedAllocationPrimeDecayWeight prime shifts := by
  rw [signedAssignmentInteractionError_eq_primeSubsetOuter
    hResidue (shiftedFamily shifts)]
  unfold signedPrimeSubsetOuterInteractionError
  simp_rw [primeSubsetOuter_inner_eq_fixedSubset (shiftedFamily shifts)]
  let scale := (((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    majorantNormalizer wModulus level) ^ terms
  let fixedKernel := normalizedAllocationFixedKernel wModulus constant ^ terms
  have hScale : 0 ≤ scale := by
    unfold scale
    exact pow_nonneg (mul_nonneg (sq_nonneg _)
      (Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
        hLevel hW)) _
  have hFixedKernel : 0 ≤ fixedKernel := by
    unfold fixedKernel
    exact pow_nonneg
      (normalizedAllocationFixedKernel_nonnegative wModulus constant) _
  calc
    scale * |∑ subset ∈ assignmentPrimeSubsetRange level terms,
        fixedSubsetSignedInteraction level wModulus residue
          (shiftedFamily shifts) subset| ≤
      scale * ∑ subset ∈ assignmentPrimeSubsetRange level terms,
        |fixedSubsetSignedInteraction level wModulus residue
          (shiftedFamily shifts) subset| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hScale
    _ = ∑ subset ∈ assignmentPrimeSubsetRange level terms,
        scale * |fixedSubsetSignedInteraction level wModulus residue
          (shiftedFamily shifts) subset| := by rw [Finset.mul_sum]
    _ ≤ ∑ subset ∈ assignmentPrimeSubsetRange level terms,
        fixedKernel * ∏ prime ∈ subset,
          shiftedAllocationPrimeDecayWeight prime shifts := by
      apply Finset.sum_le_sum
      intro subset hSubset
      by_cases hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime
      · have hBound :=
          normalized_shifted_fixedSubsetSignedInteraction_abs_le_primeDecayProduct
            (residue := residue) shifts hLevel hSubset hCoprime
              hW hConstant hEnvelope
        simpa [scale, fixedKernel, shiftedAllocationPrimeDecayWeight,
          ← Finset.prod_coe_sort subset] using hBound
      · push Not at hCoprime
        obtain ⟨prime, hPrime, hNotCoprime⟩ := hCoprime
        rw [fixedSubsetSignedInteraction_eq_zero_of_not_coprime
          (shiftedFamily shifts) ⟨prime, hPrime, hNotCoprime⟩,
          abs_zero, mul_zero]
        exact mul_nonneg hFixedKernel
          (Finset.prod_nonneg fun prime hPrime =>
            shiftedAllocationPrimeDecayWeight_nonnegative prime shifts)
    _ = fixedKernel * ∑ subset ∈ assignmentPrimeSubsetRange level terms,
        ∏ prime ∈ subset,
          shiftedAllocationPrimeDecayWeight prime shifts := by
      rw [Finset.mul_sum]
    _ = _ := by rfl

lemma sum_assignmentPrimeSubsetRange_shifted_prod_eq
    {ambient : ℕ} (level terms : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∑ subset ∈ assignmentPrimeSubsetRange level terms,
        ∏ prime ∈ subset,
          shiftedAllocationPrimeDecayWeight prime shifts) =
      (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + shiftedAllocationPrimeDecayWeight prime shifts)) - 1 := by
  let range := assignmentPrimeRange level terms
  let weight := fun prime => shiftedAllocationPrimeDecayWeight prime shifts
  have hEmpty : ∅ ∈ range.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset range)
  have hExpansion :
      (∏ prime ∈ range, (1 + weight prime)) =
        ∑ subset ∈ range.powerset, ∏ prime ∈ subset, weight prime :=
    Finset.prod_one_add range
  rw [assignmentPrimeSubsetRange]
  calc
    (∑ subset ∈ range.powerset.erase ∅,
        ∏ prime ∈ subset, weight prime) =
      (∑ subset ∈ range.powerset,
        ∏ prime ∈ subset, weight prime) -
          ∏ prime ∈ (∅ : Finset ℕ), weight prime := by
      have hErase := Finset.sum_erase_add range.powerset
        (fun subset => ∏ prime ∈ subset, weight prime) hEmpty
      calc
        (∑ subset ∈ range.powerset.erase ∅,
            ∏ prime ∈ subset, weight prime) =
          ((∑ subset ∈ range.powerset.erase ∅,
              ∏ prime ∈ subset, weight prime) +
            ∏ prime ∈ (∅ : Finset ℕ), weight prime) -
              ∏ prime ∈ (∅ : Finset ℕ), weight prime := by ring
        _ = _ := by rw [hErase]
    _ = (∏ prime ∈ range, (1 + weight prime)) - 1 := by
      rw [← hExpansion]
      simp

theorem normalized_shifted_signedAssignmentInteractionError_abs_le_eulerProduct
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime wModulus)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) ^ terms) *
      |signedAssignmentInteractionError level wModulus residue
        (shiftedFamily shifts)| ≤
      normalizedAllocationFixedKernel wModulus constant ^ terms *
        ((∏ prime ∈ assignmentPrimeRange level terms,
          (1 + shiftedAllocationPrimeDecayWeight prime shifts)) - 1) := by
  rw [← sum_assignmentPrimeSubsetRange_shifted_prod_eq level terms shifts]
  exact normalized_shifted_signedAssignmentInteractionError_abs_le_subsetSum
    shifts hLevel hResidue hW hConstant hEnvelope

end Submission.SieveShiftedSignedSubsetEuler
