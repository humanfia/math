import Submission.SieveAllocationPrimeDecay

open scoped BigOperators

namespace Submission.SieveAllocationSubsetOuter

open Finset
open Submission.LinearForms
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveIndependentMain
open Submission.SieveSelectionPattern
open Submission.SieveSelectionDensityDecay
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion
open Submission.SieveSelbergTransformEnvelope

noncomputable def allocationPrimeDecayWeight (forms prime : ℕ) : ℝ :=
  normalizedAllocationLocalWeightConstant forms * ((1 : ℝ) / prime) ^ 2

lemma allocationPrimeDecayWeight_nonnegative (forms prime : ℕ) :
    0 ≤ allocationPrimeDecayWeight forms prime := by
  unfold allocationPrimeDecayWeight
  exact mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative forms)
    (sq_nonneg _)

theorem normalizedSignedAssignmentInteractionError_abs_le_subsetSum
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime wModulus)
    (hFamily : ∀ prime ∈ assignmentPrimeRange level forms,
      AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |signedAssignmentInteractionError level wModulus residue family| ≤
      normalizedAllocationFixedKernel wModulus constant ^ forms *
        ∑ subset ∈ assignmentPrimeSubsetRange level forms,
          ∏ prime ∈ subset, allocationPrimeDecayWeight forms prime := by
  rw [signedAssignmentInteractionError_eq_primeSubsetOuter hResidue family]
  unfold signedPrimeSubsetOuterInteractionError
  simp_rw [primeSubsetOuter_inner_eq_fixedSubset family]
  let scale := (((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms
  let fixedKernel := normalizedAllocationFixedKernel wModulus constant ^ forms
  have hScale : 0 ≤ scale := by
    unfold scale
    exact pow_nonneg (mul_nonneg (sq_nonneg _)
      (Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative hLevel hW)) _
  have hFixedKernel : 0 ≤ fixedKernel := by
    unfold fixedKernel
    exact pow_nonneg (normalizedAllocationFixedKernel_nonnegative wModulus constant) _
  calc
    scale * |∑ subset ∈ assignmentPrimeSubsetRange level forms,
        fixedSubsetSignedInteraction level wModulus residue family subset| ≤
      scale * ∑ subset ∈ assignmentPrimeSubsetRange level forms,
        |fixedSubsetSignedInteraction level wModulus residue family subset| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hScale
    _ = ∑ subset ∈ assignmentPrimeSubsetRange level forms,
        scale * |fixedSubsetSignedInteraction
          level wModulus residue family subset| := by rw [Finset.mul_sum]
    _ ≤ ∑ subset ∈ assignmentPrimeSubsetRange level forms,
        fixedKernel * ∏ prime ∈ subset,
          allocationPrimeDecayWeight forms prime := by
      apply Finset.sum_le_sum
      intro subset hSubset
      have hSubsetData := Finset.mem_erase.mp hSubset
      have hSubsetRange := Finset.mem_powerset.mp hSubsetData.2
      by_cases hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime
      · have hFamilySubset : ∀ prime ∈ subset,
            AffineForm.AdmissibleFamilyMod (N := prime) family :=
          fun prime hPrime => hFamily prime (hSubsetRange hPrime)
        have hBound := normalizedFixedSubsetSignedInteraction_abs_le_primeDecayProduct
          (residue := residue) family hLevel hSubset hCoprime hFamilySubset
            hW hConstant hEnvelope
        simpa [scale, fixedKernel, allocationPrimeDecayWeight,
          ← Finset.prod_coe_sort subset] using hBound
      · push Not at hCoprime
        obtain ⟨prime, hPrime, hNotCoprime⟩ := hCoprime
        rw [fixedSubsetSignedInteraction_eq_zero_of_not_coprime family
          ⟨prime, hPrime, hNotCoprime⟩, abs_zero, mul_zero]
        exact mul_nonneg hFixedKernel (Finset.prod_nonneg fun prime hPrime =>
          allocationPrimeDecayWeight_nonnegative forms prime)
    _ = fixedKernel * ∑ subset ∈ assignmentPrimeSubsetRange level forms,
        ∏ prime ∈ subset, allocationPrimeDecayWeight forms prime := by
      rw [Finset.mul_sum]
    _ = _ := by rfl

lemma sum_assignmentPrimeSubsetRange_prod_eq
    (level forms : ℕ) :
    (∑ subset ∈ assignmentPrimeSubsetRange level forms,
        ∏ prime ∈ subset, allocationPrimeDecayWeight forms prime) =
      (∏ prime ∈ assignmentPrimeRange level forms,
        (1 + allocationPrimeDecayWeight forms prime)) - 1 := by
  let range := assignmentPrimeRange level forms
  let weight := allocationPrimeDecayWeight forms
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

theorem normalizedSignedAssignmentInteractionError_abs_le_eulerProduct
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime wModulus)
    (hFamily : ∀ prime ∈ assignmentPrimeRange level forms,
      AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |signedAssignmentInteractionError level wModulus residue family| ≤
      normalizedAllocationFixedKernel wModulus constant ^ forms *
        ((∏ prime ∈ assignmentPrimeRange level forms,
          (1 + allocationPrimeDecayWeight forms prime)) - 1) := by
  rw [← sum_assignmentPrimeSubsetRange_prod_eq level forms]
  exact normalizedSignedAssignmentInteractionError_abs_le_subsetSum
    family hLevel hResidue hFamily hW hConstant hEnvelope

end Submission.SieveAllocationSubsetOuter
