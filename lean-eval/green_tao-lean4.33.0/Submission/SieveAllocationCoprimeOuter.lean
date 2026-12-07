import Submission.SieveAllocationSubsetOuter

open scoped BigOperators

namespace Submission.SieveAllocationCoprimeOuter

open Finset
open Submission.LinearForms
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveAllocationSubsetOuter
open Submission.SieveIndependentMain
open Submission.SieveSelectionPattern
open Submission.SieveSelectionDensityDecay
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion
open Submission.SieveSelbergTransformEnvelope

noncomputable def coprimeAllocationPrimeDecayWeight
    (wModulus forms prime : ℕ) : ℝ :=
  if wModulus.Coprime prime then allocationPrimeDecayWeight forms prime else 0

lemma coprimeAllocationPrimeDecayWeight_nonnegative
    (wModulus forms prime : ℕ) :
    0 ≤ coprimeAllocationPrimeDecayWeight wModulus forms prime := by
  unfold coprimeAllocationPrimeDecayWeight
  split_ifs
  · exact allocationPrimeDecayWeight_nonnegative forms prime
  · exact le_rfl

theorem normalizedSignedAssignmentInteractionError_abs_le_coprimeSubsetSum
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime wModulus)
    (hFamily : ∀ prime ∈ assignmentPrimeRange level forms,
      wModulus.Coprime prime →
        AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |signedAssignmentInteractionError level wModulus residue family| ≤
      normalizedAllocationFixedKernel wModulus constant ^ forms *
        ∑ subset ∈ assignmentPrimeSubsetRange level forms,
          ∏ prime ∈ subset,
            coprimeAllocationPrimeDecayWeight wModulus forms prime := by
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
          coprimeAllocationPrimeDecayWeight wModulus forms prime := by
      apply Finset.sum_le_sum
      intro subset hSubset
      have hSubsetData := Finset.mem_erase.mp hSubset
      have hSubsetRange := Finset.mem_powerset.mp hSubsetData.2
      by_cases hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime
      · have hFamilySubset : ∀ prime ∈ subset,
            AffineForm.AdmissibleFamilyMod (N := prime) family :=
          fun prime hPrime =>
            hFamily prime (hSubsetRange hPrime) (hCoprime prime hPrime)
        have hBound := normalizedFixedSubsetSignedInteraction_abs_le_primeDecayProduct
          (residue := residue) family hLevel hSubset hCoprime hFamilySubset
            hW hConstant hEnvelope
        have hBound' :
            scale * |fixedSubsetSignedInteraction
                level wModulus residue family subset| ≤
              fixedKernel * ∏ prime ∈ subset,
                allocationPrimeDecayWeight forms prime := by
          simpa [scale, fixedKernel, allocationPrimeDecayWeight,
            ← Finset.prod_coe_sort subset] using hBound
        calc
          scale * |fixedSubsetSignedInteraction
              level wModulus residue family subset| ≤
            fixedKernel * ∏ prime ∈ subset,
              allocationPrimeDecayWeight forms prime := hBound'
          _ = fixedKernel * ∏ prime ∈ subset,
              coprimeAllocationPrimeDecayWeight wModulus forms prime := by
            congr 1
            apply Finset.prod_congr rfl
            intro factor hFactor
            simp [coprimeAllocationPrimeDecayWeight, hCoprime factor hFactor]
      · push Not at hCoprime
        obtain ⟨prime, hPrime, hNotCoprime⟩ := hCoprime
        rw [fixedSubsetSignedInteraction_eq_zero_of_not_coprime family
          ⟨prime, hPrime, hNotCoprime⟩, abs_zero, mul_zero]
        have hProductZero :
            (∏ factor ∈ subset,
              coprimeAllocationPrimeDecayWeight wModulus forms factor) = 0 := by
          apply Finset.prod_eq_zero hPrime
          simp [coprimeAllocationPrimeDecayWeight, hNotCoprime]
        rw [hProductZero, mul_zero]
    _ = fixedKernel * ∑ subset ∈ assignmentPrimeSubsetRange level forms,
        ∏ prime ∈ subset,
          coprimeAllocationPrimeDecayWeight wModulus forms prime := by
      rw [Finset.mul_sum]
    _ = _ := by rfl

lemma sum_assignmentPrimeSubsetRange_coprime_prod_eq
    (level wModulus forms : ℕ) :
    (∑ subset ∈ assignmentPrimeSubsetRange level forms,
        ∏ prime ∈ subset,
          coprimeAllocationPrimeDecayWeight wModulus forms prime) =
      (∏ prime ∈ assignmentPrimeRange level forms,
        (1 + coprimeAllocationPrimeDecayWeight wModulus forms prime)) - 1 := by
  let range := assignmentPrimeRange level forms
  let weight := coprimeAllocationPrimeDecayWeight wModulus forms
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
        ∏ prime ∈ subset, weight prime) - 1 := by
      have hErase := Finset.sum_erase_add range.powerset
        (fun subset => ∏ prime ∈ subset, weight prime) hEmpty
      simpa using (sub_eq_iff_eq_add.mpr hErase.symm)
    _ = (∏ prime ∈ range, (1 + weight prime)) - 1 := by rw [← hExpansion]

theorem normalizedSignedAssignmentInteractionError_abs_le_coprimeEulerProduct
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (hLevel : 3 ≤ level)
    (hResidue : residue.Coprime wModulus)
    (hFamily : ∀ prime ∈ assignmentPrimeRange level forms,
      wModulus.Coprime prime →
        AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |signedAssignmentInteractionError level wModulus residue family| ≤
      normalizedAllocationFixedKernel wModulus constant ^ forms *
        ((∏ prime ∈ assignmentPrimeRange level forms,
          (1 + coprimeAllocationPrimeDecayWeight wModulus forms prime)) - 1) := by
  rw [← sum_assignmentPrimeSubsetRange_coprime_prod_eq level wModulus forms]
  exact normalizedSignedAssignmentInteractionError_abs_le_coprimeSubsetSum
    family hLevel hResidue hFamily hW hConstant hEnvelope

end Submission.SieveAllocationCoprimeOuter
