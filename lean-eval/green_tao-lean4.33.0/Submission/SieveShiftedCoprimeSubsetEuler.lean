import Submission.SieveShiftedSignedSubsetEuler

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeSubsetEuler

open Finset
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveSelectionDensityDecay
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedFixedSubsetPrimeDecay
open Submission.SieveShiftedSignedSubsetEuler
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion

noncomputable def coprimeShiftedAllocationPrimeDecayWeight
    {ambient terms : ℕ} (wModulus prime : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  if wModulus.Coprime prime then
    shiftedAllocationPrimeDecayWeight prime shifts
  else 0

lemma coprimeShiftedAllocationPrimeDecayWeight_nonnegative
    {ambient terms : ℕ} (wModulus prime : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ coprimeShiftedAllocationPrimeDecayWeight wModulus prime shifts := by
  unfold coprimeShiftedAllocationPrimeDecayWeight
  split_ifs
  · exact shiftedAllocationPrimeDecayWeight_nonnegative prime shifts
  · exact le_rfl

theorem normalized_shifted_signedAssignmentInteractionError_abs_le_coprimeSubsetSum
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
            coprimeShiftedAllocationPrimeDecayWeight
              wModulus prime shifts := by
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
          coprimeShiftedAllocationPrimeDecayWeight
            wModulus prime shifts := by
      apply Finset.sum_le_sum
      intro subset hSubset
      by_cases hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime
      · have hBound :=
          normalized_shifted_fixedSubsetSignedInteraction_abs_le_primeDecayProduct
            (residue := residue) shifts hLevel hSubset hCoprime
              hW hConstant hEnvelope
        have hBound' :
            scale * |fixedSubsetSignedInteraction level wModulus residue
                (shiftedFamily shifts) subset| ≤
              fixedKernel * ∏ prime ∈ subset,
                shiftedAllocationPrimeDecayWeight prime shifts := by
          simpa [scale, fixedKernel, shiftedAllocationPrimeDecayWeight,
            ← Finset.prod_coe_sort subset] using hBound
        calc
          scale * |fixedSubsetSignedInteraction level wModulus residue
              (shiftedFamily shifts) subset| ≤
            fixedKernel * ∏ prime ∈ subset,
              shiftedAllocationPrimeDecayWeight prime shifts := hBound'
          _ = fixedKernel * ∏ prime ∈ subset,
              coprimeShiftedAllocationPrimeDecayWeight
                wModulus prime shifts := by
            congr 1
            apply Finset.prod_congr rfl
            intro prime hPrime
            simp [coprimeShiftedAllocationPrimeDecayWeight,
              hCoprime prime hPrime]
      · push Not at hCoprime
        obtain ⟨prime, hPrime, hNotCoprime⟩ := hCoprime
        rw [fixedSubsetSignedInteraction_eq_zero_of_not_coprime
          (shiftedFamily shifts) ⟨prime, hPrime, hNotCoprime⟩,
          abs_zero, mul_zero]
        have hProductZero :
            (∏ factor ∈ subset,
              coprimeShiftedAllocationPrimeDecayWeight
                wModulus factor shifts) = 0 := by
          apply Finset.prod_eq_zero hPrime
          simp [coprimeShiftedAllocationPrimeDecayWeight, hNotCoprime]
        rw [hProductZero, mul_zero]
    _ = fixedKernel * ∑ subset ∈ assignmentPrimeSubsetRange level terms,
        ∏ prime ∈ subset,
          coprimeShiftedAllocationPrimeDecayWeight
            wModulus prime shifts := by
      rw [Finset.mul_sum]
    _ = _ := by rfl

lemma sum_assignmentPrimeSubsetRange_coprimeShifted_prod_eq
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∑ subset ∈ assignmentPrimeSubsetRange level terms,
        ∏ prime ∈ subset,
          coprimeShiftedAllocationPrimeDecayWeight
            wModulus prime shifts) =
      (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + coprimeShiftedAllocationPrimeDecayWeight
          wModulus prime shifts)) - 1 := by
  let range := assignmentPrimeRange level terms
  let weight := fun prime =>
    coprimeShiftedAllocationPrimeDecayWeight wModulus prime shifts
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
      exact (sub_eq_iff_eq_add.mpr
        (by simpa only [Finset.prod_empty] using hErase.symm)).symm
    _ = (∏ prime ∈ range, (1 + weight prime)) - 1 := by
      rw [← hExpansion]

theorem normalized_shifted_signedAssignmentInteractionError_abs_le_coprimeEulerProduct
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
          (1 + coprimeShiftedAllocationPrimeDecayWeight
            wModulus prime shifts)) - 1) := by
  rw [← sum_assignmentPrimeSubsetRange_coprimeShifted_prod_eq
    level wModulus shifts]
  exact
    normalized_shifted_signedAssignmentInteractionError_abs_le_coprimeSubsetSum
      shifts hLevel hResidue hW hConstant hEnvelope

end Submission.SieveShiftedCoprimeSubsetEuler
