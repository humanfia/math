import Submission.SieveCollisionSupport
import Submission.SieveFixedSubsetPatternBound
import Submission.SieveLocalEstimate

open scoped BigOperators

namespace Submission.SieveSelectionDensityDecay

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCollisionSupport
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveFixedSubsetPatternBound
open Submission.SieveHyperplane
open Submission.SieveHyperplanePair
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

lemma selectedSetActualDensity_nonnegative
    {arity forms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (family : Fin forms → AffineForm arity)
    (selected : Finset (Fin forms)) :
    0 ≤ selectedSetActualDensity wModulus residue family prime selected := by
  rw [selectedSetActualDensity, dif_pos hPrime]
  apply configurationAverage_nonneg
  intro point
  apply Finset.prod_nonneg
  intro index hIndex
  exact divisibilityIndicator_nonnegative _ _

lemma selectedSetIndependentDensity_nonnegative
    {forms prime : ℕ} (selected : Finset (Fin forms)) :
    0 ≤ selectedSetIndependentDensity prime selected := by
  unfold selectedSetIndependentDensity
  positivity

lemma selectedSetActualDensity_eq_one_of_card_eq_zero
    {arity forms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (family : Fin forms → AffineForm arity)
    (selected : Finset (Fin forms)) (hZero : selected.card = 0) :
    selectedSetActualDensity wModulus residue family prime selected = 1 := by
  have hEmpty : selected = ∅ := Finset.card_eq_zero.mp hZero
  rw [hEmpty, selectedSetActualDensity, dif_pos hPrime]
  simp

lemma selectedSetIndependentDensity_eq_one_of_card_eq_zero
    {forms prime : ℕ} (selected : Finset (Fin forms)) (hZero : selected.card = 0) :
    selectedSetIndependentDensity prime selected = 1 := by
  unfold selectedSetIndependentDensity
  rw [hZero]
  simp

theorem selectedSetActualDensity_eq_one_div_of_card_eq_one
    {arity forms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (selected : Finset (Fin forms)) (hOne : selected.card = 1) :
    selectedSetActualDensity wModulus residue family prime selected = 1 / prime := by
  obtain ⟨index, rfl⟩ := Finset.card_eq_one.mp hOne
  rw [selectedSetActualDensity, dif_pos hPrime]
  simp only [Finset.prod_singleton]
  exact configurationAverage_wTricked_divisibilityIndicator
    hPrime hPrimeW (family index) (hFamily.1 index)

lemma selectedSetIndependentDensity_eq_one_div_of_card_eq_one
    {forms prime : ℕ} (selected : Finset (Fin forms)) (hOne : selected.card = 1) :
    selectedSetIndependentDensity prime selected = 1 / prime := by
  unfold selectedSetIndependentDensity
  rw [hOne]
  simp

theorem selectedSetActualDensity_le_one_div_sq_of_two_le_card
    {arity forms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (selected : Finset (Fin forms)) (hTwo : 2 ≤ selected.card) :
    selectedSetActualDensity wModulus residue family prime selected ≤
      (1 / prime) ^ 2 := by
  have hOne : 1 < selected.card := by omega
  obtain ⟨first, hFirst, second, hSecond, hNe⟩ := Finset.one_lt_card.mp hOne
  have hSecondErase : second ∈ selected.erase first := by
    simp [hSecond, hNe.symm]
  rw [selectedSetActualDensity, dif_pos hPrime]
  calc
    configurationAverage hPrime.pos (fun point =>
        ∏ index ∈ selected,
          divisibilityIndicator prime
            (wTrickedFormValue wModulus residue family point index)) ≤
        configurationAverage hPrime.pos (fun point =>
          divisibilityIndicator prime
              (wModulus * ((family first).evalMod point).val + residue) *
            divisibilityIndicator prime
              (wModulus * ((family second).evalMod point).val + residue)) := by
      apply configurationAverage_mono
      intro point
      rw [← Finset.insert_erase hFirst, Finset.prod_insert (Finset.notMem_erase _ _)]
      rw [← Finset.insert_erase hSecondErase,
        Finset.prod_insert (Finset.notMem_erase _ _)]
      have hRemainingLeOne :
          (∏ index ∈ selected.erase first |>.erase second,
            divisibilityIndicator prime
              (wModulus * ((family index).evalMod point).val + residue)) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro index hIndex
          exact divisibilityIndicator_nonnegative _ _
        · intro index hIndex
          exact divisibilityIndicator_le_one _ _
      have hFirstNonnegative := divisibilityIndicator_nonnegative prime
        (wModulus * ((family first).evalMod point).val + residue)
      have hSecondNonnegative := divisibilityIndicator_nonnegative prime
        (wModulus * ((family second).evalMod point).val + residue)
      simp only [wTrickedFormValue] at *
      calc
        divisibilityIndicator prime
              (wModulus * ((family first).evalMod point).val + residue) *
            (divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue) *
              ∏ index ∈ selected.erase first |>.erase second,
                divisibilityIndicator prime
                  (wModulus * ((family index).evalMod point).val + residue)) =
            (divisibilityIndicator prime
                (wModulus * ((family first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue)) *
              (∏ index ∈ selected.erase first |>.erase second,
                divisibilityIndicator prime
                  (wModulus * ((family index).evalMod point).val + residue)) := by ring
        _ ≤ (divisibilityIndicator prime
                (wModulus * ((family first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue)) * 1 :=
          mul_le_mul_of_nonneg_left hRemainingLeOne
            (mul_nonneg hFirstNonnegative hSecondNonnegative)
        _ = divisibilityIndicator prime
                (wModulus * ((family first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue) := by ring
    _ = (1 / prime) ^ 2 :=
      configurationAverage_wTricked_divisibilityIndicator_pair hPrime hPrimeW
        (family first) (family second) (hFamily.2 first second hNe)

lemma selectedSetIndependentDensity_le_one_div_sq_of_two_le_card
    {forms prime : ℕ} (hPrime : prime.Prime)
    (selected : Finset (Fin forms)) (hTwo : 2 ≤ selected.card) :
    selectedSetIndependentDensity prime selected ≤ (1 / prime) ^ 2 := by
  unfold selectedSetIndependentDensity
  apply pow_le_pow_of_le_one
  · positivity
  · have hPrimeOne : (1 : ℝ) ≤ prime := by exact_mod_cast hPrime.one_le
    exact (div_le_one (by positivity)).mpr hPrimeOne
  · exact hTwo

theorem selectedSetDensityDifference_eq_zero_of_card_le_one
    {arity forms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (selected : Finset (Fin forms)) (hCard : selected.card ≤ 1) :
    selectedSetActualDensity wModulus residue family prime selected -
        selectedSetIndependentDensity prime selected = 0 := by
  by_cases hZero : selected.card = 0
  · rw [selectedSetActualDensity_eq_one_of_card_eq_zero hPrime family selected hZero,
      selectedSetIndependentDensity_eq_one_of_card_eq_zero selected hZero]
    ring
  · have hOne : selected.card = 1 := by omega
    rw [selectedSetActualDensity_eq_one_div_of_card_eq_one
        hPrime hPrimeW family hFamily selected hOne,
      selectedSetIndependentDensity_eq_one_div_of_card_eq_one selected hOne]
    ring

theorem selectedSetDensityDifference_abs_le_two_mul_inv_sq
    {arity forms prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (selected : Finset (Fin forms)) :
    |selectedSetActualDensity wModulus residue family prime selected -
        selectedSetIndependentDensity prime selected| ≤
      2 * ((1 : ℝ) / prime) ^ 2 := by
  by_cases hCard : selected.card ≤ 1
  · rw [selectedSetDensityDifference_eq_zero_of_card_le_one
      hPrime hPrimeW family hFamily selected hCard, abs_zero]
    positivity
  · have hTwo : 2 ≤ selected.card := by omega
    have hActualNonnegative := selectedSetActualDensity_nonnegative
      (wModulus := wModulus) (residue := residue) hPrime family selected
    have hIndependentNonnegative := selectedSetIndependentDensity_nonnegative
      (prime := prime) selected
    have hActualBound := selectedSetActualDensity_le_one_div_sq_of_two_le_card
      (residue := residue) hPrime hPrimeW family hFamily selected hTwo
    have hIndependentBound := selectedSetIndependentDensity_le_one_div_sq_of_two_le_card
      hPrime selected hTwo
    calc
      |selectedSetActualDensity wModulus residue family prime selected -
          selectedSetIndependentDensity prime selected| ≤
          selectedSetActualDensity wModulus residue family prime selected +
            selectedSetIndependentDensity prime selected := by
        simpa [abs_of_nonneg hActualNonnegative, abs_of_nonneg hIndependentNonnegative]
          using abs_sub_le
            (selectedSetActualDensity wModulus residue family prime selected) 0
            (selectedSetIndependentDensity prime selected)
      _ ≤ (1 / prime) ^ 2 + (1 / prime) ^ 2 := add_le_add hActualBound hIndependentBound
      _ = 2 * ((1 : ℝ) / prime) ^ 2 := by ring

theorem selectionPatternDifferenceProduct_abs_le_primeDecay
    {arity forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ)
    (hPrime : ∀ prime ∈ subset, prime.Prime)
    (hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      AffineForm.AdmissibleFamilyMod (N := prime) family)
    (pattern : PrimeSelectionPattern forms subset) :
    |selectionPatternDifferenceProduct wModulus residue family subset pattern| ≤
      ∏ prime : {prime // prime ∈ subset},
        2 * ((1 : ℝ) / (prime : ℕ)) ^ 2 := by
  unfold selectionPatternDifferenceProduct
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro prime hPrimeMember
    exact abs_nonneg _
  · intro prime hPrimeMember
    have hPrimeValue := hPrime prime prime.property
    have hPrimeW : ¬(prime : ℕ) ∣ wModulus :=
      (hPrimeValue.coprime_iff_not_dvd).mp (hCoprime prime prime.property).symm
    exact selectedSetDensityDifference_abs_le_two_mul_inv_sq
      hPrimeValue hPrimeW family (hFamily prime prime.property) (pattern prime)

theorem subsetAssignmentSupport_eq_empty_of_not_coprime
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hNotCoprime : ∃ prime ∈ subset, ¬wModulus.Coprime prime) :
    subsetAssignmentSupport level forms wModulus subset = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨assignment, hAssignment⟩
  rw [subsetAssignmentSupport, Finset.mem_filter] at hAssignment
  obtain ⟨prime, hPrimeSubset, hPrimeNotCoprime⟩ := hNotCoprime
  have hSubsetData := hAssignment.2
  rw [assignmentNonemptyPrimeSubsets, Finset.mem_erase, Finset.mem_powerset]
      at hSubsetData
  have hPrimeFactor := hSubsetData.2 hPrimeSubset
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeFactor
  have hAssignmentData :=
    mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment.1
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignmentData.1
    ⟨prime, hPrimeFactor⟩
  have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
    hAssignmentData.2 hPrime hSelected
  exact hPrimeNotCoprime ((hPrime.coprime_iff_not_dvd.mpr hPrimeW).symm)

theorem fixedSubsetSignedInteraction_eq_zero_of_not_coprime
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) {subset : Finset ℕ}
    (hNotCoprime : ∃ prime ∈ subset, ¬wModulus.Coprime prime) :
    fixedSubsetSignedInteraction level wModulus residue family subset = 0 := by
  unfold fixedSubsetSignedInteraction
  rw [subsetAssignmentSupport_eq_empty_of_not_coprime hNotCoprime]
  simp

end Submission.SieveSelectionDensityDecay
