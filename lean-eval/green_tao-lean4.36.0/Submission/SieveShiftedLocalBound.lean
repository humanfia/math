import Submission.SieveCollisionDensityBound
import Submission.SieveShiftedFamilyLocal

noncomputable section

open scoped BigOperators

namespace Submission.SieveShiftedLocalBound

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveShiftedFamilyLocal

def SelectedShiftCollisionAtPrime {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : Prop :=
  ∃ first ∈ primeSelectedIndices prime assignment,
    ∃ second ∈ primeSelectedIndices prime assignment,
      first ≠ second ∧
        ((shifts first).val : ZMod prime) = (shifts second).val

noncomputable def shiftedPrimeLocalInteractionBound {ambient terms : ℕ}
    (prime : ℕ) (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ := by
  classical
  exact 2 * ((1 : ℝ) / prime) ^ 2 +
    if SelectedShiftCollisionAtPrime prime shifts assignment then
      2 * ((1 : ℝ) / prime)
    else 0

lemma shiftedPrimeLocalInteractionBound_nonnegative
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPrimeLocalInteractionBound prime shifts assignment := by
  classical
  unfold shiftedPrimeLocalInteractionBound
  split_ifs <;> positivity

lemma one_div_prime_le_one {prime : ℕ} (hPrime : prime.Prime) :
    (1 : ℝ) / prime ≤ 1 := by
  apply (div_le_one₀ (by exact_mod_cast hPrime.pos)).2
  exact_mod_cast hPrime.one_le

lemma assignmentPrimeIndependentDensity_le_one_div_sq
    {terms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin terms → ℕ × ℕ)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card) :
    assignmentPrimeIndependentDensity assignment prime ≤ ((1 : ℝ) / prime) ^ 2 := by
  unfold assignmentPrimeIndependentDensity
  exact pow_le_pow_of_le_one (by positivity) (one_div_prime_le_one hPrime) hTwo

theorem shifted_primeDensity_difference_le_localInteractionBound
    {ambient terms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card) :
    |sieveConfigurationDensity hPrime.pos wModulus residue (shiftedFamily shifts)
        (primePowerAssignment prime assignment) -
      assignmentPrimeIndependentDensity assignment prime| ≤
        shiftedPrimeLocalInteractionBound prime shifts assignment := by
  have hNonempty : (primeSelectedIndices prime assignment).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hActualNonnegative :
      0 ≤ sieveConfigurationDensity hPrime.pos wModulus residue
        (shiftedFamily shifts) (primePowerAssignment prime assignment) :=
    simultaneousDivisibilityDensity_nonnegative hPrime.pos
      (primePowerAssignment prime assignment)
        (wTrickedFormValue wModulus residue (shiftedFamily shifts))
  have hIndependentNonnegative :=
    assignmentPrimeIndependentDensity_nonnegative (prime := prime) assignment
  have hIndependentBound := assignmentPrimeIndependentDensity_le_one_div_sq
    hPrime assignment hTwo
  have hBaseNonnegative : 0 ≤ (1 : ℝ) / prime := by positivity
  by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
  · rw [shiftedPrimeLocalInteractionBound, if_pos hCollision]
    have hActualBound := shifted_primeDensity_le_one_div (residue := residue)
      hPrime hPrimeW shifts
      assignment hAssignment hNonempty
    calc
      |_ - _| ≤ sieveConfigurationDensity hPrime.pos wModulus residue
            (shiftedFamily shifts) (primePowerAssignment prime assignment) +
          assignmentPrimeIndependentDensity assignment prime :=
        (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      _ ≤ (1 : ℝ) / prime + ((1 : ℝ) / prime) ^ 2 :=
        add_le_add hActualBound hIndependentBound
      _ ≤ 2 * ((1 : ℝ) / prime) ^ 2 + 2 * ((1 : ℝ) / prime) := by
        nlinarith [sq_nonneg ((1 : ℝ) / prime)]
  · rw [shiftedPrimeLocalInteractionBound, if_neg hCollision, add_zero]
    obtain ⟨first, hFirst, second, hSecond, hNe⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (primeSelectedIndices prime assignment).card)
    have hShiftNe : ((shifts first).val : ZMod prime) ≠ (shifts second).val := by
      intro hShift
      exact hCollision ⟨first, hFirst, second, hSecond, hNe, hShift⟩
    have hActualZero := shifted_primeDensity_eq_zero_of_selected_ne
      (residue := residue) hPrime hPrimeW shifts assignment hAssignment
        hFirst hSecond hShiftNe
    rw [hActualZero, zero_sub, abs_neg, abs_of_nonneg hIndependentNonnegative]
    exact hIndependentBound.trans (by
      nlinarith [sq_nonneg ((1 : ℝ) / prime)])

lemma selectedShiftCollision_eq_or_mem_support
    {ambient terms prime : ℕ} (hAmbient : 0 < ambient) (hPrime : prime.Prime)
    {shifts : Fin terms → ZMod ambient}
    {assignment : Fin terms → ℕ × ℕ}
    (hCollision : SelectedShiftCollisionAtPrime prime shifts assignment) :
    ∃ first ∈ primeSelectedIndices prime assignment,
      ∃ second ∈ primeSelectedIndices prime assignment,
        first ≠ second ∧
          (shifts first = shifts second ∨ prime ∈ shiftCollisionPrimeSupport shifts) := by
  obtain ⟨first, hFirst, second, hSecond, hNe, hShiftPrime⟩ := hCollision
  refine ⟨first, hFirst, second, hSecond, hNe, ?_⟩
  by_cases hShift : shifts first = shifts second
  · exact Or.inl hShift
  · right
    apply prime_mem_shiftCollisionPrimeSupport hNe
    apply hPrime.mem_primeFactors
    · change prime ∣ Int.natAbs (((shifts first).val : ℤ) - (shifts second).val)
      rw [prime_dvd_shiftRepresentativeDifference_iff]
      exact hShiftPrime
    · change Int.natAbs (((shifts first).val : ℤ) - (shifts second).val) ≠ 0
      rw [Int.natAbs_ne_zero, sub_ne_zero]
      letI : NeZero ambient := ⟨hAmbient.ne'⟩
      intro hValues
      have hValuesNat : (shifts first).val = (shifts second).val := by exact_mod_cast hValues
      exact hShift (ZMod.val_injective ambient hValuesNat)

end Submission.SieveShiftedLocalBound
