import Submission.SieveExceptionalPrime

namespace Submission.SieveLocalEstimate

open Submission.LinearForms
open Submission.SieveEffective
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveHyperplane
open Submission.SieveHyperplanePair
open Submission.SieveLocalPrime
open Submission.SievePrimewise

theorem primeDensity_eq_one_div_of_selected_card_eq_one
    {arity forms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hOne : (primeSelectedIndices prime assignment).card = 1) :
    sieveConfigurationDensity hPrime.pos wModulus residue family
        (primePowerAssignment prime assignment) = 1 / prime := by
  obtain ⟨selected, hSelected⟩ := Finset.card_eq_one.mp hOne
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  have hFunction :
      (fun point : Fin arity → ZMod prime =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue family point)) =
      fun point => divisibilityIndicator prime
        (wModulus * ((family selected).evalMod point).val + residue) := by
    funext point
    rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment,
      hSelected]
    simp [wTrickedFormValue]
  rw [hFunction]
  exact configurationAverage_wTricked_divisibilityIndicator hPrime hPrimeW
    (family selected) (hFamily.1 selected)

theorem primeDensity_le_cardinality_bound_primorial
    {arity forms level ambient prime bound w residue : ℕ}
    (hPrime : prime.Prime)
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    sieveConfigurationDensity hPrime.pos (primorial w) residue family
        (primePowerAssignment prime assignment) ≤
      if (primeSelectedIndices prime assignment).card = 0 then 1
      else if (primeSelectedIndices prime assignment).card = 1 then (1 : ℝ) / prime
      else ((1 : ℝ) / prime) ^ 2 := by
  by_cases hPrimeW : prime ∣ primorial w
  · by_cases hEmpty : (primeSelectedIndices prime assignment).card = 0
    · have hSelectedEmpty : primeSelectedIndices prime assignment = ∅ :=
        Finset.card_eq_zero.mp hEmpty
      rw [if_pos hEmpty,
        primeDensity_eq_one_of_selected_empty hPrime family assignment hAssignment
          hSelectedEmpty]
    · have hNonempty : (primeSelectedIndices prime assignment).Nonempty :=
        Finset.card_ne_zero.mp hEmpty
      rw [primeDensity_eq_zero_of_dvd_wModulus hPrime hPrimeW hResidue family
        assignment hAssignment hNonempty, if_neg hEmpty]
      split_ifs <;> positivity
  · have hLarge := exceptionalPrimeBound_lt_of_not_dvd_primorial hPrime hBound hPrimeW
    have hFamilyPrime := admissibleFamilyMod_of_large_prime family hBounded hAmbient hLarge
    by_cases hEmpty : (primeSelectedIndices prime assignment).card = 0
    · have hSelectedEmpty : primeSelectedIndices prime assignment = ∅ :=
        Finset.card_eq_zero.mp hEmpty
      rw [if_pos hEmpty,
        primeDensity_eq_one_of_selected_empty hPrime family assignment hAssignment
          hSelectedEmpty]
    · rw [if_neg hEmpty]
      by_cases hOne : (primeSelectedIndices prime assignment).card = 1
      · rw [if_pos hOne,
          primeDensity_eq_one_div_of_selected_card_eq_one hPrime hPrimeW family
            hFamilyPrime assignment hAssignment hOne]
      · rw [if_neg hOne]
        apply primeDensity_le_one_div_sq_of_two_le_selected hPrime hPrimeW family
          hFamilyPrime assignment hAssignment
        omega

end Submission.SieveLocalEstimate
