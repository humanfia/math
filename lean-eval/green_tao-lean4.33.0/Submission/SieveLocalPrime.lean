import Submission.SieveQuotientAverage

open scoped BigOperators

namespace Submission.SieveLocalPrime

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveLattice
open Submission.SievePrimewise

def primeSelectedIndices {forms : ℕ} (prime : ℕ)
    (assignment : Fin forms → ℕ × ℕ) : Finset (Fin forms) :=
  Finset.univ.filter fun index =>
    prime ∣ (assignment index).1 ∨ prime ∣ (assignment index).2

lemma mem_primeSelectedIndices
    {forms prime : ℕ} {assignment : Fin forms → ℕ × ℕ} {index : Fin forms} :
    index ∈ primeSelectedIndices prime assignment ↔
      prime ∣ (assignment index).1 ∨ prime ∣ (assignment index).2 := by
  simp [primeSelectedIndices]

lemma divisorPairIndicator_primePowerAssignment
    {level forms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (index : Fin forms) (value : ℕ) :
    divisorPairIndicator (primePowerAssignment prime assignment index) value =
      if index ∈ primeSelectedIndices prime assignment then
        divisibilityIndicator prime value else 1 := by
  unfold divisorPairIndicator
  rw [primePowerAssignment_fst_eq_ite hPrime assignment hAssignment,
    primePowerAssignment_snd_eq_ite hPrime assignment hAssignment]
  simp only [mem_primeSelectedIndices]
  by_cases hFirst : prime ∣ (assignment index).1 <;>
    by_cases hSecond : prime ∣ (assignment index).2
  · simp only [hFirst, hSecond, or_self, if_true]
    by_cases hValue : prime ∣ value <;> simp [divisibilityIndicator, hValue]
  · simp [hFirst, hSecond, divisibilityIndicator]
  · simp [hFirst, hSecond, divisibilityIndicator]
  · simp [hFirst, hSecond, divisibilityIndicator]

lemma assignmentIndicator_primePowerAssignment
    {level forms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (values : Fin forms → ℕ) :
    assignmentIndicator (primePowerAssignment prime assignment) values =
      ∏ index ∈ primeSelectedIndices prime assignment,
        divisibilityIndicator prime (values index) := by
  unfold assignmentIndicator
  simp_rw [divisorPairIndicator_primePowerAssignment hPrime assignment hAssignment]
  rw [primeSelectedIndices]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Finset.prod_filter
    (s := (Finset.univ : Finset (Fin forms)))
    (fun index : Fin forms =>
      prime ∣ (assignment index).1 ∨ prime ∣ (assignment index).2)
    (fun index => divisibilityIndicator prime (values index))).symm

lemma primeDensity_eq_one_of_selected_empty
    {arity forms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hEmpty : primeSelectedIndices prime assignment = ∅) :
    sieveConfigurationDensity hPrime.pos wModulus residue family
      (primePowerAssignment prime assignment) = 1 := by
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  have hFunction :
      (fun point : Fin arity → ZMod prime =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue family point)) = fun _ => 1 := by
    funext point
    rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment,
      hEmpty]
    simp
  rw [hFunction, configurationAverage_const]

lemma not_coprime_prime_of_dvd
    {prime wModulus : ℕ} (hPrime : prime.Prime) (hDvd : prime ∣ wModulus) :
    ¬wModulus.Coprime prime := by
  intro hCoprime
  have hOne : prime = 1 := hCoprime.symm.eq_one_of_dvd hDvd
  exact hPrime.ne_one hOne

lemma primeDensity_eq_zero_of_dvd_wModulus
    {arity forms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : prime ∣ wModulus)
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hNonempty : (primeSelectedIndices prime assignment).Nonempty) :
    sieveConfigurationDensity hPrime.pos wModulus residue family
      (primePowerAssignment prime assignment) = 0 := by
  obtain ⟨selected, hSelected⟩ := hNonempty
  have hNotCoprime : ¬wModulus.Coprime prime :=
    not_coprime_prime_of_dvd hPrime hPrimeW
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  have hFunction :
      (fun point : Fin arity → ZMod prime =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue family point)) = fun _ => 0 := by
    funext point
    rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment]
    apply Finset.prod_eq_zero hSelected
    exact divisibilityIndicator_eq_zero_of_not_coprime hResidue hNotCoprime
  rw [hFunction, configurationAverage_const]

end Submission.SieveLocalPrime
