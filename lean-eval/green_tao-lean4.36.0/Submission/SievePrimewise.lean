import Submission.SieveDensityProduct

open scoped BigOperators

namespace Submission.SievePrimewise

open Finset
open Submission.LinearForms
open Submission.SieveDensityProduct
open Submission.SieveExpansion
open Submission.SieveLocal

def primePowerPart (prime value : ℕ) : ℕ :=
  prime ^ value.factorization prime

def primePowerAssignment {forms : ℕ} (prime : ℕ)
    (assignment : Fin forms → ℕ × ℕ) : Fin forms → ℕ × ℕ :=
  fun index =>
    (primePowerPart prime (assignment index).1,
      primePowerPart prime (assignment index).2)

lemma primePowerPart_dvd
    {prime divisor modulus : ℕ} (hDivisor : divisor ≠ 0)
    (hModulus : modulus ≠ 0) (hDvd : divisor ∣ modulus) :
    primePowerPart prime divisor ∣ primePowerPart prime modulus := by
  unfold primePowerPart
  exact Nat.pow_dvd_pow prime
    ((Nat.factorization_le_iff_dvd hDivisor hModulus).2 hDvd prime)

lemma primePowerPart_product_eq
    {divisor modulus : ℕ} (hDivisor : divisor ≠ 0)
    (hModulus : modulus ≠ 0) (hDvd : divisor ∣ modulus) :
    (∏ prime ∈ modulus.primeFactors, primePowerPart prime divisor) = divisor := by
  calc
    (∏ prime ∈ modulus.primeFactors, primePowerPart prime divisor) =
        ∏ prime ∈ divisor.primeFactors, primePowerPart prime divisor := by
      symm
      apply Finset.prod_subset (Nat.primeFactors_mono hDvd hModulus)
      intro prime hPrimeModulus hPrimeDivisor
      have hZero : divisor.factorization prime = 0 := by
        rw [← Finsupp.notMem_support_iff]
        simpa using hPrimeDivisor
      simp [primePowerPart, hZero]
    _ = divisor := by
      simpa [primePowerPart] using
        (Nat.prod_primeFactors_pow_factorization hDivisor).symm

lemma assignment_first_dvd_lcm
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (index : Fin forms) :
    (assignment index).1 ∣ assignmentLcm assignment := by
  exact (Nat.dvd_lcm_left _ _).trans
    (assignmentCoordinateModulus_dvd_assignmentLcm assignment index)

lemma assignment_second_dvd_lcm
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) (index : Fin forms) :
    (assignment index).2 ∣ assignmentLcm assignment := by
  exact (Nat.dvd_lcm_right _ _).trans
    (assignmentCoordinateModulus_dvd_assignmentLcm assignment index)

lemma primePowerAssignment_product_eq
    {level forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    multiplyAssignmentFamily Finset.univ
        (fun prime : (assignmentLcm assignment).primeFactors =>
          primePowerAssignment prime assignment) = assignment := by
  funext index
  apply Prod.ext
  · change (∏ prime : (assignmentLcm assignment).primeFactors,
      primePowerPart prime (assignment index).1) = (assignment index).1
    calc
      (∏ prime : (assignmentLcm assignment).primeFactors,
          primePowerPart prime (assignment index).1) =
          ∏ prime ∈ (assignmentLcm assignment).primeFactors,
            primePowerPart prime (assignment index).1 :=
        Finset.prod_coe_sort (assignmentLcm assignment).primeFactors
          (fun prime => primePowerPart prime (assignment index).1)
      _ = (assignment index).1 := primePowerPart_product_eq
        (Nat.ne_of_gt (assignment_bounds hAssignment index).1)
        (Nat.ne_of_gt (assignmentLcm_pos hAssignment))
        (assignment_first_dvd_lcm assignment index)
  · change (∏ prime : (assignmentLcm assignment).primeFactors,
      primePowerPart prime (assignment index).2) = (assignment index).2
    calc
      (∏ prime : (assignmentLcm assignment).primeFactors,
          primePowerPart prime (assignment index).2) =
          ∏ prime ∈ (assignmentLcm assignment).primeFactors,
            primePowerPart prime (assignment index).2 :=
        Finset.prod_coe_sort (assignmentLcm assignment).primeFactors
          (fun prime => primePowerPart prime (assignment index).2)
      _ = (assignment index).2 := primePowerPart_product_eq
        (Nat.ne_of_gt (assignment_bounds hAssignment index).2.2.1)
        (Nat.ne_of_gt (assignmentLcm_pos hAssignment))
        (assignment_second_dvd_lcm assignment index)

lemma primePowerAssignment_first_dvd
    {level forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms)
    (prime : (assignmentLcm assignment).primeFactors) (index : Fin forms) :
    (primePowerAssignment prime assignment index).1 ∣
      primePowerPart prime (assignmentLcm assignment) := by
  exact primePowerPart_dvd
    (Nat.ne_of_gt (assignment_bounds hAssignment index).1)
    (Nat.ne_of_gt (assignmentLcm_pos hAssignment))
    (assignment_first_dvd_lcm assignment index)

lemma primePowerAssignment_second_dvd
    {level forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms)
    (prime : (assignmentLcm assignment).primeFactors) (index : Fin forms) :
    (primePowerAssignment prime assignment index).2 ∣
      primePowerPart prime (assignmentLcm assignment) := by
  exact primePowerPart_dvd
    (Nat.ne_of_gt (assignment_bounds hAssignment index).2.2.1)
    (Nat.ne_of_gt (assignmentLcm_pos hAssignment))
    (assignment_second_dvd_lcm assignment index)

lemma primePowerPart_assignmentLcm_product_eq
    {level forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    (∏ prime : (assignmentLcm assignment).primeFactors,
      primePowerPart prime (assignmentLcm assignment)) = assignmentLcm assignment := by
  simpa [primePowerPart] using
    (Nat.prod_primeFactors_coe_pow_factorization
      (Nat.ne_of_gt (assignmentLcm_pos hAssignment))).symm

lemma primePowerPart_assignmentLcm_pairwise
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) :
    Pairwise (Function.onFun Nat.Coprime
      (fun prime : (assignmentLcm assignment).primeFactors =>
        primePowerPart prime (assignmentLcm assignment))) := by
  simpa [primePowerPart] using
    (Nat.pairwise_coprime_pow_primeFactors_factorization
      (n := assignmentLcm assignment))

theorem sieveConfigurationDensity_primewise
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    sieveConfigurationDensity (assignmentLcm_pos hAssignment)
        wModulus residue family assignment =
      ∏ prime : (assignmentLcm assignment).primeFactors,
        sieveConfigurationDensity
          (pow_pos (Nat.prime_of_mem_primeFactors prime.property).pos
            ((assignmentLcm assignment).factorization prime))
          wModulus residue family (primePowerAssignment prime assignment) := by
  let modulus := fun prime : (assignmentLcm assignment).primeFactors =>
    primePowerPart prime (assignmentLcm assignment)
  let localAssignment := fun prime : (assignmentLcm assignment).primeFactors =>
    primePowerAssignment prime assignment
  have hPositive : ∀ prime, 0 < modulus prime := by
    intro prime
    exact pow_pos (Nat.prime_of_mem_primeFactors prime.property).pos _
  have hCoprime : ∀ first ∈ (Finset.univ :
      Finset (assignmentLcm assignment).primeFactors),
      ∀ second ∈ Finset.univ, first ≠ second →
        (modulus first).Coprime (modulus second) := by
    intro first hFirst second hSecond hNe
    exact primePowerPart_assignmentLcm_pairwise assignment hNe
  have hFactorization := sieveConfigurationDensity_finset_crt
    (wModulus := wModulus) (residue := residue)
    (Finset.univ : Finset (assignmentLcm assignment).primeFactors)
    modulus hPositive hCoprime localAssignment
    (primePowerAssignment_first_dvd assignment hAssignment)
    (primePowerAssignment_second_dvd assignment hAssignment) family
  simp only [modulus, localAssignment,
    primePowerPart_assignmentLcm_product_eq assignment hAssignment,
    primePowerAssignment_product_eq assignment hAssignment] at hFactorization
  convert hFactorization using 1
  apply Finset.prod_congr rfl
  intro prime hPrime
  rfl

end Submission.SievePrimewise
