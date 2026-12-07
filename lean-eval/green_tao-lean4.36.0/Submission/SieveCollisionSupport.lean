import Submission.SieveSelbergDiagonalComparison

noncomputable section

open scoped BigOperators

namespace Submission.SieveCollisionSupport

open Finset
open Submission.LinearForms
open Submission.SieveEffective
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveFixedPatternLocal
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveLocalEstimate
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveQuotientAverage
open Submission.SieveSignedPattern

def AssignmentCollisionFree {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) : Prop :=
  ∀ prime : ℕ, prime.Prime →
    (primeSelectedIndices prime assignment).card ≤ 1

def AssignmentHasCollision {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) : Prop :=
  ∃ prime : ℕ, prime.Prime ∧
    2 ≤ (primeSelectedIndices prime assignment).card

lemma assignmentCollisionFree_iff_not_hasCollision
    {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) :
    AssignmentCollisionFree assignment ↔
      ¬AssignmentHasCollision assignment := by
  constructor
  · intro hFree hCollision
    obtain ⟨prime, hPrime, hTwo⟩ := hCollision
    exact (not_lt_of_ge (hFree prime hPrime)) (by omega)
  · intro hNoCollision prime hPrime
    by_contra hCard
    apply hNoCollision
    exact ⟨prime, hPrime, by omega⟩

theorem assignmentLcm_factorization_eq_selectedCard
    {level forms prime : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hPrime : prime.Prime) :
    (assignmentLcm assignment).factorization prime =
      (primeSelectedIndices prime assignment).card := by
  have hData := mem_squarefreeDivisorAssignments.mp hAssignment
  have hDivisorAssignment := hData.1
  have hSquarefree := hData.2
  unfold assignmentLcm
  rw [Nat.factorization_prod_apply]
  · calc
      (∑ index,
          ((assignment index).1.lcm
            (assignment index).2).factorization prime) =
          ∑ index,
            if prime ∣ (assignment index).1 ∨
                prime ∣ (assignment index).2 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro index hIndex
        have hBounds := assignment_bounds hDivisorAssignment index
        have hFirstNe : (assignment index).1 ≠ 0 := by omega
        have hSecondNe : (assignment index).2 ≠ 0 := by omega
        rw [Nat.factorization_lcm hFirstNe hSecondNe, Finsupp.sup_apply]
        by_cases hFirst : prime ∣ (assignment index).1
        · have hFirstFactor := Nat.factorization_eq_one_of_squarefree
            (hSquarefree index).1 hPrime hFirst
          by_cases hSecond : prime ∣ (assignment index).2
          · have hSecondFactor := Nat.factorization_eq_one_of_squarefree
              (hSquarefree index).2 hPrime hSecond
            simp [hFirst, hSecond, hFirstFactor, hSecondFactor]
          · have hSecondFactor :=
              Nat.factorization_eq_zero_of_not_dvd hSecond
            simp [hFirst, hSecond, hFirstFactor, hSecondFactor]
        · have hFirstFactor := Nat.factorization_eq_zero_of_not_dvd hFirst
          by_cases hSecond : prime ∣ (assignment index).2
          · have hSecondFactor := Nat.factorization_eq_one_of_squarefree
              (hSquarefree index).2 hPrime hSecond
            simp [hFirst, hSecond, hFirstFactor, hSecondFactor]
          · have hSecondFactor :=
              Nat.factorization_eq_zero_of_not_dvd hSecond
            simp [hFirst, hSecond, hFirstFactor, hSecondFactor]
      _ = (primeSelectedIndices prime assignment).card := by
        simp [primeSelectedIndices, Finset.sum_boole]
  · intro index hIndex
    have hBounds := assignment_bounds hDivisorAssignment index
    exact Nat.lcm_ne_zero (by omega) (by omega)

theorem assignmentLcm_squarefree_iff_collisionFree
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    Squarefree (assignmentLcm assignment) ↔
      AssignmentCollisionFree assignment := by
  have hAssignmentPositive := assignmentLcm_pos
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [Nat.squarefree_iff_factorization_le_one hAssignmentPositive.ne']
  constructor
  · intro hSquarefree prime hPrime
    rw [← assignmentLcm_factorization_eq_selectedCard hAssignment hPrime]
    exact hSquarefree prime
  · intro hFree prime
    by_cases hPrime : prime.Prime
    · rw [assignmentLcm_factorization_eq_selectedCard hAssignment hPrime]
      exact hFree prime hPrime
    · rw [Nat.factorization_eq_zero_of_not_prime _ hPrime]
      omega

lemma selectedIndices_nonempty_of_primeFactor
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (prime : (assignmentLcm assignment).primeFactors) :
    (primeSelectedIndices prime assignment).Nonempty := by
  have hPrime := Nat.prime_of_mem_primeFactors prime.property
  have hAssignmentPositive := assignmentLcm_pos
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  have hExponent :
      1 ≤ (assignmentLcm assignment).factorization prime :=
    (hPrime.dvd_iff_one_le_factorization hAssignmentPositive.ne').mp
      (Nat.dvd_of_mem_primeFactors prime.property)
  rw [assignmentLcm_factorization_eq_selectedCard hAssignment hPrime] at hExponent
  exact Finset.card_pos.mp (by omega)

lemma prime_not_dvd_modulus_of_assignmentWCoprime
    {forms wModulus : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hCoprime : AssignmentWCoprime wModulus assignment)
    {prime : ℕ} (hPrime : prime.Prime)
    (hSelected : (primeSelectedIndices prime assignment).Nonempty) :
    ¬prime ∣ wModulus := by
  intro hPrimeW
  obtain ⟨index, hIndex⟩ := hSelected
  rw [mem_primeSelectedIndices] at hIndex
  rcases hIndex with hFirst | hSecond
  · have hWPrime : wModulus.Coprime prime :=
      (hCoprime index).1.of_dvd_right hFirst
    exact (not_coprime_prime_of_dvd hPrime hPrimeW) hWPrime
  · have hWPrime : wModulus.Coprime prime :=
      (hCoprime index).2.of_dvd_right hSecond
    exact (not_coprime_prime_of_dvd hPrime hPrimeW) hWPrime

theorem assignmentLocalDensity_eq_independent_of_collisionFree
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime (primorial w) assignment)
    (hCollisionFree : AssignmentCollisionFree assignment) :
    assignmentLocalDensity (primorial w) residue family assignment
        (mem_squarefreeDivisorAssignments.mp hAssignment).1 =
      independentAssignmentDensity (primorial w) assignment := by
  have hDivisorAssignment :=
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [independentAssignmentDensity_eq_one_div_assignmentLcm hCoprime]
  unfold assignmentLocalDensity
  rw [sieveConfigurationDensity_primewise family assignment hDivisorAssignment]
  have hLocal : ∀ prime : (assignmentLcm assignment).primeFactors,
      sieveConfigurationDensity
          (pow_pos (Nat.prime_of_mem_primeFactors prime.property).pos
            ((assignmentLcm assignment).factorization prime))
          (primorial w) residue family (primePowerAssignment prime assignment) =
        1 / (prime : ℝ) := by
    intro prime
    have hPrime := Nat.prime_of_mem_primeFactors prime.property
    have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment prime
    have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
      hCoprime hPrime hSelected
    have hCard : (primeSelectedIndices prime assignment).card = 1 := by
      have hPositive := Finset.card_pos.mpr hSelected
      have hUpper := hCollisionFree prime hPrime
      omega
    have hLarge := exceptionalPrimeBound_lt_of_not_dvd_primorial
      hPrime hBound hPrimeW
    have hFamilyPrime := admissibleFamilyMod_of_large_prime
      family hBounded hAmbient hLarge
    rw [squarefree_primeLocalDensity_eq_primeDensity
      family assignment hAssignment prime]
    exact primeDensity_eq_one_div_of_selected_card_eq_one
      hPrime hPrimeW family hFamilyPrime assignment hAssignment hCard
  simp_rw [hLocal]
  have hSquarefree :=
    (assignmentLcm_squarefree_iff_collisionFree hAssignment).mpr hCollisionFree
  have hPrimeProduct := Nat.prod_primeFactors_of_squarefree hSquarefree
  calc
    (∏ prime : (assignmentLcm assignment).primeFactors,
        1 / (prime : ℝ)) =
        ∏ prime ∈ (assignmentLcm assignment).primeFactors,
          1 / (prime : ℝ) :=
      Finset.prod_coe_sort (assignmentLcm assignment).primeFactors
        (fun prime => 1 / (prime : ℝ))
    _ = (∏ prime ∈ (assignmentLcm assignment).primeFactors,
          (prime : ℝ))⁻¹ := by
      simp only [one_div, Finset.prod_inv_distrib]
    _ = 1 / (assignmentLcm assignment : ℝ) := by
      rw [← Nat.cast_prod, hPrimeProduct, one_div]

theorem totalAssignmentLocalDensity_eq_independent_of_collisionFree
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime (primorial w) assignment)
    (hCollisionFree : AssignmentCollisionFree assignment) :
    totalAssignmentLocalDensity level (primorial w) residue family assignment =
      independentAssignmentDensity (primorial w) assignment := by
  have hDivisorAssignment :=
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  rw [totalAssignmentLocalDensity_eq family assignment hDivisorAssignment]
  exact assignmentLocalDensity_eq_independent_of_collisionFree
    hBound family hBounded hAmbient assignment hAssignment
      hCoprime hCollisionFree

noncomputable def collisionAssignmentSupport
    (level forms wModulus : ℕ) : Finset (Fin forms → ℕ × ℕ) := by
  classical
  exact (wCoprimeSquarefreeDivisorAssignments level forms wModulus).filter
    AssignmentHasCollision

theorem signedAssignmentInteractionError_eq_collisionSum
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family) :
    signedAssignmentInteractionError level (primorial w) residue family =
      ∑ assignment ∈ collisionAssignmentSupport level forms (primorial w),
        assignmentCoefficient level assignment *
          (totalAssignmentLocalDensity level (primorial w) residue family assignment -
            independentAssignmentDensity (primorial w) assignment) := by
  classical
  rw [signedAssignmentInteractionError_eq_wCoprime_sum hResidue family]
  unfold collisionAssignmentSupport
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro assignment hAssignment hNotCollision
  have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment
  have hNoCollision : ¬AssignmentHasCollision assignment := by
    intro hCollision
    exact hNotCollision (Finset.mem_filter.mpr ⟨hAssignment, hCollision⟩)
  have hCollisionFree :=
    (assignmentCollisionFree_iff_not_hasCollision assignment).mpr hNoCollision
  rw [totalAssignmentLocalDensity_eq_independent_of_collisionFree
    hBound family hBounded hAmbient assignment hData.1 hData.2
      hCollisionFree]
  ring

end Submission.SieveCollisionSupport
