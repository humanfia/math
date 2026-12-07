import Submission.SievePrimewise

open scoped BigOperators ArithmeticFunction.Moebius

namespace Submission.SieveEffective

open Finset
open Submission.SieveExpansion
open Submission.SievePrimewise

def AssignmentSquarefree {forms : ℕ} (assignment : Fin forms → ℕ × ℕ) : Prop :=
  ∀ index, Squarefree (assignment index).1 ∧ Squarefree (assignment index).2

noncomputable def squarefreeDivisorAssignments (level forms : ℕ) :
    Finset (Fin forms → ℕ × ℕ) := by
  classical
  exact (divisorAssignments level forms).filter AssignmentSquarefree

lemma sieveCoefficient_eq_zero_of_not_squarefree
    {level divisor : ℕ} (hDivisor : ¬Squarefree divisor) :
    sieveCoefficient level divisor = 0 := by
  unfold sieveCoefficient
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hDivisor]
  norm_num

lemma divisorPairCoefficient_eq_zero_of_not_squarefree
    {level : ℕ} {pair : ℕ × ℕ}
    (hPair : ¬Squarefree pair.1 ∨ ¬Squarefree pair.2) :
    divisorPairCoefficient level pair = 0 := by
  rcases hPair with hFirst | hSecond
  · unfold divisorPairCoefficient
    rw [sieveCoefficient_eq_zero_of_not_squarefree hFirst]
    simp
  · unfold divisorPairCoefficient
    rw [sieveCoefficient_eq_zero_of_not_squarefree hSecond]
    simp

lemma assignmentCoefficient_eq_zero_of_not_squarefree
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : ¬AssignmentSquarefree assignment) :
    assignmentCoefficient level assignment = 0 := by
  classical
  unfold AssignmentSquarefree at hAssignment
  obtain ⟨index, hIndex⟩ := not_forall.mp hAssignment
  have hPair : ¬Squarefree (assignment index).1 ∨
      ¬Squarefree (assignment index).2 := not_and_or.mp hIndex
  unfold assignmentCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ index)
  exact divisorPairCoefficient_eq_zero_of_not_squarefree hPair

lemma assignmentSquarefree_of_coefficient_ne_zero
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hCoefficient : assignmentCoefficient level assignment ≠ 0) :
    AssignmentSquarefree assignment := by
  by_contra hAssignment
  exact hCoefficient (assignmentCoefficient_eq_zero_of_not_squarefree hAssignment)

lemma assignmentCoefficient_sum_eq_squarefree
    {level forms : ℕ} (body : (Fin forms → ℕ × ℕ) → ℝ) :
    (∑ assignment ∈ divisorAssignments level forms,
        assignmentCoefficient level assignment * body assignment) =
      ∑ assignment ∈ squarefreeDivisorAssignments level forms,
        assignmentCoefficient level assignment * body assignment := by
  classical
  symm
  unfold squarefreeDivisorAssignments
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro assignment hAssignment hNotSquarefree
  have hNot : ¬AssignmentSquarefree assignment := by
    intro hSquarefree
    exact hNotSquarefree (Finset.mem_filter.2 ⟨hAssignment, hSquarefree⟩)
  rw [assignmentCoefficient_eq_zero_of_not_squarefree hNot]
  simp

theorem envelopingMajorant_configurationAverage_eq_squarefreeAssignmentSum
    {arity forms ambient modulus residue level : ℕ} (hAmbient : 0 < ambient)
    (hResidue : 0 < residue)
    (family : Fin forms → Submission.LinearForms.AffineForm arity) :
    Submission.FiniteAverage.configurationAverage (arity := arity) hAmbient
      (fun point : Fin arity → ZMod ambient =>
        ∏ index, Submission.SieveMajorant.envelopingMajorant modulus residue level
          ((family index).evalMod point)) =
      majorantNormalizer modulus level ^ forms *
        ∑ assignment ∈ squarefreeDivisorAssignments level forms,
          assignmentCoefficient level assignment *
            sieveConfigurationDensity hAmbient modulus residue family assignment := by
  rw [envelopingMajorant_configurationAverage_eq_assignmentSum hAmbient hResidue]
  rw [assignmentCoefficient_sum_eq_squarefree]

lemma mem_squarefreeDivisorAssignments
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ} :
    assignment ∈ squarefreeDivisorAssignments level forms ↔
      assignment ∈ divisorAssignments level forms ∧ AssignmentSquarefree assignment := by
  classical
  simp [squarefreeDivisorAssignments]

lemma primePowerPart_eq_ite_of_squarefree
    {prime divisor : ℕ} (hPrime : prime.Prime) (hDivisor : divisor ≠ 0)
    (hSquarefree : Squarefree divisor) :
    primePowerPart prime divisor = if prime ∣ divisor then prime else 1 := by
  by_cases hDvd : prime ∣ divisor
  · have hLower : 1 ≤ divisor.factorization prime :=
      (hPrime.dvd_iff_one_le_factorization hDivisor).1 hDvd
    have hUpper : divisor.factorization prime ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hDivisor).1 hSquarefree prime
    have hExponent : divisor.factorization prime = 1 :=
      Nat.le_antisymm hUpper hLower
    simp [primePowerPart, hDvd, hExponent]
  · have hExponent : divisor.factorization prime = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hDvd
    simp [primePowerPart, hDvd, hExponent]

lemma primePowerPart_dvd_prime_of_squarefree
    {prime divisor : ℕ} (hPrime : prime.Prime) (hDivisor : divisor ≠ 0)
    (hSquarefree : Squarefree divisor) :
    primePowerPart prime divisor ∣ prime := by
  rw [primePowerPart_eq_ite_of_squarefree hPrime hDivisor hSquarefree]
  split_ifs <;> simp

lemma primePowerAssignment_fst_eq_ite
    {level forms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (index : Fin forms) :
    (primePowerAssignment prime assignment index).1 =
      if prime ∣ (assignment index).1 then prime else 1 := by
  rw [primePowerAssignment]
  exact primePowerPart_eq_ite_of_squarefree hPrime
    (Nat.ne_of_gt (assignment_bounds (mem_squarefreeDivisorAssignments.1 hAssignment).1 index).1)
    ((mem_squarefreeDivisorAssignments.1 hAssignment).2 index).1

lemma primePowerAssignment_snd_eq_ite
    {level forms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (index : Fin forms) :
    (primePowerAssignment prime assignment index).2 =
      if prime ∣ (assignment index).2 then prime else 1 := by
  rw [primePowerAssignment]
  exact primePowerPart_eq_ite_of_squarefree hPrime
    (Nat.ne_of_gt
      (assignment_bounds (mem_squarefreeDivisorAssignments.1 hAssignment).1 index).2.2.1)
    ((mem_squarefreeDivisorAssignments.1 hAssignment).2 index).2

lemma primePowerAssignment_fst_dvd_prime
    {level forms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (index : Fin forms) :
    (primePowerAssignment prime assignment index).1 ∣ prime := by
  rw [primePowerAssignment]
  exact primePowerPart_dvd_prime_of_squarefree hPrime
    (Nat.ne_of_gt (assignment_bounds (mem_squarefreeDivisorAssignments.1 hAssignment).1 index).1)
    ((mem_squarefreeDivisorAssignments.1 hAssignment).2 index).1

lemma primePowerAssignment_snd_dvd_prime
    {level forms prime : ℕ} (hPrime : prime.Prime)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (index : Fin forms) :
    (primePowerAssignment prime assignment index).2 ∣ prime := by
  rw [primePowerAssignment]
  exact primePowerPart_dvd_prime_of_squarefree hPrime
    (Nat.ne_of_gt
      (assignment_bounds (mem_squarefreeDivisorAssignments.1 hAssignment).1 index).2.2.1)
    ((mem_squarefreeDivisorAssignments.1 hAssignment).2 index).2

end Submission.SieveEffective
