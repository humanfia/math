import Submission.SieveSelectionDensityDecay

noncomputable section

open scoped BigOperators

namespace Submission.SieveFixedSubsetDecay

open Finset
open Submission.LinearForms
open Submission.SieveConditionedFactorBound
open Submission.SieveConditionedProductBound
open Submission.SieveFixedSubsetPatternBound
open Submission.SievePatternFiber
open Submission.SieveSelectionDensityDecay
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion

def SelectionPatternColliding {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) : Prop :=
  ∀ prime, 2 ≤ (pattern prime).card

noncomputable def collisionSelectionPatterns (forms : ℕ) (subset : Finset ℕ) :
    Finset (PrimeSelectionPattern forms subset) := by
  classical
  exact Finset.univ.filter SelectionPatternColliding

noncomputable def fixedSubsetCollisionPatternResidualEnvelope
    {forms : ℕ} (wModulus : ℕ) (subset : Finset ℕ) : ℝ := by
  exact ∑ pattern ∈ collisionSelectionPatterns forms subset,
      selectionPatternPrimePowerCorrection subset pattern *
        conditionedPatternProductEnvelope wModulus pattern

lemma prime_of_mem_assignmentPrimeSubsetRange
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    {prime : ℕ} (hPrime : prime ∈ subset) : prime.Prime := by
  have hSubset : subset ⊆ assignmentPrimeRange level forms :=
    Finset.mem_powerset.mp (Finset.mem_erase.mp hSubsetRange).2
  exact (Finset.mem_filter.mp (hSubset hPrime)).2

theorem selectionPatternDifferenceProduct_eq_zero_of_not_colliding
    {arity forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ)
    (hPrime : ∀ prime ∈ subset, prime.Prime)
    (hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      AffineForm.AdmissibleFamilyMod (N := prime) family)
    (pattern : PrimeSelectionPattern forms subset)
    (hPattern : ¬SelectionPatternColliding pattern) :
    selectionPatternDifferenceProduct wModulus residue family subset pattern = 0 := by
  classical
  unfold SelectionPatternColliding at hPattern
  push Not at hPattern
  obtain ⟨prime, hPrimeCard⟩ := hPattern
  unfold selectionPatternDifferenceProduct
  apply Finset.prod_eq_zero (Finset.mem_univ prime)
  have hPrimeValue := hPrime prime prime.property
  have hPrimeW : ¬(prime : ℕ) ∣ wModulus :=
    (hPrimeValue.coprime_iff_not_dvd).mp (hCoprime prime prime.property).symm
  apply selectedSetDensityDifference_eq_zero_of_card_le_one
    hPrimeValue hPrimeW family (hFamily prime prime.property)
  omega

theorem fixedSubsetPatternEnvelope_eq_collisionSum
    {arity forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ)
    (hPrime : ∀ prime ∈ subset, prime.Prime)
    (hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      AffineForm.AdmissibleFamilyMod (N := prime) family) :
    fixedSubsetPatternEnvelope wModulus residue family subset =
      ∑ pattern ∈ collisionSelectionPatterns forms subset,
        |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
          selectionPatternPrimePowerCorrection subset pattern *
            conditionedPatternProductEnvelope wModulus pattern := by
  classical
  unfold fixedSubsetPatternEnvelope
  unfold collisionSelectionPatterns
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro pattern hPattern hNotFiltered
  have hNotColliding : ¬SelectionPatternColliding pattern := by
    intro hColliding
    exact hNotFiltered (Finset.mem_filter.mpr ⟨hPattern, hColliding⟩)
  rw [selectionPatternDifferenceProduct_eq_zero_of_not_colliding
    family subset hPrime hCoprime hFamily pattern hNotColliding, abs_zero]
  ring

lemma fixedSubsetCollisionPatternResidualEnvelope_nonnegative
    {forms wModulus : ℕ} (subset : Finset ℕ) :
    0 ≤ fixedSubsetCollisionPatternResidualEnvelope
      (forms := forms) wModulus subset := by
  unfold fixedSubsetCollisionPatternResidualEnvelope
  apply Finset.sum_nonneg
  intro pattern hPattern
  exact mul_nonneg
    (selectionPatternPrimePowerCorrection_nonnegative subset pattern)
    (conditionedPatternProductEnvelope_nonnegative pattern)

theorem fixedSubsetPatternEnvelope_le_primeDecay
    {arity forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ)
    (hPrime : ∀ prime ∈ subset, prime.Prime)
    (hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      AffineForm.AdmissibleFamilyMod (N := prime) family) :
    fixedSubsetPatternEnvelope wModulus residue family subset ≤
      (∏ prime : {prime // prime ∈ subset},
        2 * ((1 : ℝ) / (prime : ℕ)) ^ 2) *
      fixedSubsetCollisionPatternResidualEnvelope
        (forms := forms) wModulus subset := by
  rw [fixedSubsetPatternEnvelope_eq_collisionSum
    family subset hPrime hCoprime hFamily]
  let decay := ∏ prime : {prime // prime ∈ subset},
    2 * ((1 : ℝ) / (prime : ℕ)) ^ 2
  calc
    (∑ pattern ∈
          collisionSelectionPatterns forms subset,
        |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
          selectionPatternPrimePowerCorrection subset pattern *
            conditionedPatternProductEnvelope wModulus pattern) ≤
        ∑ pattern ∈
          collisionSelectionPatterns forms subset,
          decay *
            (selectionPatternPrimePowerCorrection subset pattern *
              conditionedPatternProductEnvelope wModulus pattern) := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      have hDifference := selectionPatternDifferenceProduct_abs_le_primeDecay
        (residue := residue) family subset hPrime hCoprime hFamily pattern
      have hResidual : 0 ≤
          selectionPatternPrimePowerCorrection subset pattern *
            conditionedPatternProductEnvelope wModulus pattern :=
        mul_nonneg
          (selectionPatternPrimePowerCorrection_nonnegative subset pattern)
          (conditionedPatternProductEnvelope_nonnegative pattern)
      calc
        |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
              selectionPatternPrimePowerCorrection subset pattern *
            conditionedPatternProductEnvelope wModulus pattern =
          |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
            (selectionPatternPrimePowerCorrection subset pattern *
              conditionedPatternProductEnvelope wModulus pattern) := by ring
        _ ≤ decay *
            (selectionPatternPrimePowerCorrection subset pattern *
              conditionedPatternProductEnvelope wModulus pattern) :=
          mul_le_mul_of_nonneg_right hDifference hResidual
    _ = decay * fixedSubsetCollisionPatternResidualEnvelope
        (forms := forms) wModulus subset := by
      unfold fixedSubsetCollisionPatternResidualEnvelope
      rw [Finset.mul_sum]

theorem normalizedFixedSubsetSignedInteraction_abs_le_primeDecay
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |fixedSubsetSignedInteraction level wModulus residue family subset| ≤
    (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
      (∏ prime : {prime // prime ∈ subset},
        2 * ((1 : ℝ) / (prime : ℕ)) ^ 2) *
      fixedSubsetCollisionPatternResidualEnvelope
        (forms := forms) wModulus subset := by
  have hPrime : ∀ prime ∈ subset, prime.Prime :=
    fun prime hPrime => prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange hPrime
  have hFixed := normalizedFixedSubsetSignedInteraction_abs_le_envelope
    (residue := residue) family hLevel hSubsetRange hSubsetCoprime hW
      hConstant hEnvelope
  have hDecay := fixedSubsetPatternEnvelope_le_primeDecay
    (residue := residue) family subset hPrime hSubsetCoprime hFamily
  calc
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
        |fixedSubsetSignedInteraction level wModulus residue family subset| ≤
      (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
        fixedSubsetPatternEnvelope wModulus residue family subset := hFixed
    _ ≤ (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
        ((∏ prime : {prime // prime ∈ subset},
          2 * ((1 : ℝ) / (prime : ℕ)) ^ 2) *
        fixedSubsetCollisionPatternResidualEnvelope
          (forms := forms) wModulus subset) :=
      mul_le_mul_of_nonneg_left hDecay (pow_nonneg (sq_nonneg _) _)
    _ = _ := by ring

end Submission.SieveFixedSubsetDecay
