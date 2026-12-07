import Submission.SievePatternEnlargedModulus
import Submission.SieveSelbergUniformVaryingModulus

open scoped BigOperators

namespace Submission.SievePatternOneFormBound

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePatternEnlargedModulus
open Submission.SieveSelectionPattern
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSmoothMass
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergUniformVaryingModulus
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion

private lemma prime_of_mem_assignmentPrimeSubsetRange
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (prime : {prime // prime ∈ subset}) : Nat.Prime prime := by
  have hSubset : subset ⊆ assignmentPrimeRange level forms :=
    Finset.mem_powerset.mp (Finset.mem_erase.mp hSubsetRange).2
  exact (Finset.mem_filter.mp (hSubset prime.property)).2

lemma patternAvoidancePrimeProduct_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    0 < patternAvoidancePrimeProduct pattern index avoided := by
  unfold patternAvoidancePrimeProduct
  apply Finset.prod_pos
  intro prime hPrime
  exact (prime_of_mem_assignmentPrimeSubsetRange hSubsetRange prime).pos

lemma patternAvoidancePrimeProduct_squarefree
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    Squarefree (patternAvoidancePrimeProduct pattern index avoided) := by
  unfold patternAvoidancePrimeProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro first hFirst second hSecond hNe
    change IsRelPrime (first : ℕ) (second : ℕ)
    rw [← Nat.coprime_iff_isRelPrime]
    apply (Nat.coprime_primes
      (prime_of_mem_assignmentPrimeSubsetRange hSubsetRange first)
      (prime_of_mem_assignmentPrimeSubsetRange hSubsetRange second)).mpr
    intro hValue
    exact hNe (Subtype.ext hValue)
  · intro prime hPrime
    exact (prime_of_mem_assignmentPrimeSubsetRange hSubsetRange prime).squarefree

lemma patternAvoidancePrimeProduct_coprime
    {forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    wModulus.Coprime (patternAvoidancePrimeProduct pattern index avoided) := by
  unfold patternAvoidancePrimeProduct
  rw [Nat.coprime_prod_right_iff]
  intro prime hPrime
  exact hSubsetCoprime prime prime.property

theorem oneFormSelbergFactor_mul_squarefree_le_eulerModel
    {level wModulus factorsProduct : ℕ} {constant : ℝ}
    (hW : 0 < wModulus) (hFactors : 0 < factorsProduct)
    (hCoprime : wModulus.Coprime factorsProduct)
    (hSquarefree : Squarefree factorsProduct)
    (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        oneFormSelbergFactor level (wModulus * factorsProduct) ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        oneFormSelbergEulerModel level (wModulus * factorsProduct) := by
  let coefficient := (wModulus : ℝ) / Nat.totient wModulus
  let bound := constant + coefficient
  have hCoefficient : 0 ≤ coefficient := by
    unfold coefficient
    positivity
  have hBound : 0 ≤ bound := add_nonneg hConstant hCoefficient
  rw [oneFormSelbergFactor_eq_coprimeTransformDiagonal,
    ← sum_ideal_diagonal_terms_eq_eulerModel (Nat.mul_pos hW hFactors),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro divisor hDivisor
  have hData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  have hDivisorPositive := (mem_divisorSupport.mp hData.1).1
  have hCoprimeParts := Nat.coprime_mul_iff_left.mp hData.2.2
  have hFactorsDivisor : factorsProduct.Coprime divisor := hCoprimeParts.2
  have hProductCoprime : wModulus.Coprime (factorsProduct * divisor) :=
    hCoprime.mul_right hCoprimeParts.1
  have hProductSquarefree : Squarefree (factorsProduct * divisor) :=
    (Nat.squarefree_mul hFactorsDivisor).mpr ⟨hSquarefree, hData.2.1⟩
  have hProductPositive : 0 < factorsProduct * divisor :=
    Nat.mul_pos hFactors hDivisorPositive
  let transform := coprimeMoebiusLogTransform ((level : ℝ) / divisor)
    (level / divisor) ((wModulus * factorsProduct) * divisor)
  let mass := factoredReciprocalMass (factorsProduct * divisor).primeFactors
  let weight := (Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2
  have hMass : 0 ≤ mass := by
    exact Submission.SieveSelbergDiagonalComparison.factoredReciprocalMass_nonnegative _
  have hWeight : 0 ≤ weight := by
    unfold weight
    positivity
  have hTransform : |transform| ≤ bound * mass := by
    simpa [transform, bound, mass, Nat.mul_assoc] using
      (abs_floorScaledTransform_mul_squarefree_le_factoredMass
        hW hDivisorPositive hProductCoprime hProductSquarefree
          hConstant hEnvelope)
  have hTransformSq : transform ^ 2 ≤ (bound * mass) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hBound, abs_of_nonneg hMass] using hTransform
  have hIdeal : coefficient * mass =
      (((wModulus * factorsProduct) * divisor : ℕ) : ℝ) /
        Nat.totient ((wModulus * factorsProduct) * divisor) := by
    have hMassIdentity := fixedModulus_mul_factoredReciprocalMass
      hW hProductPositive hProductCoprime
    unfold coefficient mass
    simpa [Nat.mul_assoc] using hMassIdentity
  change coefficient ^ 2 * (weight * transform ^ 2) ≤
    bound ^ 2 *
      (weight *
        ((((wModulus * factorsProduct) * divisor : ℕ) : ℝ) /
          Nat.totient ((wModulus * factorsProduct) * divisor)) ^ 2)
  calc
    coefficient ^ 2 * (weight * transform ^ 2) ≤
        coefficient ^ 2 * (weight * (bound * mass) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hTransformSq hWeight)
        (sq_nonneg coefficient)
    _ = bound ^ 2 * (weight * (coefficient * mass) ^ 2) := by ring
    _ = _ := by rw [hIdeal]

theorem patternOneFormSelbergFactor_le_eulerModel
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        oneFormSelbergFactor level
          (patternAvoidanceModulus wModulus pattern index avoided) ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        oneFormSelbergEulerModel level
          (patternAvoidanceModulus wModulus pattern index avoided) := by
  unfold patternAvoidanceModulus
  exact oneFormSelbergFactor_mul_squarefree_le_eulerModel
    hW (patternAvoidancePrimeProduct_pos hSubsetRange pattern index avoided)
    (patternAvoidancePrimeProduct_coprime hSubsetCoprime pattern index avoided)
    (patternAvoidancePrimeProduct_squarefree hSubsetRange pattern index avoided)
    hConstant hEnvelope

end Submission.SievePatternOneFormBound
