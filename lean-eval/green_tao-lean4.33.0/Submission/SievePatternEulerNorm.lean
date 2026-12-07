import Submission.SieveSelbergUniformEulerBound

open scoped BigOperators

namespace Submission.SievePatternEulerNorm

open Finset
open Submission.SievePatternEnlargedModulus
open Submission.SievePatternOneFormBound
open Submission.SieveSelectionPattern
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergUniformEulerBound
open Submission.SieveSignedSubsetExpansion

theorem reciprocalEulerExceptionalNorm_mul
    {left right : ℕ} (hLeft : 0 < left) (hRight : 0 < right)
    (hCoprime : left.Coprime right) :
    reciprocalEulerExceptionalNorm (left * right) =
      reciprocalEulerExceptionalNorm left *
        reciprocalEulerExceptionalNorm right := by
  unfold reciprocalEulerExceptionalNorm
  rw [Nat.primeFactors_mul hLeft.ne' hRight.ne',
    Finset.prod_union hCoprime.disjoint_primeFactors]

theorem reciprocalEulerGlobalNormBound_mul
    {left right : ℕ} (hLeft : 0 < left) (hRight : 0 < right)
    (hCoprime : left.Coprime right) :
    reciprocalEulerGlobalNormBound (left * right) =
      reciprocalEulerGlobalNormBound left *
        reciprocalEulerExceptionalNorm right := by
  unfold reciprocalEulerGlobalNormBound
  rw [reciprocalEulerExceptionalNorm_mul hLeft hRight hCoprime]
  ring

theorem patternAvoidancePrimeProduct_primeFactors
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    (patternAvoidancePrimeProduct pattern index avoided).primeFactors =
      (patternAvoidancePrimeSupport pattern index avoided).image
        (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) := by
  let support := patternAvoidancePrimeSupport pattern index avoided
  have hInjective : Set.InjOn (fun prime : {prime // prime ∈ subset} => (prime : ℕ))
      (support : Set {prime // prime ∈ subset}) := fun first hFirst second hSecond hEq =>
    Subtype.ext hEq
  have hPrime : ∀ prime ∈ support.image
      (fun prime : {prime // prime ∈ subset} => (prime : ℕ)),
      Nat.Prime prime := by
    intro prime hPrime
    obtain ⟨source, hSource, rfl⟩ := Finset.mem_image.mp hPrime
    have hSubset : subset ⊆
        Submission.SieveSignedPrimeOuter.assignmentPrimeRange level forms :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp hSubsetRange).2
    exact (Finset.mem_filter.mp (hSubset source.property)).2
  unfold patternAvoidancePrimeProduct
  change (∏ prime ∈ support, (prime : ℕ)).primeFactors =
    support.image (fun prime : {prime // prime ∈ subset} => (prime : ℕ))
  have hProduct :
      (∏ prime ∈ support, (prime : ℕ)) =
        ∏ prime ∈ support.image
          (fun prime : {prime // prime ∈ subset} => (prime : ℕ)), prime :=
    (Finset.prod_image (f := fun prime : ℕ => prime)
      (g := fun prime : {prime // prime ∈ subset} => (prime : ℕ))
      hInjective).symm
  rw [hProduct, Nat.primeFactors_prod hPrime]

theorem reciprocalEulerGlobalNormBound_patternAvoidanceModulus
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    reciprocalEulerGlobalNormBound
        (patternAvoidanceModulus wModulus pattern index avoided) =
      reciprocalEulerGlobalNormBound wModulus *
        ∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
          (1 + ((prime : ℕ) : ℝ)⁻¹) := by
  let product := patternAvoidancePrimeProduct pattern index avoided
  have hProductPositive := patternAvoidancePrimeProduct_pos
    hSubsetRange pattern index avoided
  have hProductCoprime := patternAvoidancePrimeProduct_coprime
    hSubsetCoprime pattern index avoided
  rw [patternAvoidanceModulus,
    reciprocalEulerGlobalNormBound_mul hW hProductPositive hProductCoprime]
  unfold reciprocalEulerExceptionalNorm
  rw [patternAvoidancePrimeProduct_primeFactors
    hSubsetRange pattern index avoided]
  apply congrArg (fun value : ℝ => reciprocalEulerGlobalNormBound wModulus * value)
  exact Finset.prod_image
    (f := fun prime : ℕ => 1 + (prime : ℝ)⁻¹)
    (g := fun prime : {prime // prime ∈ subset} => (prime : ℕ))
    (fun first hFirst second hSecond hEqual => Subtype.ext hEqual)

theorem patternEulerModel_le_explicitNorm
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    Submission.SieveExpansion.majorantNormalizer wModulus level *
        oneFormSelbergEulerModel level
          (patternAvoidanceModulus wModulus pattern index avoided) ≤
      2 * ((wModulus : ℝ) / Nat.totient wModulus) *
        (((patternAvoidancePrimeProduct pattern index avoided : ℕ) : ℝ) /
          Nat.totient (patternAvoidancePrimeProduct pattern index avoided)) ^ 2 *
        (reciprocalEulerGlobalNormBound wModulus *
          ∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
            (1 + ((prime : ℕ) : ℝ)⁻¹)) := by
  have hProductPositive := patternAvoidancePrimeProduct_pos
    hSubsetRange pattern index avoided
  have hProductCoprime := patternAvoidancePrimeProduct_coprime
    hSubsetCoprime pattern index avoided
  have hBound := majorantNormalizer_mul_eulerModel_mul_squarefree_le_globalNorm
    hLevel hW hProductPositive hProductCoprime
  rw [← patternAvoidanceModulus] at hBound
  rw [reciprocalEulerGlobalNormBound_patternAvoidanceModulus
    hSubsetRange hSubsetCoprime hW pattern index avoided] at hBound
  exact hBound

end Submission.SievePatternEulerNorm
