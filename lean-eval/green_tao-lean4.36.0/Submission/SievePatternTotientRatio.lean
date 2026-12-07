import Submission.SievePatternEulerNorm

open scoped BigOperators

namespace Submission.SievePatternTotientRatio

open Finset
open Submission.SievePatternEnlargedModulus
open Submission.SievePatternEulerNorm
open Submission.SievePatternOneFormBound
open Submission.SieveSelectionPattern
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSignedSubsetExpansion

lemma totient_eq_prod_primeFactors_sub_one_of_squarefree
    {value : ℕ} (hValue : 0 < value) (hSquarefree : Squarefree value) :
    Nat.totient value = ∏ prime ∈ value.primeFactors, (prime - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree hSquarefree,
    Nat.div_self hValue, one_mul]

theorem real_div_totient_eq_primeFactorsProduct_of_squarefree
    {value : ℕ} (hValue : 0 < value) (hSquarefree : Squarefree value) :
    (value : ℝ) / Nat.totient value =
      ∏ prime ∈ value.primeFactors,
        (prime : ℝ) / ((prime - 1 : ℕ) : ℝ) := by
  rw [totient_eq_prod_primeFactors_sub_one_of_squarefree hValue hSquarefree,
    Finset.prod_div_distrib]
  push_cast
  have hProduct : (∏ prime ∈ value.primeFactors, (prime : ℝ)) = value := by
    have hNatural := Nat.prod_primeFactors_of_squarefree hSquarefree
    simpa only [Nat.cast_prod] using congrArg (fun natural : ℕ => (natural : ℝ)) hNatural
  rw [hProduct]

theorem patternAvoidancePrimeProduct_div_totient
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    ((patternAvoidancePrimeProduct pattern index avoided : ℕ) : ℝ) /
        Nat.totient (patternAvoidancePrimeProduct pattern index avoided) =
      ∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
        ((prime : ℕ) : ℝ) / ((((prime : ℕ) - 1 : ℕ) : ℝ)) := by
  have hPositive := patternAvoidancePrimeProduct_pos
    hSubsetRange pattern index avoided
  have hSquarefree := patternAvoidancePrimeProduct_squarefree
    hSubsetRange pattern index avoided
  rw [real_div_totient_eq_primeFactorsProduct_of_squarefree
    hPositive hSquarefree,
    patternAvoidancePrimeProduct_primeFactors
      hSubsetRange pattern index avoided]
  exact Finset.prod_image
    (f := fun prime : ℕ => (prime : ℝ) / ((prime - 1 : ℕ) : ℝ))
    (g := fun prime : {prime // prime ∈ subset} => (prime : ℕ))
    (fun first hFirst second hSecond hEqual => Subtype.ext hEqual)

theorem patternEulerModel_le_localProducts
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
        (∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
          ((prime : ℕ) : ℝ) / ((((prime : ℕ) - 1 : ℕ) : ℝ))) ^ 2 *
        (reciprocalEulerGlobalNormBound wModulus *
          ∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
            (1 + ((prime : ℕ) : ℝ)⁻¹)) := by
  rw [← patternAvoidancePrimeProduct_div_totient
    hSubsetRange pattern index avoided]
  exact patternEulerModel_le_explicitNorm
    hLevel hSubsetRange hSubsetCoprime hW pattern index avoided

end Submission.SievePatternTotientRatio
