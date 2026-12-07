import Submission.SievePatternInclusionExclusion

open scoped BigOperators

namespace Submission.SievePatternEnlargedModulus

open Finset
open Submission.SieveCollisionPrimeOuter
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePatternFiber
open Submission.SievePatternInclusionExclusion
open Submission.SievePatternProduct
open Submission.SieveSelectionPattern
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion

noncomputable def patternAvoidancePrimeSupport
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    Finset {prime // prime ∈ subset} :=
  unselectedPatternPrimeSupport pattern index ∪ avoided

noncomputable def patternAvoidancePrimeProduct
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) : ℕ :=
  ∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided, (prime : ℕ)

noncomputable def patternAvoidanceModulus
    {forms : ℕ} (wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) : ℕ :=
  wModulus * patternAvoidancePrimeProduct pattern index avoided

private lemma prime_of_mem_assignmentPrimeSubsetRange
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (prime : {prime // prime ∈ subset}) : Nat.Prime prime := by
  have hSubset : subset ⊆ assignmentPrimeRange level forms :=
    Finset.mem_powerset.mp (Finset.mem_erase.mp hSubsetRange).2
  exact (Finset.mem_filter.mp (hSubset prime.property)).2

theorem pairWCoprime_patternAvoidanceModulus_iff
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) (pair : ℕ × ℕ) :
    PairWCoprime
        (patternAvoidanceModulus wModulus pattern index avoided) pair ↔
      PairWCoprime wModulus pair ∧
        ∀ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
          ¬ ((prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2) := by
  unfold PairWCoprime patternAvoidanceModulus patternAvoidancePrimeProduct
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_prod_left_iff]
  constructor
  · rintro ⟨⟨hWFirst, hProductFirst⟩, hWSecond, hProductSecond⟩
    refine ⟨⟨hWFirst, hWSecond⟩, ?_⟩
    intro prime hPrime hDivides
    have hPrimeValue := prime_of_mem_assignmentPrimeSubsetRange hSubsetRange prime
    rcases hDivides with hFirst | hSecond
    · exact (hPrimeValue.coprime_iff_not_dvd.mp
        (hProductFirst prime hPrime)) hFirst
    · exact (hPrimeValue.coprime_iff_not_dvd.mp
        (hProductSecond prime hPrime)) hSecond
  · rintro ⟨⟨hWFirst, hWSecond⟩, hAvoids⟩
    refine ⟨⟨hWFirst, ?_⟩, hWSecond, ?_⟩
    · intro prime hPrime
      exact (prime_of_mem_assignmentPrimeSubsetRange hSubsetRange prime).coprime_iff_not_dvd.mpr
        (fun hDivides => hAvoids prime hPrime (Or.inl hDivides))
    · intro prime hPrime
      exact (prime_of_mem_assignmentPrimeSubsetRange hSubsetRange prime).coprime_iff_not_dvd.mpr
        (fun hDivides => hAvoids prime hPrime (Or.inr hDivides))

theorem patternNondivisibilityPairSupport_eq_enlargedModulus
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    patternNondivisibilityPairSupport level wModulus pattern index avoided =
      wCoprimeSquarefreeDivisorPairSupport level
        (patternAvoidanceModulus wModulus pattern index avoided) := by
  classical
  ext pair
  simp only [patternNondivisibilityPairSupport,
    unselectedPatternDivisorPairSupport, Finset.mem_filter,
    mem_wCoprimeSquarefreeDivisorPairSupport,
    pairWCoprime_patternAvoidanceModulus_iff hSubsetRange,
    patternAvoidancePrimeSupport, Finset.mem_union]
  aesop

theorem patternNondivisibilityPairSum_eq_oneFormSelbergFactor
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    (∑ pair ∈ patternNondivisibilityPairSupport
          level wModulus pattern index avoided,
        divisorPairCoefficient level pair *
          independentPairDensity wModulus pair) =
      oneFormSelbergFactor level
        (patternAvoidanceModulus wModulus pattern index avoided) := by
  classical
  rw [patternNondivisibilityPairSupport_eq_enlargedModulus
    hSubsetRange pattern index avoided,
    oneFormSelbergFactor_eq_wCoprime_sum]
  apply Finset.sum_congr rfl
  intro pair hPair
  have hEnlargedCoprime : PairWCoprime
      (patternAvoidanceModulus wModulus pattern index avoided) pair :=
    (mem_wCoprimeSquarefreeDivisorPairSupport.mp hPair).2
  have hWCoprime : PairWCoprime wModulus pair :=
    (pairWCoprime_patternAvoidanceModulus_iff
      hSubsetRange pattern index avoided pair).mp hEnlargedCoprime |>.1
  rw [independentPairDensity, if_pos hWCoprime]

theorem conditionedOneFormSelbergFactor_eq_enlargedModulusSum
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    conditionedOneFormSelbergFactor level wModulus subset pattern index =
      ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
        (-1 : ℝ) ^ avoided.card *
          oneFormSelbergFactor level
            (patternAvoidanceModulus wModulus pattern index avoided) := by
  rw [conditionedOneFormSelbergFactor_eq_inclusionExclusion]
  apply Finset.sum_congr rfl
  intro avoided hAvoided
  rw [patternNondivisibilityPairSum_eq_oneFormSelbergFactor
    hSubsetRange pattern index avoided]

end Submission.SievePatternEnlargedModulus
