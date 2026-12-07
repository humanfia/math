import Submission.SieveRescaledPairDensity

noncomputable section

open scoped BigOperators

namespace Submission.SievePairAllocation

open Finset
open Submission.SievePatternFiber
open Submission.SievePatternProduct
open Submission.SievePatternRescaling
open Submission.SieveRescaledPairDensity
open Submission.SieveSelectionPattern

abbrev PatternPairAllocation (subset : Finset ℕ) :=
  {prime // prime ∈ subset} → Bool × Bool

def AllocationRealizesPattern
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset) : Prop :=
  ∀ prime,
    index ∈ pattern prime ↔
      (allocation prime).1 = true ∨ (allocation prime).2 = true

noncomputable def patternPairAllocations
    {forms : ℕ} (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    Finset (PatternPairAllocation subset) := by
  classical
  exact Finset.univ.filter (AllocationRealizesPattern pattern index)

def pairPrimeAllocation (subset : Finset ℕ) (pair : ℕ × ℕ) :
    PatternPairAllocation subset :=
  fun prime => (decide ((prime : ℕ) ∣ pair.1),
    decide ((prime : ℕ) ∣ pair.2))

noncomputable def allocationConditionedPairSupport
    {forms : ℕ} (level wModulus : ℕ) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset) : Finset (ℕ × ℕ) := by
  classical
  exact (conditionedDivisorPairSupport
    level wModulus subset pattern index).filter fun pair =>
      pairPrimeAllocation subset pair = allocation

theorem pairPrimeAllocation_realizesPattern
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    {pair : ℕ × ℕ}
    (hPair : pair ∈ conditionedDivisorPairSupport
      level wModulus subset pattern index) :
    AllocationRealizesPattern pattern index
      (pairPrimeAllocation subset pair) := by
  have hPairData := Finset.mem_filter.mp hPair
  intro prime
  rw [hPairData.2 prime]
  simp [pairPrimeAllocation, decide_eq_true_eq]

lemma pairPrimeAllocation_mem_patternPairAllocations
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    {pair : ℕ × ℕ}
    (hPair : pair ∈ conditionedDivisorPairSupport
      level wModulus subset pattern index) :
    pairPrimeAllocation subset pair ∈
      patternPairAllocations subset pattern index := by
  classical
  rw [patternPairAllocations, Finset.mem_filter]
  exact ⟨Finset.mem_univ _,
    pairPrimeAllocation_realizesPattern pattern index hPair⟩

theorem rescaledConditionedOneFormSelbergFactor_eq_allocationSum
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈
      Submission.SieveSignedSubsetExpansion.assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    rescaledConditionedOneFormSelbergFactor
        level wModulus subset pattern index =
      ∑ allocation ∈ patternPairAllocations subset pattern index,
        ∑ pair ∈ allocationConditionedPairSupport
            level wModulus subset pattern index allocation,
          Submission.SieveExpansion.divisorPairCoefficient level pair *
            rescaledQuotientPairDensity pattern index pair := by
  rw [rescaledConditionedOneFormSelbergFactor_eq_quotientDensitySum
    hSubsetRange]
  unfold allocationConditionedPairSupport
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (fun pair hPair => pairPrimeAllocation_mem_patternPairAllocations
      pattern index hPair)
    (fun pair => Submission.SieveExpansion.divisorPairCoefficient level pair *
      rescaledQuotientPairDensity pattern index pair)

end Submission.SievePairAllocation
