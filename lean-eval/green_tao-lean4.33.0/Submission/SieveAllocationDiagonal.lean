import Submission.SieveAllocationBilinear

open scoped BigOperators

namespace Submission.SieveAllocationDiagonal

open Finset
open Submission.SieveAllocationBilinear
open Submission.SieveAllocationPrimeProducts
open Submission.SieveExpansion
open Submission.SievePairAllocation
open Submission.SieveRescaledPairDensity
open Submission.SieveSelbergDiagonal
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

lemma pairBilinearKernel_eq_totient_sum
    {level left right : ℕ}
    (hLeft : left ∈ divisorSupport level)
    (hRight : right ∈ divisorSupport level)
    (leftCoefficient rightCoefficient : ℕ → ℝ) :
    leftCoefficient left * rightCoefficient right *
        (1 / (left.lcm right : ℝ)) =
      ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          ((if divisor ∣ left then leftCoefficient left / left else 0) *
            (if divisor ∣ right then rightCoefficient right / right else 0)) := by
  have hLeftPositive := (mem_divisorSupport.mp hLeft).1
  have hRightPositive := (mem_divisorSupport.mp hRight).1
  have hLeftReal : (left : ℝ) ≠ 0 := by positivity
  have hRightReal : (right : ℝ) ≠ 0 := by positivity
  rw [one_div_lcm_cast_eq_gcd_div_mul hLeftPositive hRightPositive]
  calc
    leftCoefficient left * rightCoefficient right *
          ((left.gcd right : ℝ) / ((left : ℝ) * right)) =
        (left.gcd right : ℝ) *
          ((leftCoefficient left / left) *
            (rightCoefficient right / right)) := by
      field_simp
    _ = (∑ divisor ∈ divisorSupport level,
          if divisor ∣ left ∧ divisor ∣ right then
            (Nat.totient divisor : ℝ) else 0) *
          ((leftCoefficient left / left) *
            (rightCoefficient right / right)) := by
      rw [sum_totient_common_divisors hLeft]
    _ = ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          ((if divisor ∣ left then leftCoefficient left / left else 0) *
            (if divisor ∣ right then rightCoefficient right / right else 0)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      by_cases hDivisorLeft : divisor ∣ left <;>
        by_cases hDivisorRight : divisor ∣ right <;>
        simp [hDivisorLeft, hDivisorRight]

theorem lcmBilinearForm_eq_totientDiagonal
    (level : ℕ) (leftSupport rightSupport : Finset ℕ)
    (leftCoefficient rightCoefficient : ℕ → ℝ)
    (hLeftSupport : ∀ divisor ∈ leftSupport, divisor ∈ divisorSupport level)
    (hRightSupport : ∀ divisor ∈ rightSupport, divisor ∈ divisorSupport level) :
    (∑ left ∈ leftSupport, ∑ right ∈ rightSupport,
        leftCoefficient left * rightCoefficient right *
          (1 / (left.lcm right : ℝ))) =
      ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          divisorTransform leftSupport leftCoefficient divisor *
            divisorTransform rightSupport rightCoefficient divisor := by
  calc
    (∑ left ∈ leftSupport, ∑ right ∈ rightSupport,
        leftCoefficient left * rightCoefficient right *
          (1 / (left.lcm right : ℝ))) =
      ∑ left ∈ leftSupport, ∑ right ∈ rightSupport,
        ∑ divisor ∈ divisorSupport level,
          (Nat.totient divisor : ℝ) *
            ((if divisor ∣ left then leftCoefficient left / left else 0) *
              (if divisor ∣ right then rightCoefficient right / right else 0)) := by
      apply Finset.sum_congr rfl
      intro left hLeft
      apply Finset.sum_congr rfl
      intro right hRight
      exact pairBilinearKernel_eq_totient_sum
        (hLeftSupport left hLeft) (hRightSupport right hRight)
          leftCoefficient rightCoefficient
    _ = ∑ left ∈ leftSupport, ∑ divisor ∈ divisorSupport level,
        ∑ right ∈ rightSupport,
          (Nat.totient divisor : ℝ) *
            ((if divisor ∣ left then leftCoefficient left / left else 0) *
              (if divisor ∣ right then rightCoefficient right / right else 0)) := by
      apply Finset.sum_congr rfl
      intro left hLeft
      rw [Finset.sum_comm]
    _ = ∑ divisor ∈ divisorSupport level, ∑ left ∈ leftSupport,
        ∑ right ∈ rightSupport,
          (Nat.totient divisor : ℝ) *
            ((if divisor ∣ left then leftCoefficient left / left else 0) *
              (if divisor ∣ right then rightCoefficient right / right else 0)) := by
      rw [Finset.sum_comm]
    _ = ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          divisorTransform leftSupport leftCoefficient divisor *
            divisorTransform rightSupport rightCoefficient divisor := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      unfold divisorTransform
      let leftTerm := fun left =>
        if divisor ∣ left then leftCoefficient left / left else 0
      let rightTerm := fun right =>
        if divisor ∣ right then rightCoefficient right / right else 0
      calc
        (∑ left ∈ leftSupport, ∑ right ∈ rightSupport,
            (Nat.totient divisor : ℝ) *
              (leftTerm left * rightTerm right)) =
          (Nat.totient divisor : ℝ) *
            ∑ left ∈ leftSupport, ∑ right ∈ rightSupport,
              leftTerm left * rightTerm right := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro left hLeft
            rw [Finset.mul_sum]
        _ = (Nat.totient divisor : ℝ) *
            ((∑ left ∈ leftSupport, leftTerm left) *
              ∑ right ∈ rightSupport, rightTerm right) := by
            rw [Finset.sum_mul_sum]
        _ = ((Nat.totient divisor : ℝ) *
              ∑ left ∈ leftSupport, leftTerm left) *
            ∑ right ∈ rightSupport, rightTerm right := by ring

noncomputable def allocationLeftDivisorTransform
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) (divisor : ℕ) : ℝ :=
  divisorTransform
    (allocationLeftDivisorSupport level wModulus subset allocation)
    (sieveCoefficient level) divisor

noncomputable def allocationRightDivisorTransform
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) (divisor : ℕ) : ℝ :=
  divisorTransform
    (allocationRightDivisorSupport level wModulus subset allocation)
    (sieveCoefficient level) divisor

noncomputable def rescaledAllocationLeftTransform
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) (divisor : ℕ) : ℝ :=
  (allocationLeftPrimeProduct subset allocation : ℕ) *
    allocationLeftDivisorTransform level wModulus subset allocation divisor

noncomputable def rescaledAllocationRightTransform
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) (divisor : ℕ) : ℝ :=
  (allocationRightPrimeProduct subset allocation : ℕ) *
    allocationRightDivisorTransform level wModulus subset allocation divisor

noncomputable def allocationOverlapCoefficient
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset) : ℝ :=
  (selectedPatternPrimeProduct pattern index : ℕ) /
    ((allocationLeftPrimeProduct subset allocation : ℕ) *
      (allocationRightPrimeProduct subset allocation : ℕ) : ℝ)

lemma allocationOneSidedSupport_subset_divisorSupport
    {level wModulus : ℕ} {subset : Finset ℕ}
    (allocation : PatternPairAllocation subset) :
    (∀ divisor ∈ allocationLeftDivisorSupport
        level wModulus subset allocation, divisor ∈ divisorSupport level) ∧
      (∀ divisor ∈ allocationRightDivisorSupport
        level wModulus subset allocation, divisor ∈ divisorSupport level) := by
  constructor
  · intro divisor hDivisor
    exact (mem_wCoprimeSquarefreeDivisorSupport.mp
      (Finset.mem_filter.mp hDivisor).1).1
  · intro divisor hDivisor
    exact (mem_wCoprimeSquarefreeDivisorSupport.mp
      (Finset.mem_filter.mp hDivisor).1).1

theorem allocationBilinearSum_eq_diagonal
    {level wModulus : ℕ} {subset : Finset ℕ}
    (allocation : PatternPairAllocation subset) :
    (∑ left ∈ allocationLeftDivisorSupport level wModulus subset allocation,
        ∑ right ∈ allocationRightDivisorSupport level wModulus subset allocation,
          sieveCoefficient level left * sieveCoefficient level right *
            (1 / (left.lcm right : ℝ))) =
      ∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          allocationLeftDivisorTransform
            level wModulus subset allocation divisor *
          allocationRightDivisorTransform
            level wModulus subset allocation divisor := by
  unfold allocationLeftDivisorTransform allocationRightDivisorTransform
  have hSupport := allocationOneSidedSupport_subset_divisorSupport
    (level := level) (wModulus := wModulus) allocation
  exact lcmBilinearForm_eq_totientDiagonal level _ _ _ _ hSupport.1 hSupport.2

theorem allocationQuotientDensitySum_eq_rescaledDiagonal
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    (∑ pair ∈ allocationConditionedPairSupport
          level wModulus subset pattern index allocation,
        divisorPairCoefficient level pair *
          rescaledQuotientPairDensity pattern index pair) =
      allocationOverlapCoefficient pattern index allocation *
        ∑ divisor ∈ divisorSupport level,
          (Nat.totient divisor : ℝ) *
            rescaledAllocationLeftTransform
              level wModulus subset allocation divisor *
            rescaledAllocationRightTransform
              level wModulus subset allocation divisor := by
  rw [allocationQuotientDensitySum_eq_bilinear
    hSubsetRange pattern index allocation hAllocation,
    allocationBilinearSum_eq_diagonal]
  have hLeftPos := allocationLeftPrimeProduct_pos hSubsetRange allocation
  have hRightPos := allocationRightPrimeProduct_pos hSubsetRange allocation
  have hTransformProduct :
      (∑ divisor ∈ divisorSupport level,
          (Nat.totient divisor : ℝ) *
            rescaledAllocationLeftTransform
              level wModulus subset allocation divisor *
            rescaledAllocationRightTransform
              level wModulus subset allocation divisor) =
        ((allocationLeftPrimeProduct subset allocation : ℕ) *
          (allocationRightPrimeProduct subset allocation : ℕ) : ℝ) *
          ∑ divisor ∈ divisorSupport level,
            (Nat.totient divisor : ℝ) *
              allocationLeftDivisorTransform
                level wModulus subset allocation divisor *
              allocationRightDivisorTransform
                level wModulus subset allocation divisor := by
    unfold rescaledAllocationLeftTransform rescaledAllocationRightTransform
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro divisor hDivisor
    ring
  unfold allocationOverlapCoefficient
  rw [hTransformProduct]
  field_simp

lemma allocationOverlapCoefficient_nonnegative
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset) :
    0 ≤ allocationOverlapCoefficient pattern index allocation := by
  unfold allocationOverlapCoefficient
  positivity

theorem allocationOverlapCoefficient_le_one
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationOverlapCoefficient pattern index allocation ≤ 1 := by
  have hLeftPos := allocationLeftPrimeProduct_pos hSubsetRange allocation
  have hRightPos := allocationRightPrimeProduct_pos hSubsetRange allocation
  have hLcm := allocationPrimeProducts_lcm_eq_selected
    hSubsetRange pattern index allocation hAllocation
  unfold allocationOverlapCoefficient
  rw [div_le_one (by positivity)]
  exact_mod_cast hLcm ▸ Nat.le_of_dvd (Nat.mul_pos hLeftPos hRightPos)
    (Nat.lcm_dvd_mul _ _)

end Submission.SieveAllocationDiagonal
