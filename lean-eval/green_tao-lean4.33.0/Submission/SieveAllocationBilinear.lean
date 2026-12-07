import Submission.SieveAllocationPrimeProducts
import Submission.SieveSelbergDiagonal

open scoped BigOperators

namespace Submission.SieveAllocationBilinear

open Finset
open Submission.SieveAllocationPrimeProducts
open Submission.SieveExpansion
open Submission.SievePairAllocation
open Submission.SievePatternFiber
open Submission.SieveRescaledPairDensity
open Submission.SieveSelbergDiagonal
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

lemma decide_eq_bool_iff (proposition : Prop) [Decidable proposition]
    (value : Bool) :
    decide proposition = value ↔ (proposition ↔ value = true) := by
  cases value <;> simp

theorem pairPrimeAllocation_eq_iff
    (subset : Finset ℕ) (pair : ℕ × ℕ)
    (allocation : PatternPairAllocation subset) :
    pairPrimeAllocation subset pair = allocation ↔
      ∀ prime : {prime // prime ∈ subset},
        (((prime : ℕ) ∣ pair.1 ↔ (allocation prime).1 = true) ∧
          ((prime : ℕ) ∣ pair.2 ↔ (allocation prime).2 = true)) := by
  rw [funext_iff]
  apply forall_congr'
  intro prime
  rw [Prod.ext_iff]
  exact and_congr
    (decide_eq_bool_iff ((prime : ℕ) ∣ pair.1) (allocation prime).1)
    (decide_eq_bool_iff ((prime : ℕ) ∣ pair.2) (allocation prime).2)

noncomputable def allocationLeftDivisorSupport
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) : Finset ℕ := by
  classical
  exact (wCoprimeSquarefreeDivisorSupport level wModulus).filter fun divisor =>
    ∀ prime : {prime // prime ∈ subset},
      ((prime : ℕ) ∣ divisor ↔ (allocation prime).1 = true)

noncomputable def allocationRightDivisorSupport
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) : Finset ℕ := by
  classical
  exact (wCoprimeSquarefreeDivisorSupport level wModulus).filter fun divisor =>
    ∀ prime : {prime // prime ∈ subset},
      ((prime : ℕ) ∣ divisor ↔ (allocation prime).2 = true)

theorem allocationConditionedPairSupport_eq_product
    {forms level wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationConditionedPairSupport
        level wModulus subset pattern index allocation =
      allocationLeftDivisorSupport level wModulus subset allocation ×ˢ
        allocationRightDivisorSupport level wModulus subset allocation := by
  classical
  ext pair
  rcases pair with ⟨left, right⟩
  simp only [allocationConditionedPairSupport,
    conditionedDivisorPairSupport, Finset.mem_filter,
    wCoprimeSquarefreeDivisorPairSupport_eq_product,
    Finset.mem_product, allocationLeftDivisorSupport,
    allocationRightDivisorSupport]
  constructor
  · rintro ⟨⟨⟨hLeft, hRight⟩, hPattern⟩, hPairAllocation⟩
    have hSides := (pairPrimeAllocation_eq_iff subset (left, right) allocation).mp
      hPairAllocation
    exact ⟨⟨hLeft, fun prime => (hSides prime).1⟩,
      ⟨hRight, fun prime => (hSides prime).2⟩⟩
  · rintro ⟨⟨hLeft, hLeftCondition⟩, ⟨hRight, hRightCondition⟩⟩
    have hSides : ∀ prime : {prime // prime ∈ subset},
        (((prime : ℕ) ∣ left ↔ (allocation prime).1 = true) ∧
          ((prime : ℕ) ∣ right ↔ (allocation prime).2 = true)) :=
      fun prime => ⟨hLeftCondition prime, hRightCondition prime⟩
    refine ⟨⟨⟨hLeft, hRight⟩, ?_⟩,
      (pairPrimeAllocation_eq_iff subset (left, right) allocation).mpr hSides⟩
    intro prime
    calc
      index ∈ pattern prime ↔
          (allocation prime).1 = true ∨ (allocation prime).2 = true :=
        hAllocation prime
      _ ↔ (prime : ℕ) ∣ left ∨ (prime : ℕ) ∣ right :=
        or_congr (hLeftCondition prime).symm (hRightCondition prime).symm

theorem rescaledQuotientPairDensity_eq_selected_mul_lcmKernel
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    {pair : ℕ × ℕ}
    (hPair : pair ∈ conditionedDivisorPairSupport
      level wModulus subset pattern index) :
    rescaledQuotientPairDensity pattern index pair =
      (selectedPatternPrimeProduct pattern index : ℕ) *
        (1 / (pair.1.lcm pair.2 : ℝ)) := by
  have hProductPos := selectedPatternPrimeProduct_pos
    hSubsetRange pattern index
  have hDivides := selectedPatternPrimeProduct_dvd_pairLcm
    hSubsetRange pattern index hPair
  unfold rescaledQuotientPairDensity
  rw [Nat.cast_div hDivides (Nat.cast_ne_zero.mpr hProductPos.ne')]
  field_simp

theorem allocationQuotientDensitySum_eq_bilinear
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    (∑ pair ∈ allocationConditionedPairSupport
          level wModulus subset pattern index allocation,
        divisorPairCoefficient level pair *
          rescaledQuotientPairDensity pattern index pair) =
      (selectedPatternPrimeProduct pattern index : ℕ) *
        ∑ left ∈ allocationLeftDivisorSupport
            level wModulus subset allocation,
          ∑ right ∈ allocationRightDivisorSupport
              level wModulus subset allocation,
            sieveCoefficient level left * sieveCoefficient level right *
              (1 / (left.lcm right : ℝ)) := by
  rw [allocationConditionedPairSupport_eq_product
    pattern index allocation hAllocation, Finset.sum_product]
  calc
    (∑ left ∈ allocationLeftDivisorSupport level wModulus subset allocation,
        ∑ right ∈ allocationRightDivisorSupport level wModulus subset allocation,
          divisorPairCoefficient level (left, right) *
            rescaledQuotientPairDensity pattern index (left, right)) =
      ∑ left ∈ allocationLeftDivisorSupport level wModulus subset allocation,
        ∑ right ∈ allocationRightDivisorSupport level wModulus subset allocation,
          (selectedPatternPrimeProduct pattern index : ℕ) *
            (sieveCoefficient level left * sieveCoefficient level right *
              (1 / (left.lcm right : ℝ))) := by
      apply Finset.sum_congr rfl
      intro left hLeft
      apply Finset.sum_congr rfl
      intro right hRight
      have hPair : (left, right) ∈ conditionedDivisorPairSupport
          level wModulus subset pattern index := by
        have hFiber : (left, right) ∈ allocationConditionedPairSupport
            level wModulus subset pattern index allocation := by
          rw [allocationConditionedPairSupport_eq_product
            pattern index allocation hAllocation]
          exact Finset.mem_product.mpr ⟨hLeft, hRight⟩
        exact (Finset.mem_filter.mp hFiber).1
      rw [rescaledQuotientPairDensity_eq_selected_mul_lcmKernel
        hSubsetRange pattern index hPair]
      unfold divisorPairCoefficient
      ring
    _ = (selectedPatternPrimeProduct pattern index : ℕ) *
        ∑ left ∈ allocationLeftDivisorSupport level wModulus subset allocation,
          ∑ right ∈ allocationRightDivisorSupport level wModulus subset allocation,
            sieveCoefficient level left * sieveCoefficient level right *
              (1 / (left.lcm right : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro left hLeft
      rw [Finset.mul_sum]

end Submission.SieveAllocationBilinear
