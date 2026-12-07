import Submission.SieveAllocationResidualBound

open scoped BigOperators

namespace Submission.SieveAllocationResidualDiagonal

open Finset
open Submission.SieveAllocationDiagonal
open Submission.SieveAllocationPrimeProducts
open Submission.SieveAllocationResidualBound
open Submission.SieveAllocationTransformBound
open Submission.SieveExpansion
open Submission.SievePairAllocation
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

noncomputable def allocationPrimeOverlap
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset) : ℕ :=
  (allocationLeftPrimeProduct subset allocation).gcd
    (allocationRightPrimeProduct subset allocation)

lemma allocationCoordinateResidual_dvd_divisor
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    (divisor : ℕ) :
    allocationCoordinateResidual subset allocation coordinate divisor ∣ divisor := by
  let product := allocationCoordinatePrimeProduct subset allocation coordinate
  let residual := allocationCoordinateResidual subset allocation coordinate divisor
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hBaseDivides :
      allocationCoordinateBase subset allocation coordinate divisor ∣
        product * divisor :=
    Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
  have hProductResidual : product * residual ∣ product * divisor := by
    rw [← allocationCoordinateBase_eq_product_mul_residual]
    exact hBaseDivides
  exact Nat.dvd_of_mul_dvd_mul_left hProductPositive hProductResidual

lemma divisor_dvd_allocationCoordinateProduct_mul_residual
    {subset : Finset ℕ} (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) :
    divisor ∣ allocationCoordinatePrimeProduct subset allocation coordinate *
      allocationCoordinateResidual subset allocation coordinate divisor := by
  rw [← allocationCoordinateBase_eq_product_mul_residual]
  exact Nat.dvd_lcm_right _ _

theorem allocationCoordinateResidual_eq
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset)
    (first second : AllocationCoordinate) {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hFirst : AllocationCoordinateCompatible allocation first divisor)
    (hSecond : AllocationCoordinateCompatible allocation second divisor) :
    allocationCoordinateResidual subset allocation first divisor =
      allocationCoordinateResidual subset allocation second divisor := by
  let firstResidual := allocationCoordinateResidual subset allocation first divisor
  let secondResidual := allocationCoordinateResidual subset allocation second divisor
  let subsetProduct := assignmentSubsetPrimeProduct subset
  have hFirstCoprimeSubset : firstResidual.Coprime subsetProduct :=
    (assignmentSubsetProduct_coprime_residual
      hSubsetRange allocation first hDivisor hFirst).symm
  have hSecondCoprimeSubset : secondResidual.Coprime subsetProduct :=
    (assignmentSubsetProduct_coprime_residual
      hSubsetRange allocation second hDivisor hSecond).symm
  have hFirstProductDvdSubset :=
    allocationCoordinatePrimeProduct_dvd_subsetProduct allocation first
  have hSecondProductDvdSubset :=
    allocationCoordinatePrimeProduct_dvd_subsetProduct allocation second
  apply Nat.dvd_antisymm
  · have hFirstDivisor := allocationCoordinateResidual_dvd_divisor
      hSubsetRange allocation first divisor
    have hDivisorSecond :=
      divisor_dvd_allocationCoordinateProduct_mul_residual allocation second divisor
    have hFirstDivides : firstResidual ∣
        allocationCoordinatePrimeProduct subset allocation second * secondResidual :=
      hFirstDivisor.trans hDivisorSecond
    exact ((hFirstCoprimeSubset.of_dvd_right hSecondProductDvdSubset).dvd_mul_left).mp
      hFirstDivides
  · have hSecondDivisor := allocationCoordinateResidual_dvd_divisor
      hSubsetRange allocation second divisor
    have hDivisorFirst :=
      divisor_dvd_allocationCoordinateProduct_mul_residual allocation first divisor
    have hSecondDivides : secondResidual ∣
        allocationCoordinatePrimeProduct subset allocation first * firstResidual :=
      hSecondDivisor.trans hDivisorFirst
    exact ((hSecondCoprimeSubset.of_dvd_right hFirstProductDvdSubset).dvd_mul_left).mp
      hSecondDivides

theorem allocationOverlapCoefficient_eq_inv_gcd
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationOverlapCoefficient pattern index allocation =
      1 / (allocationPrimeOverlap subset allocation : ℝ) := by
  let left := allocationLeftPrimeProduct subset allocation
  let right := allocationRightPrimeProduct subset allocation
  have hLeftPositive := allocationLeftPrimeProduct_pos hSubsetRange allocation
  have hRightPositive := allocationRightPrimeProduct_pos hSubsetRange allocation
  have hLcm := allocationPrimeProducts_lcm_eq_selected
    hSubsetRange pattern index allocation hAllocation
  unfold allocationOverlapCoefficient allocationPrimeOverlap
  rw [← hLcm, ← Nat.cast_mul, ← Nat.lcm_mul_gcd]
  push_cast
  have hLcmPositive : 0 < left.lcm right :=
    Nat.lcm_pos hLeftPositive hRightPositive
  have hGcdPositive : 0 < left.gcd right :=
    Nat.gcd_pos_of_pos_left right hLeftPositive
  field_simp

theorem totient_divisor_le_overlap_mul_residual
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hLeftCompatible : AllocationCoordinateCompatible allocation Prod.fst divisor)
    (hRightCompatible : AllocationCoordinateCompatible allocation Prod.snd divisor) :
    Nat.totient divisor ≤ allocationPrimeOverlap subset allocation *
      Nat.totient (allocationCoordinateResidual
        subset allocation Prod.fst divisor) := by
  let left := allocationLeftPrimeProduct subset allocation
  let right := allocationRightPrimeProduct subset allocation
  let overlap := allocationPrimeOverlap subset allocation
  let residual := allocationCoordinateResidual subset allocation Prod.fst divisor
  have hLeftPositive := allocationLeftPrimeProduct_pos hSubsetRange allocation
  have hRightPositive := allocationRightPrimeProduct_pos hSubsetRange allocation
  have hResidualPositive := allocationCoordinateResidual_pos
    hSubsetRange allocation Prod.fst
      (mem_divisorSupport.mp
        (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  have hResidualEq := allocationCoordinateResidual_eq hSubsetRange allocation
    Prod.fst Prod.snd hDivisor hLeftCompatible hRightCompatible
  have hDivisorLeft :=
    divisor_dvd_allocationCoordinateProduct_mul_residual
      allocation Prod.fst divisor
  have hDivisorRight :=
    divisor_dvd_allocationCoordinateProduct_mul_residual
      allocation Prod.snd divisor
  change divisor ∣ allocationLeftPrimeProduct subset allocation *
    allocationCoordinateResidual subset allocation Prod.fst divisor at hDivisorLeft
  change divisor ∣ allocationRightPrimeProduct subset allocation *
    allocationCoordinateResidual subset allocation Prod.snd divisor at hDivisorRight
  have hDivisorGcd : divisor ∣ overlap * residual := by
    have hGcd : divisor ∣
        (left * residual).gcd (right * residual) := by
      apply Nat.dvd_gcd
      · exact hDivisorLeft
      · simpa only [right, residual, hResidualEq] using hDivisorRight
    simpa [overlap, allocationPrimeOverlap, Nat.gcd_mul_right] using hGcd
  have hOverlapDvdSubset : overlap ∣ assignmentSubsetPrimeProduct subset :=
    (Nat.gcd_dvd_left left right).trans
      (allocationCoordinatePrimeProduct_dvd_subsetProduct allocation Prod.fst)
  have hOverlapCoprimeResidual : overlap.Coprime residual :=
    (assignmentSubsetProduct_coprime_residual
      hSubsetRange allocation Prod.fst hDivisor hLeftCompatible).of_dvd_left
        hOverlapDvdSubset
  have hOverlapPositive : 0 < overlap := by
    change 0 < (allocationLeftPrimeProduct subset allocation).gcd
      (allocationRightPrimeProduct subset allocation)
    exact Nat.gcd_pos_of_pos_left _ hLeftPositive
  have hTotientDivides := Nat.totient_dvd_of_dvd hDivisorGcd
  have hTotientLe : Nat.totient divisor ≤ Nat.totient (overlap * residual) :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hOverlapPositive hResidualPositive))
      hTotientDivides
  rw [Nat.totient_mul hOverlapCoprimeResidual] at hTotientLe
  exact hTotientLe.trans (Nat.mul_le_mul_right _ (Nat.totient_le overlap))

theorem overlap_mul_totient_le_residualTotient
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hLeftCompatible : AllocationCoordinateCompatible allocation Prod.fst divisor)
    (hRightCompatible : AllocationCoordinateCompatible allocation Prod.snd divisor) :
    allocationOverlapCoefficient pattern index allocation *
        (Nat.totient divisor : ℝ) ≤
      Nat.totient (allocationCoordinateResidual
        subset allocation Prod.fst divisor) := by
  have hOverlapPositive : 0 < allocationPrimeOverlap subset allocation := by
    unfold allocationPrimeOverlap
    exact Nat.gcd_pos_of_pos_left _
      (allocationLeftPrimeProduct_pos hSubsetRange allocation)
  rw [allocationOverlapCoefficient_eq_inv_gcd
    hSubsetRange pattern index allocation hAllocation, one_div, inv_mul_eq_div]
  apply (div_le_iff₀ (by exact_mod_cast hOverlapPositive)).mpr
  have hNatural := totient_divisor_le_overlap_mul_residual
    hSubsetRange allocation hDivisor hLeftCompatible hRightCompatible
  exact_mod_cast (by simpa [Nat.mul_comm] using hNatural)

theorem allocationDiagonalSummand_abs_le_residualKernel
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hLeftCompatible : AllocationCoordinateCompatible allocation Prod.fst divisor)
    (hRightCompatible : AllocationCoordinateCompatible allocation Prod.snd divisor) :
    |allocationOverlapCoefficient pattern index allocation *
        (Nat.totient divisor : ℝ) *
        (rescaledAllocationLeftTransform
          level wModulus subset allocation divisor *
        rescaledAllocationRightTransform
          level wModulus subset allocation divisor)| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
          Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
        (1 / (Nat.totient (allocationCoordinateResidual
          subset allocation Prod.fst divisor) : ℝ)) := by
  let coefficient := constant + (wModulus : ℝ) / Nat.totient wModulus
  let subsetMass := ((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
    Nat.totient (assignmentSubsetPrimeProduct subset)
  let residual := allocationCoordinateResidual subset allocation Prod.fst divisor
  have hCoefficient : 0 ≤ coefficient := add_nonneg hConstant (by positivity)
  have hSubsetMass : 0 ≤ subsetMass := by positivity
  have hResidualPositive := allocationCoordinateResidual_pos hSubsetRange allocation
    Prod.fst (mem_divisorSupport.mp
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  have hResidualEq := allocationCoordinateResidual_eq hSubsetRange allocation
    Prod.fst Prod.snd hDivisor hLeftCompatible hRightCompatible
  have hLeft := abs_rescaledAllocationCoordinateTransform_le_residual
    hSubsetRange hSubsetCoprime hW hConstant hEnvelope allocation Prod.fst
      hDivisor hLeftCompatible
  have hRight := abs_rescaledAllocationCoordinateTransform_le_residual
    hSubsetRange hSubsetCoprime hW hConstant hEnvelope allocation Prod.snd
      hDivisor hRightCompatible
  have hTransforms :
      |rescaledAllocationLeftTransform level wModulus subset allocation divisor| *
          |rescaledAllocationRightTransform level wModulus subset allocation divisor| ≤
        (coefficient * (subsetMass * (1 / (Nat.totient residual : ℝ)))) ^ 2 := by
    rw [← rescaledAllocationLeftTransform_eq_coordinate] at hLeft
    rw [← rescaledAllocationRightTransform_eq_coordinate] at hRight
    rw [← hResidualEq] at hRight
    change |rescaledAllocationLeftTransform level wModulus subset allocation divisor| ≤
      coefficient * (subsetMass * (1 / (Nat.totient residual : ℝ))) at hLeft
    change |rescaledAllocationRightTransform level wModulus subset allocation divisor| ≤
      coefficient * (subsetMass * (1 / (Nat.totient residual : ℝ))) at hRight
    have hBoundNonnegative : 0 ≤
        coefficient * (subsetMass * (1 / (Nat.totient residual : ℝ))) :=
      mul_nonneg hCoefficient
        (mul_nonneg hSubsetMass (by positivity))
    calc
      |rescaledAllocationLeftTransform level wModulus subset allocation divisor| *
          |rescaledAllocationRightTransform
            level wModulus subset allocation divisor| ≤
        (coefficient * (subsetMass * (1 / (Nat.totient residual : ℝ)))) *
          (coefficient * (subsetMass * (1 / (Nat.totient residual : ℝ)))) :=
        mul_le_mul hLeft hRight (abs_nonneg _) hBoundNonnegative
      _ = _ := by ring
  have hOverlap := overlap_mul_totient_le_residualTotient
    hSubsetRange pattern index allocation hAllocation hDivisor
      hLeftCompatible hRightCompatible
  have hOverlapNonnegative := allocationOverlapCoefficient_nonnegative
    pattern index allocation
  calc
    |allocationOverlapCoefficient pattern index allocation *
          (Nat.totient divisor : ℝ) *
          (rescaledAllocationLeftTransform level wModulus subset allocation divisor *
            rescaledAllocationRightTransform
              level wModulus subset allocation divisor)| =
      (allocationOverlapCoefficient pattern index allocation *
          (Nat.totient divisor : ℝ)) *
        (|rescaledAllocationLeftTransform
          level wModulus subset allocation divisor| *
        |rescaledAllocationRightTransform
          level wModulus subset allocation divisor|) := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hOverlapNonnegative,
        abs_of_nonneg (Nat.cast_nonneg (Nat.totient divisor))]
    _ ≤ (allocationOverlapCoefficient pattern index allocation *
          (Nat.totient divisor : ℝ)) *
        (coefficient * (subsetMass *
          (1 / (Nat.totient residual : ℝ)))) ^ 2 :=
      mul_le_mul_of_nonneg_left hTransforms
        (mul_nonneg hOverlapNonnegative (Nat.cast_nonneg _))
    _ ≤ (Nat.totient residual : ℝ) *
        (coefficient * (subsetMass *
          (1 / (Nat.totient residual : ℝ)))) ^ 2 :=
      mul_le_mul_of_nonneg_right hOverlap (sq_nonneg _)
    _ = coefficient ^ 2 * subsetMass ^ 2 *
        (1 / (Nat.totient residual : ℝ)) := by
      have hTotient : (Nat.totient residual : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr
          (Nat.ne_of_gt (Nat.totient_pos.mpr hResidualPositive))
      field_simp

theorem allocationQuotientDensitySum_abs_le_residualKernelSum
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    |∑ pair ∈ allocationConditionedPairSupport
          level wModulus subset pattern index allocation,
        divisorPairCoefficient level pair *
          Submission.SieveRescaledPairDensity.rescaledQuotientPairDensity
            pattern index pair| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
          Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
        ∑ divisor ∈ divisorSupport level,
          1 / (Nat.totient (allocationCoordinateResidual
            subset allocation Prod.fst divisor) : ℝ) := by
  rw [allocationQuotientDensitySum_eq_rescaledDiagonal
    hSubsetRange pattern index allocation hAllocation]
  calc
    |allocationOverlapCoefficient pattern index allocation *
        ∑ divisor ∈ divisorSupport level,
          (Nat.totient divisor : ℝ) *
            rescaledAllocationLeftTransform
              level wModulus subset allocation divisor *
            rescaledAllocationRightTransform
              level wModulus subset allocation divisor| =
    |∑ divisor ∈ divisorSupport level,
        allocationOverlapCoefficient pattern index allocation *
          ((Nat.totient divisor : ℝ) *
            rescaledAllocationLeftTransform
              level wModulus subset allocation divisor *
            rescaledAllocationRightTransform
              level wModulus subset allocation divisor)| := by
      rw [Finset.mul_sum]
    _ ≤
      ∑ divisor ∈ divisorSupport level,
        |allocationOverlapCoefficient pattern index allocation *
          (Nat.totient divisor : ℝ) *
          (rescaledAllocationLeftTransform
            level wModulus subset allocation divisor *
          rescaledAllocationRightTransform
            level wModulus subset allocation divisor)| :=
      by
        simpa only [mul_assoc] using
          (Finset.abs_sum_le_sum_abs
            (fun divisor => allocationOverlapCoefficient pattern index allocation *
              (Nat.totient divisor : ℝ) *
              (rescaledAllocationLeftTransform
                level wModulus subset allocation divisor *
              rescaledAllocationRightTransform
                level wModulus subset allocation divisor))
            (divisorSupport level))
    _ ≤ ∑ divisor ∈ divisorSupport level,
        (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
            Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
          (1 / (Nat.totient (allocationCoordinateResidual
            subset allocation Prod.fst divisor) : ℝ)) := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      by_cases hSupported :
          divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus
      · by_cases hLeft :
          AllocationCoordinateCompatible allocation Prod.fst divisor
        · by_cases hRight :
            AllocationCoordinateCompatible allocation Prod.snd divisor
          · exact allocationDiagonalSummand_abs_le_residualKernel
              hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern index
                allocation hAllocation hSupported hLeft hRight
          · have hZero : rescaledAllocationRightTransform
                level wModulus subset allocation divisor = 0 := by
              rw [rescaledAllocationRightTransform_eq_coordinate,
                rescaledAllocationCoordinateTransform,
                allocationCoordinateDivisorTransform_eq_zero_of_incompatible
                  allocation Prod.snd hRight, mul_zero]
            rw [hZero, mul_zero, mul_zero, abs_zero]
            positivity
        · have hZero : rescaledAllocationLeftTransform
              level wModulus subset allocation divisor = 0 := by
            rw [rescaledAllocationLeftTransform_eq_coordinate,
              rescaledAllocationCoordinateTransform,
              allocationCoordinateDivisorTransform_eq_zero_of_incompatible
                allocation Prod.fst hLeft, mul_zero]
          rw [hZero, zero_mul, mul_zero, abs_zero]
          positivity
      · have hZero : rescaledAllocationLeftTransform
            level wModulus subset allocation divisor = 0 := by
          rw [rescaledAllocationLeftTransform_eq_coordinate,
            rescaledAllocationCoordinateTransform,
            allocationCoordinateDivisorTransform_eq_zero_of_not_supported
              allocation Prod.fst hSupported, mul_zero]
        rw [hZero, zero_mul, mul_zero, abs_zero]
        positivity
    _ = _ := by
      rw [Finset.mul_sum]

end Submission.SieveAllocationResidualDiagonal
