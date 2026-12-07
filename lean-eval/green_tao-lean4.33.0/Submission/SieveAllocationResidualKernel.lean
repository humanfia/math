import Submission.SieveAllocationResidualDiagonal
import Submission.SieveSelbergEulerModel

open scoped BigOperators

namespace Submission.SieveAllocationResidualKernel

open Finset
open Submission.SieveAllocationDiagonal
open Submission.SieveAllocationResidualBound
open Submission.SieveAllocationResidualDiagonal
open Submission.SieveAllocationTransformBound
open Submission.SieveExpansion
open Submission.SievePairAllocation
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

noncomputable def allocationCompatibleDivisorSupport
    (level _forms wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) : Finset ℕ := by
  classical
  exact (divisorSupport level).filter fun divisor =>
    divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus ∧
      AllocationCoordinateCompatible allocation Prod.fst divisor ∧
      AllocationCoordinateCompatible allocation Prod.snd divisor

lemma mem_allocationCompatibleDivisorSupport
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    {allocation : PatternPairAllocation subset} {divisor : ℕ} :
    divisor ∈ allocationCompatibleDivisorSupport
        level forms wModulus subset allocation ↔
      divisor ∈ divisorSupport level ∧
      divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus ∧
      AllocationCoordinateCompatible allocation Prod.fst divisor ∧
      AllocationCoordinateCompatible allocation Prod.snd divisor := by
  simp [allocationCompatibleDivisorSupport]

noncomputable def allocationResidualPair
    {subset : Finset ℕ} (allocation : PatternPairAllocation subset)
    (divisor : ℕ) : ℕ × ℕ :=
  (divisor / allocationCoordinateResidual subset allocation Prod.fst divisor,
    allocationCoordinateResidual subset allocation Prod.fst divisor)

lemma allocationResidualPair_injective
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) :
    Set.InjOn (allocationResidualPair allocation)
      (allocationCompatibleDivisorSupport
        level forms wModulus subset allocation : Set ℕ) := by
  intro first hFirst second hSecond hEqual
  have hFirstResidualDvd := allocationCoordinateResidual_dvd_divisor
    hSubsetRange allocation Prod.fst first
  have hSecondResidualDvd := allocationCoordinateResidual_dvd_divisor
    hSubsetRange allocation Prod.fst second
  have hFirstProduct := Nat.div_mul_cancel hFirstResidualDvd
  have hSecondProduct := Nat.div_mul_cancel hSecondResidualDvd
  have hComponents := Prod.ext_iff.mp hEqual
  change first / allocationCoordinateResidual subset allocation Prod.fst first =
      second / allocationCoordinateResidual subset allocation Prod.fst second ∧
    allocationCoordinateResidual subset allocation Prod.fst first =
      allocationCoordinateResidual subset allocation Prod.fst second at hComponents
  calc
    first = first /
        allocationCoordinateResidual subset allocation Prod.fst first *
          allocationCoordinateResidual subset allocation Prod.fst first :=
      hFirstProduct.symm
    _ = second /
        allocationCoordinateResidual subset allocation Prod.fst second *
          allocationCoordinateResidual subset allocation Prod.fst second := by
      rw [hComponents.1, hComponents.2]
    _ = second := hSecondProduct

lemma allocationResidualPair_mem_product
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) {divisor : ℕ}
    (hDivisor : divisor ∈ allocationCompatibleDivisorSupport
      level forms wModulus subset allocation) :
    allocationResidualPair allocation divisor ∈
      (assignmentSubsetPrimeProduct subset).divisors ×ˢ
        wCoprimeSquarefreeDivisorSupport level
          (wModulus * assignmentSubsetPrimeProduct subset) := by
  have hData := mem_allocationCompatibleDivisorSupport.mp hDivisor
  let residual := allocationCoordinateResidual subset allocation Prod.fst divisor
  let inside := divisor / residual
  have hDivisorPositive : 0 < divisor := (mem_divisorSupport.mp hData.1).1
  have hResidualPositive := allocationCoordinateResidual_pos
    hSubsetRange allocation Prod.fst hDivisorPositive
  have hResidualDvd := allocationCoordinateResidual_dvd_divisor
    hSubsetRange allocation Prod.fst divisor
  have hDivisorProduct := divisor_dvd_allocationCoordinateProduct_mul_residual
    allocation Prod.fst divisor
  have hInsideDvdProduct : inside ∣
      allocationCoordinatePrimeProduct subset allocation Prod.fst := by
    have hResidualInside : residual * inside = divisor := by
      simpa [inside, Nat.mul_comm] using Nat.div_mul_cancel hResidualDvd
    have hScaled : residual * inside ∣ residual *
        allocationCoordinatePrimeProduct subset allocation Prod.fst := by
      rw [hResidualInside]
      simpa [Nat.mul_comm] using hDivisorProduct
    exact Nat.dvd_of_mul_dvd_mul_left hResidualPositive hScaled
  have hInsideDvdSubset : inside ∣ assignmentSubsetPrimeProduct subset :=
    hInsideDvdProduct.trans
      (allocationCoordinatePrimeProduct_dvd_subsetProduct allocation Prod.fst)
  have hSubsetPositive := assignmentSubsetPrimeProduct_pos hSubsetRange
  apply Finset.mem_product.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨hInsideDvdSubset, hSubsetPositive.ne'⟩, ?_⟩
  apply mem_wCoprimeSquarefreeDivisorSupport.mpr
  refine ⟨mem_divisorSupport.mpr ⟨hResidualPositive, ?_⟩, ?_, ?_⟩
  · exact (Nat.le_of_dvd hDivisorPositive hResidualDvd).trans
      (mem_divisorSupport.mp hData.1).2
  · exact Squarefree.squarefree_of_dvd hResidualDvd
      (mem_wCoprimeSquarefreeDivisorSupport.mp hData.2.1).2.1
  · rw [Nat.coprime_mul_iff_left]
    exact ⟨
      (mem_wCoprimeSquarefreeDivisorSupport.mp hData.2.1).2.2.of_dvd_right
        hResidualDvd,
      assignmentSubsetProduct_coprime_residual
        hSubsetRange allocation Prod.fst hData.2.1 hData.2.2.1⟩

lemma assignmentSubsetPrimeProduct_primeFactors
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    (assignmentSubsetPrimeProduct subset).primeFactors = subset := by
  have hPrime : ∀ prime ∈ subset, prime.Prime :=
    fun prime hPrime =>
      Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
        hSubsetRange hPrime
  unfold assignmentSubsetPrimeProduct
  rw [Nat.primeFactors_prod hPrime]

lemma card_assignmentSubsetPrimeProduct_divisors
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    (assignmentSubsetPrimeProduct subset).divisors.card = 2 ^ subset.card := by
  have hPositive := assignmentSubsetPrimeProduct_pos hSubsetRange
  have hSquarefree := assignmentSubsetPrimeProduct_squarefree hSubsetRange
  rw [Nat.card_divisors hPositive.ne', assignmentSubsetPrimeProduct_primeFactors
    hSubsetRange]
  calc
    (∏ prime ∈ subset,
        ((assignmentSubsetPrimeProduct subset).factorization prime + 1)) =
      ∏ prime ∈ subset, 2 := by
        apply Finset.prod_congr rfl
        intro prime hPrime
        have hFactorization := Nat.factorization_eq_one_of_squarefree hSquarefree
          (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
            hSubsetRange hPrime) (by
              unfold assignmentSubsetPrimeProduct
              exact Finset.dvd_prod_of_mem id hPrime)
        rw [hFactorization]
    _ = 2 ^ subset.card := Finset.prod_const 2

theorem allocationResidualKernelSum_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) :
    (∑ divisor ∈ allocationCompatibleDivisorSupport
          level forms wModulus subset allocation,
        1 / (Nat.totient (allocationCoordinateResidual
          subset allocation Prod.fst divisor) : ℝ)) ≤
      (2 : ℝ) ^ subset.card *
        coprimeSquarefreeTotientReciprocalSum level
          (wModulus * assignmentSubsetPrimeProduct subset) := by
  let source := allocationCompatibleDivisorSupport
    level forms wModulus subset allocation
  let target := (assignmentSubsetPrimeProduct subset).divisors ×ˢ
    wCoprimeSquarefreeDivisorSupport level
      (wModulus * assignmentSubsetPrimeProduct subset)
  let pairWeight : ℕ × ℕ → ℝ := fun pair => 1 / (Nat.totient pair.2 : ℝ)
  let map := allocationResidualPair allocation
  have hInjective : Set.InjOn map (source : Set ℕ) :=
    allocationResidualPair_injective hSubsetRange allocation
  have hImageSubset : source.image map ⊆ target := by
    intro pair hPair
    obtain ⟨divisor, hDivisor, rfl⟩ := Finset.mem_image.mp hPair
    exact allocationResidualPair_mem_product hSubsetRange allocation hDivisor
  calc
    (∑ divisor ∈ source,
        1 / (Nat.totient (allocationCoordinateResidual
          subset allocation Prod.fst divisor) : ℝ)) =
      ∑ pair ∈ source.image map, pairWeight pair := by
        rw [Finset.sum_image hInjective]
        rfl
    _ ≤ ∑ pair ∈ target, pairWeight pair := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hImageSubset
      intro pair hPair hNotImage
      unfold pairWeight
      positivity
    _ = ((assignmentSubsetPrimeProduct subset).divisors.card : ℝ) *
        coprimeSquarefreeTotientReciprocalSum level
          (wModulus * assignmentSubsetPrimeProduct subset) := by
      unfold target pairWeight coprimeSquarefreeTotientReciprocalSum
      rw [Finset.sum_product]
      simp [Finset.sum_const]
    _ = _ := by
      rw [card_assignmentSubsetPrimeProduct_divisors hSubsetRange]
      norm_cast

theorem allocationQuotientDensitySum_abs_le_compatibleKernel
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
        ∑ divisor ∈ allocationCompatibleDivisorSupport
          level forms wModulus subset allocation,
          1 / (Nat.totient (allocationCoordinateResidual
            subset allocation Prod.fst divisor) : ℝ) := by
  rw [allocationQuotientDensitySum_eq_rescaledDiagonal
    hSubsetRange pattern index allocation hAllocation]
  let support := allocationCompatibleDivisorSupport
    level forms wModulus subset allocation
  have hRestriction :
      (∑ divisor ∈ divisorSupport level,
        (Nat.totient divisor : ℝ) *
          rescaledAllocationLeftTransform level wModulus subset allocation divisor *
          rescaledAllocationRightTransform level wModulus subset allocation divisor) =
      ∑ divisor ∈ support,
        (Nat.totient divisor : ℝ) *
          rescaledAllocationLeftTransform level wModulus subset allocation divisor *
          rescaledAllocationRightTransform level wModulus subset allocation divisor := by
    unfold support allocationCompatibleDivisorSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro divisor hDivisor
    by_cases hSupported : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus
    · by_cases hLeft : AllocationCoordinateCompatible allocation Prod.fst divisor
      · by_cases hRight : AllocationCoordinateCompatible allocation Prod.snd divisor
        · simp [hSupported, hLeft, hRight]
        · have hZero : rescaledAllocationRightTransform
              level wModulus subset allocation divisor = 0 := by
            rw [rescaledAllocationRightTransform_eq_coordinate,
              rescaledAllocationCoordinateTransform,
              allocationCoordinateDivisorTransform_eq_zero_of_incompatible
                allocation Prod.snd hRight, mul_zero]
          simp [hSupported, hLeft, hRight, hZero]
      · have hZero : rescaledAllocationLeftTransform
            level wModulus subset allocation divisor = 0 := by
          rw [rescaledAllocationLeftTransform_eq_coordinate,
            rescaledAllocationCoordinateTransform,
            allocationCoordinateDivisorTransform_eq_zero_of_incompatible
              allocation Prod.fst hLeft, mul_zero]
        simp [hSupported, hLeft, hZero]
    · have hZero : rescaledAllocationLeftTransform
          level wModulus subset allocation divisor = 0 := by
        rw [rescaledAllocationLeftTransform_eq_coordinate,
          rescaledAllocationCoordinateTransform,
          allocationCoordinateDivisorTransform_eq_zero_of_not_supported
            allocation Prod.fst hSupported, mul_zero]
      simp [hSupported, hZero]
  rw [hRestriction]
  calc
    |allocationOverlapCoefficient pattern index allocation *
        ∑ divisor ∈ support,
          (Nat.totient divisor : ℝ) *
            rescaledAllocationLeftTransform level wModulus subset allocation divisor *
            rescaledAllocationRightTransform level wModulus subset allocation divisor| =
      |∑ divisor ∈ support,
        allocationOverlapCoefficient pattern index allocation *
          ((Nat.totient divisor : ℝ) *
            rescaledAllocationLeftTransform level wModulus subset allocation divisor *
            rescaledAllocationRightTransform level wModulus subset allocation divisor)| := by
      rw [Finset.mul_sum]
    _ ≤ ∑ divisor ∈ support,
        |allocationOverlapCoefficient pattern index allocation *
          (Nat.totient divisor : ℝ) *
          (rescaledAllocationLeftTransform level wModulus subset allocation divisor *
            rescaledAllocationRightTransform level wModulus subset allocation divisor)| := by
      simpa only [mul_assoc] using
        (Finset.abs_sum_le_sum_abs
          (fun divisor => allocationOverlapCoefficient pattern index allocation *
            (Nat.totient divisor : ℝ) *
            (rescaledAllocationLeftTransform level wModulus subset allocation divisor *
              rescaledAllocationRightTransform level wModulus subset allocation divisor)) support)
    _ ≤ ∑ divisor ∈ support,
        (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
            Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
          (1 / (Nat.totient (allocationCoordinateResidual
            subset allocation Prod.fst divisor) : ℝ)) := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      have hData := mem_allocationCompatibleDivisorSupport.mp hDivisor
      exact allocationDiagonalSummand_abs_le_residualKernel hSubsetRange
        hSubsetCoprime hW hConstant hEnvelope pattern index allocation hAllocation
          hData.2.1 hData.2.2.1 hData.2.2.2
    _ = _ := by rw [Finset.mul_sum]

theorem allocationQuotientDensitySum_abs_le_eulerKernel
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
        ((2 : ℝ) ^ subset.card *
          coprimeSquarefreeTotientReciprocalSum level
            (wModulus * assignmentSubsetPrimeProduct subset)) := by
  refine (allocationQuotientDensitySum_abs_le_compatibleKernel hSubsetRange
    hSubsetCoprime hW hConstant hEnvelope pattern index allocation hAllocation).trans ?_
  apply mul_le_mul_of_nonneg_left
  · exact allocationResidualKernelSum_le hSubsetRange allocation
  · positivity

end Submission.SieveAllocationResidualKernel
