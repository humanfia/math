import Submission.SieveAllocationTransformBound

open scoped BigOperators

namespace Submission.SieveAllocationResidualBound

open Finset
open Submission.SieveAllocationTransformBound
open Submission.SieveExpansion
open Submission.SievePairAllocation
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergSmoothMass
open Submission.SieveSignedSubsetExpansion

noncomputable def allocationCoordinateResidual
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) : ℕ :=
  allocationCoordinateBase subset allocation coordinate divisor /
    allocationCoordinatePrimeProduct subset allocation coordinate

lemma allocationCoordinatePrimeProduct_dvd_base
    {subset : Finset ℕ} (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) :
    allocationCoordinatePrimeProduct subset allocation coordinate ∣
      allocationCoordinateBase subset allocation coordinate divisor := by
  exact Nat.dvd_lcm_left _ _

lemma allocationCoordinateBase_eq_product_mul_residual
    {subset : Finset ℕ} (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) :
    allocationCoordinateBase subset allocation coordinate divisor =
      allocationCoordinatePrimeProduct subset allocation coordinate *
        allocationCoordinateResidual subset allocation coordinate divisor := by
  unfold allocationCoordinateResidual
  exact (Nat.mul_div_cancel'
    (allocationCoordinatePrimeProduct_dvd_base allocation coordinate divisor)).symm

lemma allocationCoordinateResidual_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    0 < allocationCoordinateResidual subset allocation coordinate divisor := by
  unfold allocationCoordinateResidual
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hBasePositive := allocationCoordinateBase_pos
    hSubsetRange allocation coordinate hDivisor
  exact Nat.div_pos
    (Nat.le_of_dvd hBasePositive
      (allocationCoordinatePrimeProduct_dvd_base allocation coordinate divisor))
    hProductPositive

lemma allocationCoordinateProduct_coprime_residual
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    (allocationCoordinatePrimeProduct subset allocation coordinate).Coprime
      (allocationCoordinateResidual subset allocation coordinate divisor) := by
  apply Nat.coprime_of_squarefree_mul
  rw [← allocationCoordinateBase_eq_product_mul_residual]
  exact allocationCoordinateBase_squarefree
    hSubsetRange allocation coordinate hDivisor

theorem assignmentSubsetProduct_coprime_residual
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hCompatible : AllocationCoordinateCompatible allocation coordinate divisor) :
    (assignmentSubsetPrimeProduct subset).Coprime
      (allocationCoordinateResidual subset allocation coordinate divisor) := by
  unfold assignmentSubsetPrimeProduct
  rw [Nat.coprime_prod_left_iff]
  intro prime hPrimeMember
  let primeMember : {prime // prime ∈ subset} := ⟨prime, hPrimeMember⟩
  have hPrime := Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange hPrimeMember
  by_cases hCoordinate : coordinate (allocation primeMember) = true
  · have hPrimeProduct :=
      (prime_dvd_allocationCoordinatePrimeProduct_iff
        hSubsetRange allocation coordinate primeMember).mpr hCoordinate
    exact (allocationCoordinateProduct_coprime_residual
      hSubsetRange allocation coordinate hDivisor).of_dvd_left hPrimeProduct
  · apply hPrime.coprime_iff_not_dvd.mpr
    intro hPrimeResidual
    have hPrimeBase : prime ∣
        allocationCoordinateBase subset allocation coordinate divisor := by
      rw [allocationCoordinateBase_eq_product_mul_residual]
      exact dvd_mul_of_dvd_right hPrimeResidual _
    have hBaseDivides :
        allocationCoordinateBase subset allocation coordinate divisor ∣
          allocationCoordinatePrimeProduct subset allocation coordinate * divisor :=
      Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    rcases hPrime.dvd_mul.mp (hPrimeBase.trans hBaseDivides) with
      hPrimeProduct | hPrimeDivisor
    · exact hCoordinate
        ((prime_dvd_allocationCoordinatePrimeProduct_iff
          hSubsetRange allocation coordinate primeMember).mp hPrimeProduct)
    · exact hCoordinate (hCompatible primeMember hPrimeDivisor)

lemma allocationFactors_primeFactors_eq_subset_mul_residual
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    (allocationCoordinateFactors subset allocation coordinate divisor).primeFactors =
      (assignmentSubsetPrimeProduct subset *
        allocationCoordinateResidual subset allocation coordinate divisor).primeFactors := by
  have hProductDvdSubset :=
    allocationCoordinatePrimeProduct_dvd_subsetProduct allocation coordinate
  have hSubsetPositive := assignmentSubsetPrimeProduct_pos hSubsetRange
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hResidualPositive := allocationCoordinateResidual_pos
    hSubsetRange allocation coordinate hDivisor
  unfold allocationCoordinateFactors
  rw [allocationCoordinateBase_eq_product_mul_residual]
  ext prime
  by_cases hPrime : prime.Prime
  · simp only [Nat.mem_primeFactors, hPrime, true_and]
    constructor
    · rintro ⟨hPrimeDivides, hNonzero⟩
      rcases hPrime.dvd_mul.mp hPrimeDivides with hPrimeSubset | hPrimeBase
      · exact ⟨hPrime.dvd_mul.mpr (Or.inl hPrimeSubset),
          Nat.mul_ne_zero hSubsetPositive.ne' hResidualPositive.ne'⟩
      · rcases hPrime.dvd_mul.mp hPrimeBase with hPrimeProduct | hPrimeResidual
        · exact ⟨hPrime.dvd_mul.mpr
            (Or.inl (hPrimeProduct.trans hProductDvdSubset)),
          Nat.mul_ne_zero hSubsetPositive.ne' hResidualPositive.ne'⟩
        · exact ⟨hPrime.dvd_mul.mpr (Or.inr hPrimeResidual),
          Nat.mul_ne_zero hSubsetPositive.ne' hResidualPositive.ne'⟩
    · rintro ⟨hPrimeDivides, hNonzero⟩
      rcases hPrime.dvd_mul.mp hPrimeDivides with hPrimeSubset | hPrimeResidual
      · exact ⟨hPrime.dvd_mul.mpr (Or.inl hPrimeSubset),
          Nat.mul_ne_zero hSubsetPositive.ne'
            (Nat.mul_pos hProductPositive hResidualPositive).ne'⟩
      · exact ⟨hPrime.dvd_mul.mpr
            (Or.inr (hPrime.dvd_mul.mpr (Or.inr hPrimeResidual))),
          Nat.mul_ne_zero hSubsetPositive.ne'
            (Nat.mul_pos hProductPositive hResidualPositive).ne'⟩
  · simp [Nat.mem_primeFactors, hPrime]

theorem allocationCoordinateScale_eq_subsetMass_div_totientResidual
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hCompatible : AllocationCoordinateCompatible allocation coordinate divisor) :
    ((allocationCoordinatePrimeProduct subset allocation coordinate : ℕ) : ℝ) /
          allocationCoordinateBase subset allocation coordinate divisor *
        factoredReciprocalMass
          (allocationCoordinateFactors
            subset allocation coordinate divisor).primeFactors =
      ((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
          Nat.totient (assignmentSubsetPrimeProduct subset) *
        (1 / (Nat.totient
          (allocationCoordinateResidual
            subset allocation coordinate divisor) : ℝ)) := by
  let product := allocationCoordinatePrimeProduct subset allocation coordinate
  let subsetProduct := assignmentSubsetPrimeProduct subset
  let base := allocationCoordinateBase subset allocation coordinate divisor
  let residual := allocationCoordinateResidual subset allocation coordinate divisor
  have hDivisorPositive : 0 < divisor :=
    (mem_divisorSupport.mp
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hSubsetPositive := assignmentSubsetPrimeProduct_pos hSubsetRange
  have hBasePositive := allocationCoordinateBase_pos
    hSubsetRange allocation coordinate hDivisorPositive
  have hResidualPositive := allocationCoordinateResidual_pos
    hSubsetRange allocation coordinate hDivisorPositive
  have hBaseEq : base = product * residual :=
    allocationCoordinateBase_eq_product_mul_residual allocation coordinate divisor
  have hCoprime := assignmentSubsetProduct_coprime_residual
    hSubsetRange allocation coordinate hDivisor hCompatible
  rw [allocationFactors_primeFactors_eq_subset_mul_residual
    hSubsetRange allocation coordinate hDivisorPositive,
    factoredReciprocalMass_primeFactors (Nat.mul_pos hSubsetPositive hResidualPositive),
    Nat.totient_mul hCoprime]
  rw [allocationCoordinateBase_eq_product_mul_residual]
  push_cast
  have hProductReal : (product : ℝ) ≠ 0 := by positivity
  have hResidualReal : (residual : ℝ) ≠ 0 := by positivity
  have hTotientSubset : (Nat.totient subsetProduct : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hSubsetPositive))
  have hTotientResidual : (Nat.totient residual : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hResidualPositive))
  field_simp

theorem abs_rescaledAllocationCoordinateTransform_le_residual
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      Submission.SieveSelbergTransformEnvelope.fixedModulusTransformErrorEnvelope
        wModulus bound ≤ constant)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hCompatible : AllocationCoordinateCompatible allocation coordinate divisor) :
    |rescaledAllocationCoordinateTransform
        level wModulus subset allocation coordinate divisor| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) *
        (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
          Nat.totient (assignmentSubsetPrimeProduct subset) *
        (1 / (Nat.totient
          (allocationCoordinateResidual
            subset allocation coordinate divisor) : ℝ))) := by
  have hBase := abs_rescaledAllocationCoordinateTransform_le
    hSubsetRange hSubsetCoprime hW hConstant hEnvelope allocation coordinate
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1
  calc
    |rescaledAllocationCoordinateTransform
        level wModulus subset allocation coordinate divisor| ≤
      ((allocationCoordinatePrimeProduct subset allocation coordinate : ℕ) : ℝ) /
          allocationCoordinateBase subset allocation coordinate divisor *
        ((constant + (wModulus : ℝ) / Nat.totient wModulus) *
          factoredReciprocalMass
            (allocationCoordinateFactors
              subset allocation coordinate divisor).primeFactors) := hBase
    _ = (constant + (wModulus : ℝ) / Nat.totient wModulus) *
        ((((allocationCoordinatePrimeProduct subset allocation coordinate : ℕ) : ℝ) /
          allocationCoordinateBase subset allocation coordinate divisor) *
          factoredReciprocalMass
            (allocationCoordinateFactors
              subset allocation coordinate divisor).primeFactors) := by ring
    _ = _ := by
      rw [allocationCoordinateScale_eq_subsetMass_div_totientResidual
        hSubsetRange allocation coordinate hDivisor hCompatible]

end Submission.SieveAllocationResidualBound
