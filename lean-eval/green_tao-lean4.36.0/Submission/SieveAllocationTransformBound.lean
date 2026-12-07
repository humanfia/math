import Submission.SieveAllocationDiagonal
import Submission.SieveSelbergUniformArbitraryModulus

noncomputable section

open scoped BigOperators

namespace Submission.SieveAllocationTransformBound

open Finset
open Submission.SieveAllocationBilinear
open Submission.SieveAllocationDiagonal
open Submission.SieveAllocationPrimeProducts
open Submission.SieveExpansion
open Submission.SievePairAllocation
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSupport
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergUniformArbitraryModulus
open Submission.SieveSignedSubsetExpansion

abbrev AllocationCoordinate := Bool × Bool → Bool

noncomputable def allocationCoordinatePrimeSupport
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) : Finset {prime // prime ∈ subset} := by
  classical
  exact Finset.univ.filter fun prime => coordinate (allocation prime) = true

noncomputable def allocationCoordinatePrimeProduct
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) : ℕ :=
  ((allocationCoordinatePrimeSupport subset allocation coordinate).image
    (fun prime : {prime // prime ∈ subset} => (prime : ℕ))).prod id

noncomputable def allocationCoordinateDivisorSupport
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) : Finset ℕ := by
  classical
  exact (wCoprimeSquarefreeDivisorSupport level wModulus).filter fun divisor =>
    ∀ prime : {prime // prime ∈ subset},
      ((prime : ℕ) ∣ divisor ↔ coordinate (allocation prime) = true)

noncomputable def allocationCoordinateDivisorTransform
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) : ℝ :=
  divisorTransform
    (allocationCoordinateDivisorSupport
      level wModulus subset allocation coordinate)
    (sieveCoefficient level) divisor

noncomputable def rescaledAllocationCoordinateTransform
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) : ℝ :=
  (allocationCoordinatePrimeProduct subset allocation coordinate : ℕ) *
    allocationCoordinateDivisorTransform
      level wModulus subset allocation coordinate divisor

noncomputable def assignmentSubsetPrimeProduct (subset : Finset ℕ) : ℕ :=
  ∏ prime ∈ subset, prime

def AllocationCoordinateCompatible
    {subset : Finset ℕ} (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) : Prop :=
  ∀ prime : {prime // prime ∈ subset},
    (prime : ℕ) ∣ divisor → coordinate (allocation prime) = true

lemma allocationCoordinatePrimeProduct_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate) :
    0 < allocationCoordinatePrimeProduct subset allocation coordinate := by
  unfold allocationCoordinatePrimeProduct
  apply Finset.prod_pos
  intro prime hPrime
  obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
  exact (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange primeMember.property).pos

lemma assignmentSubsetPrimeProduct_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    0 < assignmentSubsetPrimeProduct subset := by
  unfold assignmentSubsetPrimeProduct
  apply Finset.prod_pos
  intro prime hPrime
  exact (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange hPrime).pos

lemma assignmentSubsetPrimeProduct_squarefree
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    Squarefree (assignmentSubsetPrimeProduct subset) := by
  unfold assignmentSubsetPrimeProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro first hFirst second hSecond hNe
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes
      (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
        hSubsetRange hFirst)
      (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
        hSubsetRange hSecond)).mpr hNe
  · intro prime hPrime
    exact (Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange hPrime).squarefree

lemma assignmentSubsetPrimeProduct_coprime
    {wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime) :
    wModulus.Coprime (assignmentSubsetPrimeProduct subset) := by
  unfold assignmentSubsetPrimeProduct
  rw [Nat.coprime_prod_right_iff]
  intro prime hPrime
  exact hSubsetCoprime prime hPrime

lemma allocationCoordinatePrimeProduct_dvd_subsetProduct
    {subset : Finset ℕ} (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) :
    allocationCoordinatePrimeProduct subset allocation coordinate ∣
      assignmentSubsetPrimeProduct subset := by
  unfold allocationCoordinatePrimeProduct assignmentSubsetPrimeProduct
  apply Finset.prod_dvd_prod_of_subset
  intro prime hPrime
  obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
  exact primeMember.property

lemma allocationCoordinatePrimeProduct_squarefree
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate) :
    Squarefree (allocationCoordinatePrimeProduct subset allocation coordinate) := by
  exact Squarefree.squarefree_of_dvd
    (allocationCoordinatePrimeProduct_dvd_subsetProduct allocation coordinate)
    (assignmentSubsetPrimeProduct_squarefree hSubsetRange)

lemma allocationCoordinatePrimeProduct_primeFactors
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate) :
    (allocationCoordinatePrimeProduct subset allocation coordinate).primeFactors =
      (allocationCoordinatePrimeSupport subset allocation coordinate).image
        (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) := by
  let support := allocationCoordinatePrimeSupport subset allocation coordinate
  have hPrime : ∀ prime ∈ support.image
      (fun prime : {prime // prime ∈ subset} => (prime : ℕ)),
      Nat.Prime prime := by
    intro prime hPrime
    obtain ⟨source, hSource, rfl⟩ := Finset.mem_image.mp hPrime
    exact Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange source.property
  unfold allocationCoordinatePrimeProduct
  change (∏ prime ∈ support.image
      (fun prime : {prime // prime ∈ subset} => (prime : ℕ)), prime).primeFactors =
    support.image (fun prime : {prime // prime ∈ subset} => (prime : ℕ))
  rw [Nat.primeFactors_prod hPrime]

lemma prime_dvd_allocationCoordinatePrimeProduct_iff
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    (prime : {prime // prime ∈ subset}) :
    (prime : ℕ) ∣ allocationCoordinatePrimeProduct subset allocation coordinate ↔
      coordinate (allocation prime) = true := by
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hPrime := Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange prime.property
  constructor
  · intro hDivides
    have hMember : (prime : ℕ) ∈
        (allocationCoordinatePrimeProduct subset allocation coordinate).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hPrime, hDivides, hProductPositive.ne'⟩
    rw [allocationCoordinatePrimeProduct_primeFactors hSubsetRange] at hMember
    simpa [allocationCoordinatePrimeSupport] using hMember
  · intro hCoordinate
    have hMember : (prime : ℕ) ∈
        (allocationCoordinatePrimeSupport subset allocation coordinate).image
          (fun member : {prime // prime ∈ subset} => (member : ℕ)) := by
      simp [allocationCoordinatePrimeSupport, hCoordinate]
    rw [← allocationCoordinatePrimeProduct_primeFactors hSubsetRange] at hMember
    exact (Nat.mem_primeFactors.mp hMember).2.1

lemma allocationCoordinatePrimeProduct_dvd_supported
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {value : ℕ}
    (hValue : value ∈ allocationCoordinateDivisorSupport
      level wModulus subset allocation coordinate) :
    allocationCoordinatePrimeProduct subset allocation coordinate ∣ value := by
  have hValueData := Finset.mem_filter.mp hValue
  have hSupport := mem_wCoprimeSquarefreeDivisorSupport.mp hValueData.1
  have hValuePositive : 0 < value := (mem_divisorSupport.mp hSupport.1).1
  have hImageSubset :
      (allocationCoordinatePrimeSupport subset allocation coordinate).image
          (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) ⊆
        value.primeFactors := by
    intro prime hPrime
    obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
    have hSelected := (Finset.mem_filter.mp hPrimeMember).2
    rw [Nat.mem_primeFactors]
    exact ⟨Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange primeMember.property,
      (hValueData.2 primeMember).mpr hSelected, hValuePositive.ne'⟩
  unfold allocationCoordinatePrimeProduct
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hImageSubset).trans
    (Nat.prod_primeFactors_dvd _)

theorem allocationCoordinateDivisorTransform_eq_zero_of_not_supported
    {level wModulus : ℕ} {subset : Finset ℕ}
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∉ wCoprimeSquarefreeDivisorSupport level wModulus) :
    allocationCoordinateDivisorTransform
      level wModulus subset allocation coordinate divisor = 0 := by
  classical
  unfold allocationCoordinateDivisorTransform divisorTransform
  apply Finset.sum_eq_zero
  intro value hValue
  rw [if_neg]
  intro hDivides
  apply hDivisor
  have hValueData := Finset.mem_filter.mp hValue
  have hSupport := mem_wCoprimeSquarefreeDivisorSupport.mp hValueData.1
  exact mem_wCoprimeSquarefreeDivisorSupport.mpr ⟨
    mem_divisorSupport.mpr ⟨
      Nat.pos_of_dvd_of_pos hDivides (mem_divisorSupport.mp hSupport.1).1,
      (Nat.le_of_dvd (mem_divisorSupport.mp hSupport.1).1 hDivides).trans
        (mem_divisorSupport.mp hSupport.1).2⟩,
    Squarefree.squarefree_of_dvd hDivides hSupport.2.1,
    hSupport.2.2.of_dvd_right hDivides⟩

theorem allocationCoordinateDivisorTransform_eq_zero_of_incompatible
    {level wModulus : ℕ} {subset : Finset ℕ}
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hIncompatible :
      ¬AllocationCoordinateCompatible allocation coordinate divisor) :
    allocationCoordinateDivisorTransform
      level wModulus subset allocation coordinate divisor = 0 := by
  classical
  unfold AllocationCoordinateCompatible at hIncompatible
  push Not at hIncompatible
  obtain ⟨prime, hPrimeDivisor, hPrimeCoordinate⟩ := hIncompatible
  unfold allocationCoordinateDivisorTransform divisorTransform
  apply Finset.sum_eq_zero
  intro value hValue
  rw [if_neg]
  intro hDivisorValue
  have hValueData := Finset.mem_filter.mp hValue
  exact hPrimeCoordinate
    ((hValueData.2 prime).mp (hPrimeDivisor.trans hDivisorValue))

noncomputable def allocationCoordinateBase
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) : ℕ :=
  (allocationCoordinatePrimeProduct subset allocation coordinate).lcm divisor

noncomputable def allocationCoordinateFactors
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset)
    (coordinate : AllocationCoordinate) (divisor : ℕ) : ℕ :=
  assignmentSubsetPrimeProduct subset *
    allocationCoordinateBase subset allocation coordinate divisor

lemma allocationCoordinateBase_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    0 < allocationCoordinateBase subset allocation coordinate divisor := by
  unfold allocationCoordinateBase
  exact Nat.lcm_pos
    (allocationCoordinatePrimeProduct_pos hSubsetRange allocation coordinate)
    hDivisor

lemma allocationCoordinateBase_squarefree
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    Squarefree (allocationCoordinateBase subset allocation coordinate divisor) := by
  let product := allocationCoordinatePrimeProduct subset allocation coordinate
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hDivisorData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  have hDivisorPositive : 0 < divisor := (mem_divisorSupport.mp hDivisorData.1).1
  have hProductSquarefree := allocationCoordinatePrimeProduct_squarefree
    hSubsetRange allocation coordinate
  unfold allocationCoordinateBase
  rw [Nat.squarefree_iff_factorization_le_one
    (Nat.lcm_pos hProductPositive hDivisorPositive).ne']
  intro prime
  rw [Nat.factorization_lcm hProductPositive.ne' hDivisorPositive.ne']
  exact sup_le
    ((Nat.squarefree_iff_factorization_le_one hProductPositive.ne').mp
      hProductSquarefree prime)
    ((Nat.squarefree_iff_factorization_le_one hDivisorPositive.ne').mp
      hDivisorData.2.1 prime)

lemma allocationCoordinateBase_coprime
    {level wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    wModulus.Coprime
      (allocationCoordinateBase subset allocation coordinate divisor) := by
  have hSubsetProduct := assignmentSubsetPrimeProduct_coprime hSubsetCoprime
  have hCoordinateProduct : wModulus.Coprime
      (allocationCoordinatePrimeProduct subset allocation coordinate) :=
    hSubsetProduct.of_dvd_right
      (allocationCoordinatePrimeProduct_dvd_subsetProduct allocation coordinate)
  have hDivisorCoprime :=
    (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).2.2
  apply Nat.Coprime.of_dvd_right
    (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  exact hCoordinateProduct.mul_right hDivisorCoprime

lemma allocationCoordinateFactors_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    0 < allocationCoordinateFactors subset allocation coordinate divisor := by
  unfold allocationCoordinateFactors
  exact Nat.mul_pos (assignmentSubsetPrimeProduct_pos hSubsetRange)
    (allocationCoordinateBase_pos hSubsetRange allocation coordinate hDivisor)

lemma allocationCoordinateFactors_coprime
    {level wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    wModulus.Coprime
      (allocationCoordinateFactors subset allocation coordinate divisor) := by
  unfold allocationCoordinateFactors
  exact (assignmentSubsetPrimeProduct_coprime hSubsetCoprime).mul_right
    (allocationCoordinateBase_coprime hSubsetCoprime
      allocation coordinate hDivisor)

theorem allocationCoordinateDivisorTransform_eq_cofactorSum
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hCompatible : AllocationCoordinateCompatible allocation coordinate divisor) :
    allocationCoordinateDivisorTransform
        level wModulus subset allocation coordinate divisor =
      ∑ cofactor ∈ selbergCofactorSupport level
          (wModulus * assignmentSubsetPrimeProduct subset)
          (allocationCoordinateBase subset allocation coordinate divisor),
        sieveCoefficient level
            (allocationCoordinateBase subset allocation coordinate divisor * cofactor) /
          (allocationCoordinateBase subset allocation coordinate divisor * cofactor) := by
  classical
  let product := allocationCoordinatePrimeProduct subset allocation coordinate
  let subsetProduct := assignmentSubsetPrimeProduct subset
  let base := allocationCoordinateBase subset allocation coordinate divisor
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hSubsetProductPositive := assignmentSubsetPrimeProduct_pos hSubsetRange
  have hDivisorData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  have hDivisorPositive : 0 < divisor := (mem_divisorSupport.mp hDivisorData.1).1
  have hBasePositive : 0 < base :=
    allocationCoordinateBase_pos hSubsetRange allocation coordinate hDivisorPositive
  have hBaseSquarefree : Squarefree base :=
    allocationCoordinateBase_squarefree hSubsetRange allocation coordinate hDivisor
  have hBaseCoprimeW : wModulus.Coprime base :=
    allocationCoordinateBase_coprime hSubsetCoprime allocation coordinate hDivisor
  have hSubsetProductCoprimeW := assignmentSubsetPrimeProduct_coprime hSubsetCoprime
  rw [allocationCoordinateDivisorTransform, divisorTransform, ← Finset.sum_filter]
  apply Finset.sum_bij (fun value _ => value / base)
  · intro value hValue
    rw [Finset.mem_filter] at hValue
    have hCoordinateData := Finset.mem_filter.mp hValue.1
    have hValueData := mem_wCoprimeSquarefreeDivisorSupport.mp hCoordinateData.1
    have hValuePositive : 0 < value := (mem_divisorSupport.mp hValueData.1).1
    have hProductDivides := allocationCoordinatePrimeProduct_dvd_supported
      hSubsetRange allocation coordinate hValue.1
    have hBaseDivides : base ∣ value := by
      exact Nat.lcm_dvd hProductDivides hValue.2
    have hBaseProduct : base * (value / base) = value :=
      Nat.mul_div_cancel' hBaseDivides
    have hCofactorPositive : 0 < value / base :=
      Nat.div_pos (Nat.le_of_dvd hValuePositive hBaseDivides) hBasePositive
    apply mem_selbergCofactorSupport.mpr
    refine ⟨mem_divisorSupport.mpr ⟨hCofactorPositive, ?_⟩, ?_, ?_⟩
    · change value / base ≤ level / base
      rw [Nat.le_div_iff_mul_le hBasePositive, Nat.mul_comm, hBaseProduct]
      exact (mem_divisorSupport.mp hValueData.1).2
    · change Squarefree (base * (value / base))
      rw [hBaseProduct]
      exact hValueData.2.1
    · rw [Nat.coprime_mul_iff_left]
      refine ⟨hValueData.2.2.of_dvd_right
        (Nat.div_dvd_of_dvd hBaseDivides), ?_⟩
      unfold assignmentSubsetPrimeProduct
      rw [Nat.coprime_prod_left_iff]
      intro prime hPrimeMember
      let primeMember : {prime // prime ∈ subset} := ⟨prime, hPrimeMember⟩
      have hPrime := Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
        hSubsetRange hPrimeMember
      by_cases hCoordinate : coordinate (allocation primeMember) = true
      · have hPrimeProduct : prime ∣ product := by
          exact (prime_dvd_allocationCoordinatePrimeProduct_iff
            hSubsetRange allocation coordinate primeMember).mpr hCoordinate
        have hPrimeBase : prime ∣ base :=
          hPrimeProduct.trans (Nat.dvd_lcm_left product divisor)
        have hBaseCoprimeCofactor : base.Coprime (value / base) := by
          apply Nat.coprime_of_squarefree_mul
          simpa [Nat.mul_div_cancel' hBaseDivides] using hValueData.2.1
        exact hBaseCoprimeCofactor.of_dvd_left hPrimeBase
      · apply hPrime.coprime_iff_not_dvd.mpr
        intro hPrimeCofactor
        apply hCoordinate
        exact (hCoordinateData.2 primeMember).mp
          (hPrimeCofactor.trans (Nat.div_dvd_of_dvd hBaseDivides))
  · intro left hLeft right hRight hEqual
    rw [Finset.mem_filter] at hLeft hRight
    have hLeftProduct := allocationCoordinatePrimeProduct_dvd_supported
      hSubsetRange allocation coordinate hLeft.1
    have hRightProduct := allocationCoordinatePrimeProduct_dvd_supported
      hSubsetRange allocation coordinate hRight.1
    have hLeftBase : base ∣ left := Nat.lcm_dvd hLeftProduct hLeft.2
    have hRightBase : base ∣ right := Nat.lcm_dvd hRightProduct hRight.2
    calc
      left = base * (left / base) := (Nat.mul_div_cancel' hLeftBase).symm
      _ = base * (right / base) := by rw [hEqual]
      _ = right := Nat.mul_div_cancel' hRightBase
  · intro cofactor hCofactor
    have hCofactorData := mem_selbergCofactorSupport.mp hCofactor
    have hCoprimeParts := Nat.coprime_mul_iff_left.mp hCofactorData.2.2
    have hBaseDividesProduct : base ∣ product * divisor :=
      Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    have hValuePositive : 0 < base * cofactor :=
      Nat.mul_pos hBasePositive (mem_divisorSupport.mp hCofactorData.1).1
    refine ⟨base * cofactor, Finset.mem_filter.mpr ⟨?_, dvd_mul_of_dvd_left
      (Nat.dvd_lcm_right product divisor) cofactor⟩, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨mem_wCoprimeSquarefreeDivisorSupport.mpr ⟨
        mem_divisorSupport.mpr ⟨hValuePositive, ?_⟩,
        hCofactorData.2.1, ?_⟩, ?_⟩
      · simpa [Nat.mul_comm] using Nat.mul_le_of_le_div base cofactor level
          (mem_divisorSupport.mp hCofactorData.1).2
      · exact hBaseCoprimeW.mul_right hCoprimeParts.1
      · intro primeMember
        have hPrime :=
          Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
            hSubsetRange primeMember.property
        have hPrimeSubsetProduct : (primeMember : ℕ) ∣ subsetProduct := by
          unfold subsetProduct assignmentSubsetPrimeProduct
          exact Finset.dvd_prod_of_mem id primeMember.property
        have hPrimeCoprimeCofactor : (primeMember : ℕ).Coprime cofactor :=
          hCoprimeParts.2.of_dvd_left hPrimeSubsetProduct
        constructor
        · intro hPrimeValue
          rcases hPrime.dvd_mul.mp hPrimeValue with hPrimeBase | hPrimeCofactor
          · have hPrimeProductOrDivisor := hPrime.dvd_mul.mp
              (hPrimeBase.trans hBaseDividesProduct)
            exact hPrimeProductOrDivisor.elim
              (fun hPrimeProduct =>
                (prime_dvd_allocationCoordinatePrimeProduct_iff
                  hSubsetRange allocation coordinate primeMember).mp hPrimeProduct)
              (hCompatible primeMember)
          · exact False.elim
              ((hPrime.coprime_iff_not_dvd.mp hPrimeCoprimeCofactor)
                hPrimeCofactor)
        · intro hCoordinate
          have hPrimeProduct :=
            (prime_dvd_allocationCoordinatePrimeProduct_iff
              hSubsetRange allocation coordinate primeMember).mpr hCoordinate
          exact (hPrimeProduct.trans (Nat.dvd_lcm_left product divisor)).mul_right _
    · exact Nat.mul_div_cancel_left cofactor hBasePositive
  · intro value hValue
    rw [Finset.mem_filter] at hValue
    have hProductDivides := allocationCoordinatePrimeProduct_dvd_supported
      hSubsetRange allocation coordinate hValue.1
    have hBaseDivides : base ∣ value := Nat.lcm_dvd hProductDivides hValue.2
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hBaseDivides]

theorem allocationCoordinateCofactorSum_eq_coprimeTransform
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus) :
    (∑ cofactor ∈ selbergCofactorSupport level
          (wModulus * assignmentSubsetPrimeProduct subset)
          (allocationCoordinateBase subset allocation coordinate divisor),
        ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
          Real.log ((level : ℝ) /
            (allocationCoordinateBase subset allocation coordinate divisor * cofactor))) =
      coprimeMoebiusLogTransform
        ((level : ℝ) /
          allocationCoordinateBase subset allocation coordinate divisor)
        (level / allocationCoordinateBase subset allocation coordinate divisor)
        (wModulus * allocationCoordinateFactors
          subset allocation coordinate divisor) := by
  let base := allocationCoordinateBase subset allocation coordinate divisor
  let enlarged := wModulus * assignmentSubsetPrimeProduct subset
  have hDivisorPositive : 0 < divisor :=
    (mem_divisorSupport.mp
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  have hBasePositive : 0 < base :=
    allocationCoordinateBase_pos hSubsetRange allocation coordinate hDivisorPositive
  have hBaseSquarefree : Squarefree base :=
    allocationCoordinateBase_squarefree hSubsetRange allocation coordinate hDivisor
  rw [coprimeMoebiusLogTransform]
  calc
    (∑ cofactor ∈ selbergCofactorSupport level enlarged base,
        ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
          Real.log ((level : ℝ) / (base * cofactor))) =
      ∑ cofactor ∈ selbergCofactorSupport level enlarged base,
        ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
          Real.log (((level : ℝ) / base) / cofactor) := by
        apply Finset.sum_congr rfl
        intro cofactor hCofactor
        rw [selbergCofactor_log_argument]
    _ = ∑ cofactor ∈ coprimeDivisorSupport (level / base) (enlarged * base),
        ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
          Real.log (((level : ℝ) / base) / cofactor) := by
        apply Finset.sum_subset selbergCofactorSupport_subset_coprimeDivisorSupport
        intro cofactor hCofactor hNotCofactor
        rw [show ArithmeticFunction.moebius cofactor = 0 by
          apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          intro hSquarefree
          apply hNotCofactor
          have hData := mem_coprimeDivisorSupport.mp hCofactor
          have hCoprime := Nat.coprime_mul_iff_left.mp hData.2
          exact mem_selbergCofactorSupport.mpr ⟨hData.1,
            squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp hCoprime.2,
              hBaseSquarefree, hSquarefree⟩, hCoprime.1⟩]
        simp
    _ = _ := by
      unfold enlarged allocationCoordinateFactors
      rw [Nat.mul_assoc]

theorem allocationCoordinateDivisorTransform_eq_coprimeTransform
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ}
    (hDivisor : divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus)
    (hCompatible : AllocationCoordinateCompatible allocation coordinate divisor) :
    allocationCoordinateDivisorTransform
        level wModulus subset allocation coordinate divisor =
      ((ArithmeticFunction.moebius
          (allocationCoordinateBase subset allocation coordinate divisor) : ℝ) /
        allocationCoordinateBase subset allocation coordinate divisor) *
        coprimeMoebiusLogTransform
          ((level : ℝ) /
            allocationCoordinateBase subset allocation coordinate divisor)
          (level / allocationCoordinateBase subset allocation coordinate divisor)
          (wModulus * allocationCoordinateFactors
            subset allocation coordinate divisor) := by
  let base := allocationCoordinateBase subset allocation coordinate divisor
  have hDivisorPositive : 0 < divisor :=
    (mem_divisorSupport.mp
      (mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor).1).1
  have hBasePositive : 0 < base :=
    allocationCoordinateBase_pos hSubsetRange allocation coordinate hDivisorPositive
  rw [allocationCoordinateDivisorTransform_eq_cofactorSum
    hSubsetRange hSubsetCoprime allocation coordinate hDivisor hCompatible]
  calc
    (∑ cofactor ∈ selbergCofactorSupport level
          (wModulus * assignmentSubsetPrimeProduct subset) base,
        sieveCoefficient level (base * cofactor) / (base * cofactor)) =
      ∑ cofactor ∈ selbergCofactorSupport level
          (wModulus * assignmentSubsetPrimeProduct subset) base,
        ((ArithmeticFunction.moebius base : ℝ) / base) *
          (((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
            Real.log ((level : ℝ) / (base * cofactor))) := by
        apply Finset.sum_congr rfl
        intro cofactor hCofactor
        have hCofactorData := mem_selbergCofactorSupport.mp hCofactor
        exact sieveCoefficient_mul_eq_moebiusFactors hBasePositive
          (mem_divisorSupport.mp hCofactorData.1).1
          (Nat.coprime_of_squarefree_mul hCofactorData.2.1)
    _ = ((ArithmeticFunction.moebius base : ℝ) / base) *
        ∑ cofactor ∈ selbergCofactorSupport level
          (wModulus * assignmentSubsetPrimeProduct subset) base,
          ((ArithmeticFunction.moebius cofactor : ℝ) / cofactor) *
            Real.log ((level : ℝ) / (base * cofactor)) := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [allocationCoordinateCofactorSum_eq_coprimeTransform
        hSubsetRange allocation coordinate hDivisor]

lemma factoredReciprocalMass_nonnegative (factors : Finset ℕ) :
    0 ≤ Submission.SieveSelbergSmoothMass.factoredReciprocalMass factors := by
  unfold Submission.SieveSelbergSmoothMass.factoredReciprocalMass
  exact tsum_nonneg fun value => inv_nonneg.mpr (Nat.cast_nonneg value)

theorem abs_rescaledAllocationCoordinateTransform_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (allocation : PatternPairAllocation subset) (coordinate : AllocationCoordinate)
    {divisor : ℕ} (hDivisor : divisor ∈ divisorSupport level) :
    |rescaledAllocationCoordinateTransform
        level wModulus subset allocation coordinate divisor| ≤
      ((allocationCoordinatePrimeProduct subset allocation coordinate : ℕ) : ℝ) /
          allocationCoordinateBase subset allocation coordinate divisor *
        ((constant + (wModulus : ℝ) / Nat.totient wModulus) *
          Submission.SieveSelbergSmoothMass.factoredReciprocalMass
            (allocationCoordinateFactors
              subset allocation coordinate divisor).primeFactors) := by
  let product := allocationCoordinatePrimeProduct subset allocation coordinate
  let base := allocationCoordinateBase subset allocation coordinate divisor
  let factors := allocationCoordinateFactors subset allocation coordinate divisor
  let bound := (constant + (wModulus : ℝ) / Nat.totient wModulus) *
    Submission.SieveSelbergSmoothMass.factoredReciprocalMass factors.primeFactors
  have hDivisorPositive : 0 < divisor := (mem_divisorSupport.mp hDivisor).1
  have hProductPositive := allocationCoordinatePrimeProduct_pos
    hSubsetRange allocation coordinate
  have hBasePositive : 0 < base :=
    allocationCoordinateBase_pos hSubsetRange allocation coordinate hDivisorPositive
  have hFactorsPositive : 0 < factors :=
    allocationCoordinateFactors_pos hSubsetRange allocation coordinate hDivisorPositive
  have hRightNonnegative : 0 ≤ ((product : ℕ) : ℝ) / base * bound := by
    unfold bound
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (add_nonneg hConstant (by positivity))
        (factoredReciprocalMass_nonnegative _))
  by_cases hSupported :
      divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus
  · by_cases hCompatible :
        AllocationCoordinateCompatible allocation coordinate divisor
    · have hBaseSquarefree : Squarefree base :=
        allocationCoordinateBase_squarefree hSubsetRange allocation coordinate hSupported
      have hFactorsCoprime : wModulus.Coprime factors :=
        allocationCoordinateFactors_coprime hSubsetCoprime
          allocation coordinate hSupported
      have hTransform := abs_floorScaledTransform_mul_le_factoredMass
        (level := level) hW hBasePositive hFactorsPositive hFactorsCoprime
          hConstant hEnvelope
      have hMoebius :
          |((ArithmeticFunction.moebius base : ℤ) : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          hBaseSquarefree
      rw [rescaledAllocationCoordinateTransform,
        allocationCoordinateDivisorTransform_eq_coprimeTransform
          hSubsetRange hSubsetCoprime allocation coordinate hSupported hCompatible,
        abs_mul, abs_mul, abs_div, hMoebius,
        abs_of_pos (by exact_mod_cast hProductPositive),
        abs_of_pos (by exact_mod_cast hBasePositive), one_div]
      change ((product : ℕ) : ℝ) * ((base : ℝ)⁻¹ *
          |coprimeMoebiusLogTransform ((level : ℝ) / base)
            (level / base) (wModulus * factors)|) ≤
        ((product : ℕ) : ℝ) / base * bound
      have hScale : 0 ≤ ((product : ℕ) : ℝ) * (base : ℝ)⁻¹ := by positivity
      calc
        ((product : ℕ) : ℝ) * ((base : ℝ)⁻¹ *
            |coprimeMoebiusLogTransform ((level : ℝ) / base)
              (level / base) (wModulus * factors)|) =
          (((product : ℕ) : ℝ) * (base : ℝ)⁻¹) *
            |coprimeMoebiusLogTransform ((level : ℝ) / base)
              (level / base) (wModulus * factors)| := by ring
        _ ≤ (((product : ℕ) : ℝ) * (base : ℝ)⁻¹) * bound :=
          mul_le_mul_of_nonneg_left hTransform hScale
        _ = ((product : ℕ) : ℝ) / base * bound := by
          rw [div_eq_mul_inv]
    · rw [rescaledAllocationCoordinateTransform,
        allocationCoordinateDivisorTransform_eq_zero_of_incompatible
          allocation coordinate hCompatible, mul_zero, abs_zero]
      exact hRightNonnegative
  · rw [rescaledAllocationCoordinateTransform,
      allocationCoordinateDivisorTransform_eq_zero_of_not_supported
        allocation coordinate hSupported, mul_zero, abs_zero]
    exact hRightNonnegative

theorem abs_rescaledAllocationLeftTransform_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (allocation : PatternPairAllocation subset)
    {divisor : ℕ} (hDivisor : divisor ∈ divisorSupport level) :
    |rescaledAllocationLeftTransform
        level wModulus subset allocation divisor| ≤
      ((allocationLeftPrimeProduct subset allocation : ℕ) : ℝ) /
          allocationCoordinateBase subset allocation Prod.fst divisor *
        ((constant + (wModulus : ℝ) / Nat.totient wModulus) *
          Submission.SieveSelbergSmoothMass.factoredReciprocalMass
            (allocationCoordinateFactors
              subset allocation Prod.fst divisor).primeFactors) := by
  rw [show rescaledAllocationLeftTransform
      level wModulus subset allocation divisor =
    rescaledAllocationCoordinateTransform
      level wModulus subset allocation Prod.fst divisor from rfl]
  exact abs_rescaledAllocationCoordinateTransform_le hSubsetRange hSubsetCoprime
    hW hConstant hEnvelope allocation Prod.fst hDivisor

theorem abs_rescaledAllocationRightTransform_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (allocation : PatternPairAllocation subset)
    {divisor : ℕ} (hDivisor : divisor ∈ divisorSupport level) :
    |rescaledAllocationRightTransform
        level wModulus subset allocation divisor| ≤
      ((allocationRightPrimeProduct subset allocation : ℕ) : ℝ) /
          allocationCoordinateBase subset allocation Prod.snd divisor *
        ((constant + (wModulus : ℝ) / Nat.totient wModulus) *
          Submission.SieveSelbergSmoothMass.factoredReciprocalMass
            (allocationCoordinateFactors
              subset allocation Prod.snd divisor).primeFactors) := by
  rw [show rescaledAllocationRightTransform
      level wModulus subset allocation divisor =
    rescaledAllocationCoordinateTransform
      level wModulus subset allocation Prod.snd divisor from rfl]
  exact abs_rescaledAllocationCoordinateTransform_le hSubsetRange hSubsetCoprime
    hW hConstant hEnvelope allocation Prod.snd hDivisor

lemma rescaledAllocationLeftTransform_eq_coordinate
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) (divisor : ℕ) :
    rescaledAllocationLeftTransform level wModulus subset allocation divisor =
      rescaledAllocationCoordinateTransform level wModulus subset allocation
        Prod.fst divisor := by
  rfl

lemma rescaledAllocationRightTransform_eq_coordinate
    (level wModulus : ℕ) (subset : Finset ℕ)
    (allocation : PatternPairAllocation subset) (divisor : ℕ) :
    rescaledAllocationRightTransform level wModulus subset allocation divisor =
      rescaledAllocationCoordinateTransform level wModulus subset allocation
        Prod.snd divisor := by
  rfl

end Submission.SieveAllocationTransformBound
