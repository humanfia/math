import Submission.SievePatternRescaling

open scoped BigOperators

namespace Submission.SieveRescaledPairDensity

open Finset
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveFixedSubsetDecay
open Submission.SieveIndependentMain
open Submission.SievePatternFiber
open Submission.SievePatternInclusionExclusion
open Submission.SievePatternProduct
open Submission.SievePatternRescaling
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

noncomputable def selectedPatternPrimeProduct
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) : ℕ :=
  ((selectedPatternPrimeSupport pattern index).image
      (fun prime : {prime // prime ∈ subset} => (prime : ℕ))).prod id

noncomputable def rescaledQuotientPairDensity
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (pair : ℕ × ℕ) : ℝ :=
  1 / ((pair.1.lcm pair.2 /
    selectedPatternPrimeProduct pattern index : ℕ) : ℝ)

lemma selectedPatternPrimeScale_eq_cast_product
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    selectedPatternPrimeScale pattern index =
      (selectedPatternPrimeProduct pattern index : ℕ) := by
  classical
  unfold selectedPatternPrimeScale selectedPatternPrimeProduct
  rw [Nat.cast_prod]
  exact (Finset.prod_image
    (f := fun prime : ℕ => (prime : ℝ))
    (g := fun prime : {prime // prime ∈ subset} => (prime : ℕ))
    (fun first hFirst second hSecond hEqual => Subtype.ext hEqual)).symm

lemma selectedPatternPrimeProduct_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    0 < selectedPatternPrimeProduct pattern index := by
  unfold selectedPatternPrimeProduct
  apply Finset.prod_pos
  intro prime hPrime
  obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
  exact (prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange primeMember.property).pos

theorem selectedPatternPrimeProduct_dvd_pairLcm
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    {pair : ℕ × ℕ}
    (hPair : pair ∈ conditionedDivisorPairSupport
      level wModulus subset pattern index) :
    selectedPatternPrimeProduct pattern index ∣ pair.1.lcm pair.2 := by
  have hPairData := Finset.mem_filter.mp hPair
  have hPairSupport :=
    (mem_wCoprimeSquarefreeDivisorPairSupport.mp hPairData.1).1
  obtain ⟨hFirstPos, hFirstLevel, hSecondPos, hSecondLevel⟩ :=
    divisorPair_bounds (mem_squarefreeDivisorPairSupport.mp hPairSupport).1
  have hLcmPos : 0 < pair.1.lcm pair.2 := Nat.lcm_pos hFirstPos hSecondPos
  have hImageSubset :
      (selectedPatternPrimeSupport pattern index).image
          (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) ⊆
        (pair.1.lcm pair.2).primeFactors := by
    intro prime hPrime
    obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
    have hSelected := (Finset.mem_filter.mp hPrimeMember).2
    have hDivides := (hPairData.2 primeMember).mp hSelected
    have hPrimeValue := prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange primeMember.property
    rw [Nat.mem_primeFactors]
    refine ⟨hPrimeValue, ?_, hLcmPos.ne'⟩
    exact hDivides.elim
      (fun hFirst => hFirst.trans (Nat.dvd_lcm_left pair.1 pair.2))
      (fun hSecond => hSecond.trans (Nat.dvd_lcm_right pair.1 pair.2))
  unfold selectedPatternPrimeProduct
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hImageSubset).trans
    (Nat.prod_primeFactors_dvd _)

theorem selectedPatternPrimeScale_mul_independentPairDensity
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    {pair : ℕ × ℕ}
    (hPair : pair ∈ conditionedDivisorPairSupport
      level wModulus subset pattern index) :
    selectedPatternPrimeScale pattern index *
        independentPairDensity wModulus pair =
      rescaledQuotientPairDensity pattern index pair := by
  have hPairData := Finset.mem_filter.mp hPair
  have hWCoprime :=
    (mem_wCoprimeSquarefreeDivisorPairSupport.mp hPairData.1).2
  have hPairSupport :=
    (mem_wCoprimeSquarefreeDivisorPairSupport.mp hPairData.1).1
  obtain ⟨hFirstPos, hFirstLevel, hSecondPos, hSecondLevel⟩ :=
    divisorPair_bounds (mem_squarefreeDivisorPairSupport.mp hPairSupport).1
  have hLcmPos : 0 < pair.1.lcm pair.2 := Nat.lcm_pos hFirstPos hSecondPos
  have hProductPos := selectedPatternPrimeProduct_pos
    hSubsetRange pattern index
  have hDivides := selectedPatternPrimeProduct_dvd_pairLcm
    hSubsetRange pattern index hPair
  unfold independentPairDensity rescaledQuotientPairDensity
  rw [if_pos hWCoprime, selectedPatternPrimeScale_eq_cast_product]
  rw [Nat.cast_div hDivides (Nat.cast_ne_zero.mpr hProductPos.ne')]
  field_simp

theorem rescaledConditionedOneFormSelbergFactor_eq_quotientDensitySum
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    rescaledConditionedOneFormSelbergFactor
        level wModulus subset pattern index =
      ∑ pair ∈ conditionedDivisorPairSupport
          level wModulus subset pattern index,
        divisorPairCoefficient level pair *
          rescaledQuotientPairDensity pattern index pair := by
  unfold rescaledConditionedOneFormSelbergFactor
    conditionedOneFormSelbergFactor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pair hPair
  rw [← selectedPatternPrimeScale_mul_independentPairDensity
    hSubsetRange pattern index hPair]
  ring

end Submission.SieveRescaledPairDensity
