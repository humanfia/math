import Submission.SievePairAllocation

open scoped BigOperators

namespace Submission.SieveAllocationPrimeProducts

open Finset
open Submission.SieveFixedSubsetDecay
open Submission.SievePairAllocation
open Submission.SievePatternInclusionExclusion
open Submission.SieveRescaledPairDensity
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

noncomputable def allocationLeftPrimeSupport
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset) :
    Finset {prime // prime ∈ subset} := by
  classical
  exact Finset.univ.filter fun prime => (allocation prime).1 = true

noncomputable def allocationRightPrimeSupport
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset) :
    Finset {prime // prime ∈ subset} := by
  classical
  exact Finset.univ.filter fun prime => (allocation prime).2 = true

noncomputable def allocationLeftPrimeProduct
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset) : ℕ :=
  ((allocationLeftPrimeSupport subset allocation).image
    (fun prime : {prime // prime ∈ subset} => (prime : ℕ))).prod id

noncomputable def allocationRightPrimeProduct
    (subset : Finset ℕ) (allocation : PatternPairAllocation subset) : ℕ :=
  ((allocationRightPrimeSupport subset allocation).image
    (fun prime : {prime // prime ∈ subset} => (prime : ℕ))).prod id

theorem allocationPrimeSupport_union
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationLeftPrimeSupport subset allocation ∪
        allocationRightPrimeSupport subset allocation =
      selectedPatternPrimeSupport pattern index := by
  classical
  ext prime
  simp only [allocationLeftPrimeSupport, allocationRightPrimeSupport,
    selectedPatternPrimeSupport, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact (hAllocation prime).symm

lemma allocationLeftPrimeSupport_subset_selected
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationLeftPrimeSupport subset allocation ⊆
      selectedPatternPrimeSupport pattern index := by
  intro prime hPrime
  have hLeft := (Finset.mem_filter.mp hPrime).2
  have hSelected : index ∈ pattern prime :=
    (hAllocation prime).mpr (Or.inl hLeft)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSelected⟩

lemma allocationRightPrimeSupport_subset_selected
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationRightPrimeSupport subset allocation ⊆
      selectedPatternPrimeSupport pattern index := by
  intro prime hPrime
  have hRight := (Finset.mem_filter.mp hPrime).2
  have hSelected : index ∈ pattern prime :=
    (hAllocation prime).mpr (Or.inr hRight)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSelected⟩

lemma allocationLeftPrimeProduct_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) :
    0 < allocationLeftPrimeProduct subset allocation := by
  unfold allocationLeftPrimeProduct
  apply Finset.prod_pos
  intro prime hPrime
  obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
  exact (prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange primeMember.property).pos

lemma allocationRightPrimeProduct_pos
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (allocation : PatternPairAllocation subset) :
    0 < allocationRightPrimeProduct subset allocation := by
  unfold allocationRightPrimeProduct
  apply Finset.prod_pos
  intro prime hPrime
  obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
  exact (prime_of_mem_assignmentPrimeSubsetRange
    hSubsetRange primeMember.property).pos

theorem allocationLeftPrimeProduct_dvd_selected
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationLeftPrimeProduct subset allocation ∣
      selectedPatternPrimeProduct pattern index := by
  unfold allocationLeftPrimeProduct selectedPatternPrimeProduct
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.image_mono (fun prime : {prime // prime ∈ subset} => (prime : ℕ))
    (allocationLeftPrimeSupport_subset_selected
      pattern index allocation hAllocation)

theorem allocationRightPrimeProduct_dvd_selected
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    allocationRightPrimeProduct subset allocation ∣
      selectedPatternPrimeProduct pattern index := by
  unfold allocationRightPrimeProduct selectedPatternPrimeProduct
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.image_mono (fun prime : {prime // prime ∈ subset} => (prime : ℕ))
    (allocationRightPrimeSupport_subset_selected
      pattern index allocation hAllocation)

theorem selectedPatternPrimeProduct_dvd_allocationLcm
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    selectedPatternPrimeProduct pattern index ∣
      (allocationLeftPrimeProduct subset allocation).lcm
        (allocationRightPrimeProduct subset allocation) := by
  let leftProduct := allocationLeftPrimeProduct subset allocation
  let rightProduct := allocationRightPrimeProduct subset allocation
  have hLeftPos := allocationLeftPrimeProduct_pos hSubsetRange allocation
  have hRightPos := allocationRightPrimeProduct_pos hSubsetRange allocation
  have hLcmPos : 0 < leftProduct.lcm rightProduct :=
    Nat.lcm_pos hLeftPos hRightPos
  have hImageSubset :
      (selectedPatternPrimeSupport pattern index).image
          (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) ⊆
        (leftProduct.lcm rightProduct).primeFactors := by
    intro prime hPrime
    obtain ⟨primeMember, hPrimeMember, rfl⟩ := Finset.mem_image.mp hPrime
    have hSelected := (Finset.mem_filter.mp hPrimeMember).2
    have hAllocated := (hAllocation primeMember).mp hSelected
    have hPrimeValue := prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange primeMember.property
    rw [Nat.mem_primeFactors]
    refine ⟨hPrimeValue, ?_, hLcmPos.ne'⟩
    rcases hAllocated with hLeft | hRight
    · have hPrimeLeft : (primeMember : ℕ) ∈
          (allocationLeftPrimeSupport subset allocation).image
            (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) :=
        Finset.mem_image.mpr ⟨primeMember,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLeft⟩, rfl⟩
      exact (Finset.dvd_prod_of_mem id hPrimeLeft).trans
        (Nat.dvd_lcm_left leftProduct rightProduct)
    · have hPrimeRight : (primeMember : ℕ) ∈
          (allocationRightPrimeSupport subset allocation).image
            (fun prime : {prime // prime ∈ subset} => (prime : ℕ)) :=
        Finset.mem_image.mpr ⟨primeMember,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRight⟩, rfl⟩
      exact (Finset.dvd_prod_of_mem id hPrimeRight).trans
        (Nat.dvd_lcm_right leftProduct rightProduct)
  unfold selectedPatternPrimeProduct
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hImageSubset).trans
    (Nat.prod_primeFactors_dvd _)

theorem allocationPrimeProducts_lcm_eq_selected
    {level forms : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (allocation : PatternPairAllocation subset)
    (hAllocation : AllocationRealizesPattern pattern index allocation) :
    (allocationLeftPrimeProduct subset allocation).lcm
        (allocationRightPrimeProduct subset allocation) =
      selectedPatternPrimeProduct pattern index := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (allocationLeftPrimeProduct_dvd_selected
        pattern index allocation hAllocation)
      (allocationRightPrimeProduct_dvd_selected
        pattern index allocation hAllocation)
  · exact selectedPatternPrimeProduct_dvd_allocationLcm
      hSubsetRange pattern index allocation hAllocation

end Submission.SieveAllocationPrimeProducts
