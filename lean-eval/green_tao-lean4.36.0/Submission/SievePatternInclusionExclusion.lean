import Submission.SievePatternProduct

open scoped BigOperators

namespace Submission.SievePatternInclusionExclusion

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePatternFiber
open Submission.SievePatternProduct
open Submission.SieveSelectionPattern

private theorem product_if_negated
    {index point : Type*} [DecidableEq index]
    (support : Finset index) (predicate : index → point → Prop)
    [∀ index value, Decidable (predicate index value)] (value : point) :
    (∏ index ∈ support, (1 + if predicate index value then (-1 : ℝ) else 0)) =
      if ∀ index ∈ support, ¬ predicate index value then 1 else 0 := by
  by_cases hAll : ∀ index ∈ support, ¬ predicate index value
  · rw [if_pos hAll]
    apply Finset.prod_eq_one
    intro index hIndex
    rw [if_neg (hAll index hIndex)]
    norm_num
  · rw [if_neg hAll]
    push Not at hAll
    obtain ⟨index, hIndex, hPredicate⟩ := hAll
    apply Finset.prod_eq_zero hIndex
    rw [if_pos hPredicate]
    norm_num

private theorem product_if_selected
    {index point : Type*} [DecidableEq index]
    (subset : Finset index) (predicate : index → point → Prop)
    [∀ index value, Decidable (predicate index value)] (value : point) :
    (∏ index ∈ subset, (if predicate index value then (-1 : ℝ) else 0)) =
      (-1 : ℝ) ^ subset.card *
        if ∀ index ∈ subset, predicate index value then 1 else 0 := by
  by_cases hAll : ∀ index ∈ subset, predicate index value
  · rw [if_pos hAll, mul_one]
    calc
      (∏ index ∈ subset, (if predicate index value then (-1 : ℝ) else 0)) =
          ∏ _index ∈ subset, (-1 : ℝ) := by
        apply Finset.prod_congr rfl
        intro index hIndex
        rw [if_pos (hAll index hIndex)]
      _ = (-1 : ℝ) ^ subset.card := by simp
  · rw [if_neg hAll, mul_zero]
    push Not at hAll
    obtain ⟨index, hIndex, hNotPredicate⟩ := hAll
    apply Finset.prod_eq_zero hIndex
    rw [if_neg hNotPredicate]

private theorem allNegatedIndicator_eq_powersetSum
    {index point : Type*} [DecidableEq index]
    (support : Finset index) (predicate : index → point → Prop)
    [∀ index value, Decidable (predicate index value)] (value : point) :
    (if ∀ index ∈ support, ¬ predicate index value then (1 : ℝ) else 0) =
      ∑ subset ∈ support.powerset,
        (-1 : ℝ) ^ subset.card *
          if ∀ index ∈ subset, predicate index value then 1 else 0 := by
  rw [← product_if_negated support predicate value,
    Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro subset hSubset
  rw [product_if_selected subset predicate value]

theorem weighted_all_negated_filter_inclusion_exclusion
    {index point : Type*} [DecidableEq index] [DecidableEq point]
    (support : Finset index) (base : Finset point)
    (predicate : index → point → Prop)
    [∀ index value, Decidable (predicate index value)] (weight : point → ℝ) :
    (∑ value ∈ base.filter
        (fun value => ∀ index ∈ support, ¬ predicate index value), weight value) =
      ∑ subset ∈ support.powerset,
        (-1 : ℝ) ^ subset.card *
          ∑ value ∈ base.filter
            (fun value => ∀ index ∈ subset, predicate index value), weight value := by
  calc
    (∑ value ∈ base.filter
        (fun value => ∀ index ∈ support, ¬ predicate index value), weight value) =
        ∑ value ∈ base,
          (if ∀ index ∈ support, ¬ predicate index value then (1 : ℝ) else 0) *
            weight value := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro value hValue
      split <;> simp_all
    _ = ∑ value ∈ base,
          (∑ subset ∈ support.powerset,
            (-1 : ℝ) ^ subset.card *
              if ∀ index ∈ subset, predicate index value then 1 else 0) *
            weight value := by
      apply Finset.sum_congr rfl
      intro value hValue
      rw [allNegatedIndicator_eq_powersetSum support predicate value]
    _ = ∑ value ∈ base,
          ∑ subset ∈ support.powerset,
            ((-1 : ℝ) ^ subset.card *
              if ∀ index ∈ subset, predicate index value then 1 else 0) *
              weight value := by
      apply Finset.sum_congr rfl
      intro value hValue
      rw [Finset.sum_mul]
    _ = ∑ subset ∈ support.powerset,
          ∑ value ∈ base,
            ((-1 : ℝ) ^ subset.card *
              if ∀ index ∈ subset, predicate index value then 1 else 0) *
              weight value := by
      rw [Finset.sum_comm]
    _ = ∑ subset ∈ support.powerset,
        (-1 : ℝ) ^ subset.card *
          ∑ value ∈ base.filter
            (fun value => ∀ index ∈ subset, predicate index value), weight value := by
      apply Finset.sum_congr rfl
      intro subset hSubset
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro value hValue
      by_cases hPredicate : ∀ index ∈ subset, predicate index value
      · simp [mul_comm]
      · simp [hPredicate]

noncomputable def selectedPatternPrimeSupport
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    Finset {prime // prime ∈ subset} := by
  classical
  exact Finset.univ.filter fun prime => index ∈ pattern prime

noncomputable def unselectedPatternPrimeSupport
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    Finset {prime // prime ∈ subset} := by
  classical
  exact Finset.univ.filter fun prime => index ∉ pattern prime

noncomputable def unselectedPatternDivisorPairSupport
    {forms : ℕ} (level wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    Finset (ℕ × ℕ) := by
  classical
  exact (wCoprimeSquarefreeDivisorPairSupport level wModulus).filter fun pair =>
    ∀ prime ∈ unselectedPatternPrimeSupport pattern index,
      ¬ ((prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2)

noncomputable def patternNondivisibilityPairSupport
    {forms : ℕ} (level wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) : Finset (ℕ × ℕ) := by
  classical
  exact (unselectedPatternDivisorPairSupport level wModulus pattern index).filter fun pair =>
    ∀ prime ∈ avoided,
      ¬ ((prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2)

theorem conditionedDivisorPairSupport_eq_selectedFilter
    {forms : ℕ} (level wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    conditionedDivisorPairSupport level wModulus subset pattern index =
      (unselectedPatternDivisorPairSupport level wModulus pattern index).filter
        (fun pair => ∀ prime ∈ selectedPatternPrimeSupport pattern index,
          (prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2) := by
  classical
  ext pair
  simp only [conditionedDivisorPairSupport, unselectedPatternDivisorPairSupport,
    Finset.mem_filter]
  constructor
  · rintro ⟨hBase, hCondition⟩
    refine ⟨⟨hBase, ?_⟩, ?_⟩
    · intro prime hPrime
      have hNotSelected : index ∉ pattern prime :=
        (Finset.mem_filter.mp hPrime).2
      intro hDivides
      exact hNotSelected ((hCondition prime).mpr hDivides)
    · intro prime hPrime
      exact (hCondition prime).mp (Finset.mem_filter.mp hPrime).2
  · rintro ⟨⟨hBase, hUnselected⟩, hSelected⟩
    refine ⟨hBase, fun prime => ?_⟩
    by_cases hIndex : index ∈ pattern prime
    · constructor
      · intro _
        exact hSelected prime (Finset.mem_filter.mpr
          ⟨Finset.mem_univ prime, hIndex⟩)
      · intro _
        exact hIndex
    · constructor
      · exact fun hMember => (hIndex hMember).elim
      · intro hDivides
        exact (hUnselected prime (Finset.mem_filter.mpr
          ⟨Finset.mem_univ prime, hIndex⟩) hDivides).elim

theorem conditionedOneFormSelbergFactor_eq_inclusionExclusion
    {forms : ℕ} (level wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    conditionedOneFormSelbergFactor level wModulus subset pattern index =
      ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
        (-1 : ℝ) ^ avoided.card *
          ∑ pair ∈ patternNondivisibilityPairSupport
              level wModulus pattern index avoided,
            divisorPairCoefficient level pair *
              independentPairDensity wModulus pair := by
  classical
  rw [conditionedOneFormSelbergFactor,
    conditionedDivisorPairSupport_eq_selectedFilter]
  have hInclusionExclusion := weighted_all_negated_filter_inclusion_exclusion
    (selectedPatternPrimeSupport pattern index)
    (unselectedPatternDivisorPairSupport level wModulus pattern index)
    (fun prime pair =>
      ¬ ((prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2))
    (fun pair => divisorPairCoefficient level pair *
      independentPairDensity wModulus pair)
  convert hInclusionExclusion using 1
  all_goals simp only [not_not, patternNondivisibilityPairSupport]
  all_goals congr
  all_goals funext value
  all_goals congr

end Submission.SievePatternInclusionExclusion
