import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open scoped BigOperators

/-- A joint census charged to each earlier source selects a heavy group
at its OWN geometric reference. The earlier masses are summed before any
chart is chosen, so neither the atlas size nor a tiny fragment costs mass. -/
theorem exists_heavy_group_of_weighted_census {I J : Type*} [Fintype I] [Fintype J]
    (weight earlier reference : I → ℝ) (mass : I → J → ℝ) (positive : I → Finset J)
    {C threshold total referenceBudget : ℝ}
    (hweight : ∀ i, 0 ≤ weight i) (hmass0 : ∀ i g, 0 ≤ mass i g)
    (hreference : ∀ i, 0 < reference i) (hC : 0 ≤ C) (hthreshold : 0 < threshold)
    (hzero : ∀ i g, g ∉ positive i → mass i g = 0)
    (hcount : ∀ i, ((positive i).card : ℝ)*reference i ≤ C*earlier i)
    (hmass : total ≤ ∑ i, weight i*∑ g, mass i g)
    (hbudget : (∑ i, weight i*earlier i) ≤ referenceBudget)
    (hsmall : C*threshold*referenceBudget < total) :
    ∃ i g, g ∈ positive i ∧ threshold*reference i ≤ mass i g ∧ 0 < mass i g := by
  classical
  by_contra hn
  have hthin i g (hg : g ∈ positive i) : mass i g ≤ threshold*reference i := by
    by_contra hbig
    have hh : threshold*reference i ≤ mass i g := (not_le.mp hbig).le
    exact hn ⟨i,g,hg,hh,(mul_pos hthreshold (hreference i)).trans_le hh⟩
  have hper i : (∑ g, mass i g) ≤ (C*threshold)*earlier i := by
    have heq : (∑ g ∈ positive i, mass i g) = ∑ g, mass i g := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      exact hzero i g hg
    rw [← heq]
    calc
      _ ≤ ∑ _g ∈ positive i, threshold*reference i := Finset.sum_le_sum (fun g hg => hthin i g hg)
      _ = threshold*(((positive i).card : ℝ)*reference i) := by simp; ring
      _ ≤ threshold*(C*earlier i) := mul_le_mul_of_nonneg_left (hcount i) hthreshold.le
      _ = _ := by ring
  have htotal : (∑ i, weight i*∑ g, mass i g) ≤ (C*threshold)*referenceBudget := by
    calc
      _ ≤ ∑ i, weight i*((C*threshold)*earlier i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hper i) (hweight i))
      _ = (C*threshold)*(∑ i, weight i*earlier i) := by simp only [Finset.mul_sum]; congr 1; ext i; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hC hthreshold.le)
  exact (not_lt_of_ge (hmass.trans htotal)) hsmall

end Submission.Obl.k4_profile_adapted_degree_reduction
