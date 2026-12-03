import Mathlib

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

section Prefix

variable {ι : Type*} [LinearOrder ι]

/-- The mass strictly to the left of a tag in an ordered finite population. -/
noncomputable def leftMass (S : Finset ι) (μ : ι → ℝ) (x : ι) : ℝ :=
  ∑ y ∈ S.filter (fun y => y < x), μ y

lemma leftMass_nonneg (S : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (x : ι) : 0 ≤ leftMass S μ x := by
  exact sum_nonneg fun y hy => hμ y (mem_filter.mp hy).1

lemma leftMass_le_total (S : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (x : ι) : leftMass S μ x ≤ ∑ y ∈ S, μ y := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun y hy _ => hμ y hy)

lemma leftMass_mono (S : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) {x y : ι} (hxy : x ≤ y) :
    leftMass S μ x ≤ leftMass S μ y := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le hxy⟩
  · intro z hz _
    exact hμ z (mem_filter.mp hz).1

lemma leftMass_add_atom (S : Finset ι) (μ : ι → ℝ) {x : ι} (hx : x ∈ S) :
    leftMass S μ x + μ x = ∑ y ∈ S.filter (fun y => y ≤ x), μ y := by
  classical
  have hf : S.filter (fun y => y ≤ x) = insert x (S.filter (fun y => y < x)) := by
    ext y
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hy, hyx⟩
      rcases hyx.eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
    · rintro (rfl | ⟨hy, hyx⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hy, hyx.le⟩
  rw [hf, sum_insert (by simp), add_comm]
  rfl

lemma leftMass_interval (S : Finset ι) (μ : ι → ℝ) {x y : ι} (hxy : x ≤ y) :
    leftMass S μ y = leftMass S μ x +
      ∑ z ∈ S.filter (fun z => x ≤ z ∧ z < y), μ z := by
  classical
  simp only [leftMass, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  by_cases hzx : z < x
  · have hzy : z < y := hzx.trans_le hxy
    simp [hzx, hzy, not_le.mpr hzx]
  · by_cases hzy : z < y <;> simp [hzx, hzy, le_of_not_gt hzx]

/-- An ordered subpopulation's mass is bounded by its two extreme prefixes. -/
lemma mass_le_prefix_span (S T : Finset ι) (μ : ι → ℝ)
    (hTS : T ⊆ S) (hμ : ∀ x ∈ S, 0 ≤ μ x)
    {x y : ι} (hxy : x ≤ y) (hy : y ∈ S) (hT : ∀ z ∈ T, x ≤ z ∧ z ≤ y) :
    ∑ z ∈ T, μ z ≤ leftMass S μ y + μ y - leftMass S μ x := by
  classical
  let L := S.filter (fun z => z < x)
  have hdisj : Disjoint L T := by
    apply disjoint_left.mpr
    intro z hz hzT
    exact (not_lt_of_ge (hT z hzT).1) (mem_filter.mp hz).2
  have hsub : L ∪ T ⊆ S.filter (fun z => z ≤ y) := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hzS, hzx⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzS, hzx.le.trans hxy⟩
    · exact mem_filter.mpr ⟨hTS hz, (hT z hz).2⟩
  have hh := sum_le_sum_of_subset_of_nonneg hsub
    (fun z hz _ => hμ z (mem_filter.mp hz).1)
  rw [sum_union hdisj, ← leftMass_add_atom S μ hy] at hh
  change leftMass S μ x + ∑ z ∈ T, μ z ≤ _ at hh
  linarith

/-- Prefix differences are controlled by any order-convex population containing
both endpoints. -/
lemma prefix_span_le_mass (S T : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hTS : T ⊆ S)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ S, x ≤ z → z < y → z ∈ T)
    {x y : ι} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≤ y) :
    leftMass S μ y - leftMass S μ x ≤ ∑ z ∈ T, μ z := by
  rw [leftMass_interval S μ hxy]
  simp only [add_sub_cancel_left]
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨hzS, hxz, hzy⟩ := mem_filter.mp hz
    exact hconv x hx y hy z hzS hxz hzy
  · intro z hz _
    exact hμ z (hTS hz)

end Prefix

end Submission.Obl.br3_weighted_abc_projection
