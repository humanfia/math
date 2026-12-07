import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Sierpinski

open Set Filter Topology Function

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- An uncountable subset of a second countable space has a nonisolated point
which belongs to the subset. -/
theorem exists_frequently_mem_of_not_countable {S : Set ℝ} (hS : ¬ S.Countable) :
    ∃ b ∈ S, ∃ᶠ x in 𝓝[≠] b, x ∈ S := by
  by_contra hn
  push Not at hn
  have hd : IsDiscrete S := isDiscrete_iff_nhdsNE.mpr (by
    intro x hx
    have h := hn x hx
    exact Filter.inf_principal_eq_bot.mpr h)
  exact hS ((HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hd)

/-- If an interval is covered by disjoint closed sets apart from countably many
points, one of the closed sets contains the whole interval. -/
theorem interval_subset_one_of_countable_remainder {ι : Type*} [Countable ι]
    {C : ι → Set ℝ} (hC : ∀ i, IsClosed (C i)) (hdis : Pairwise (Disjoint on C))
    {a b : ℝ} (hab : a < b)
    (hrem : (Icc a b \ ⋃ i, C i).Countable) :
    ∃ i, Icc a b ⊆ C i := by
  classical
  let S := Icc a b \ ⋃ i, C i
  let : Countable S := hrem.to_subtype
  let D : ι ⊕ S → Set ℝ := Sum.elim C (fun x => {x.val})
  have hDc : ∀ i, IsClosed (D i) := by
    intro i
    cases i with
    | inl i => exact hC i
    | inr x => exact isClosed_singleton
  have hDd : Pairwise (Disjoint on D) := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hdis (fun h => hij (congrArg Sum.inl h))
      | inr y =>
        change Disjoint (C i) {y.val}
        exact Set.disjoint_singleton_right.mpr (fun hy => y.property.2 (mem_iUnion.mpr ⟨i, hy⟩))
    | inr x =>
      cases j with
      | inl j =>
        change Disjoint {x.val} (C j)
        exact Set.disjoint_singleton_left.mpr (fun hx => x.property.2 (mem_iUnion.mpr ⟨j, hx⟩))
      | inr y =>
        change Disjoint {x.val} {y.val}
        exact Set.disjoint_singleton.mpr (fun h => hij (congrArg Sum.inr (Subtype.ext h)))
  obtain ⟨i, hi⟩ := interval_subset_one_of_countable_closed_partition hDc hDd hab.le (by
    intro x hx
    by_cases hxc : x ∈ ⋃ i, C i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
      exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr ⟨x, hx, hxc⟩, rfl⟩)
  cases i with
  | inl i => exact ⟨i, hi⟩
  | inr x =>
    have ha := hi (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
    have hb := hi (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
    exact (hab.ne (ha.trans hb.symm)).elim

/-- Countably many uncovered points force a whole left ray into a single member
of a countable disjoint closed family. -/
theorem ray_subset_one_of_countable_remainder {ι : Type*} [Countable ι]
    {C : ι → Set ℝ} (hC : ∀ i, IsClosed (C i)) (hdis : Pairwise (Disjoint on C))
    {A : ℝ} (hrem : (Iio A \ ⋃ i, C i).Countable) :
    ∃ i, Iio A ⊆ C i := by
  have hrem' {a b : ℝ} (hb : b < A) : (Icc a b \ ⋃ i, C i).Countable :=
    hrem.mono (by
      intro x hx
      exact ⟨lt_of_le_of_lt hx.1.2 hb, hx.2⟩)
  obtain ⟨i, hi⟩ := interval_subset_one_of_countable_remainder hC hdis
    (show A - 2 < A - 1 by linarith) (hrem' (show A - 1 < A by linarith))
  have hai : A - 2 ∈ C i := hi ⟨le_rfl, by linarith⟩
  refine ⟨i, ?_⟩
  intro x hx
  let a := min (A - 2) x - 1
  let b := max (A - 2) x
  have hab : a < b := by
    dsimp [a, b]
    linarith [min_le_left (A - 2) x, le_max_left (A - 2) x]
  have hbA : b < A := max_lt (by linarith) hx
  obtain ⟨j, hj⟩ := interval_subset_one_of_countable_remainder hC hdis hab (hrem' hbA)
  have haj : A - 2 ∈ C j := hj ⟨by dsimp [a]; linarith [min_le_left (A - 2) x],
    le_max_left _ _⟩
  have hij : i = j := hdis.eq (Set.not_disjoint_iff.mpr ⟨A - 2, hai, haj⟩)
  rw [hij]
  exact hj ⟨by dsimp [a]; linarith [min_le_right (A - 2) x], le_max_right _ _⟩

/-- Unless one closed piece contains a whole ray, the uncovered parameters have
a finite accumulation point in that ray. -/
theorem exists_accumulation_outside_closed_family {ι : Type*} [Countable ι]
    {C : ι → Set ℝ} (hC : ∀ i, IsClosed (C i)) (hdis : Pairwise (Disjoint on C))
    {A : ℝ} (hno : ∀ i, ¬ Iio A ⊆ C i) :
    ∃ b < A, ∃ᶠ x in 𝓝[≠] b, x < A ∧ ∀ i, x ∉ C i := by
  have hunc : ¬ (Iio A \ ⋃ i, C i).Countable := by
    intro h
    obtain ⟨i, hi⟩ := ray_subset_one_of_countable_remainder hC hdis h
    exact hno i hi
  obtain ⟨b, hb, hf⟩ := exists_frequently_mem_of_not_countable hunc
  refine ⟨b, hb.1, hf.mono ?_⟩
  intro x hx
  exact ⟨hx.1, fun i hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)⟩

end Submission.Obl.equator_fatou_free_points_accumulate
