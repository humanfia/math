import Mathlib

/-! Whole-class pruning against the summed OLD class masses. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

noncomputable section

/-- Keeping only positive classes whose actual mass is at least `ε` times the OLD full
class mass loses at most `ε` times the summed old reference. There is no class-count cost. -/
theorem discard_small_relative_classes {ι : Type*} (I : Finset ι)
    (current old : ι → ℝ) (hcurrent : ∀ i, 0 ≤ current i) (hold : ∀ i, 0 ≤ old i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ i ∈ I, current i ≤
      (∑ i ∈ I.filter (fun i => 0 < current i ∧ ε * old i ≤ current i), current i) +
        ε * ∑ i ∈ I, old i := by
  classical
  let P := fun i => 0 < current i ∧ ε * old i ≤ current i
  have hbad (i : ι) (hi : ¬ P i) : current i ≤ ε * old i := by
    by_cases hp : 0 < current i
    · by_cases hle : ε * old i ≤ current i
      · exact (hi ⟨hp, hle⟩).elim
      · exact (lt_of_not_ge hle).le
    · have ho := mul_nonneg hε (hold i)
      linarith
  calc ∑ i ∈ I, current i = (∑ i ∈ I.filter P, current i) +
          (∑ i ∈ I.filter (fun i => ¬ P i), current i) :=
         (Finset.sum_filter_add_sum_filter_not I P current).symm
       _ ≤ (∑ i ∈ I.filter P, current i) + ε * ∑ i ∈ I, old i := by
         apply add_le_add le_rfl
         calc _ ≤ ∑ i ∈ I.filter (fun i => ¬ P i), ε * old i :=
                Finset.sum_le_sum (fun i hi => hbad i (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i ∈ I, ε * old i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun i hi hnot => mul_nonneg hε (hold i))
              _ = _ := (Finset.mul_sum _ _ _).symm


/-- The same pruning directly on unnormalized masses, before any real-valued
normalization of an individual retained class. -/
theorem discard_small_relative_classes_enn {ι : Type*} (I : Finset ι)
    (current old : ι → ENNReal) (ε : ENNReal) :
    ∑ i ∈ I, current i ≤
      (∑ i ∈ I.filter (fun i => 0 < current i ∧ ε * old i ≤ current i), current i) +
        ε * ∑ i ∈ I, old i := by
  classical
  let P := fun i => 0 < current i ∧ ε * old i ≤ current i
  have hbad (i : ι) (hi : ¬ P i) : current i ≤ ε * old i := by
    by_cases hp : 0 < current i
    · by_cases hle : ε * old i ≤ current i
      · exact (hi ⟨hp,hle⟩).elim
      · exact (lt_of_not_ge hle).le
    · have hz : current i = 0 := le_antisymm (le_of_not_gt hp) bot_le
      rw [hz]
      exact bot_le
  calc ∑ i ∈ I, current i = (∑ i ∈ I.filter P, current i) +
          (∑ i ∈ I.filter (fun i => ¬ P i), current i) :=
         (Finset.sum_filter_add_sum_filter_not I P current).symm
       _ ≤ (∑ i ∈ I.filter P, current i) + ε * ∑ i ∈ I, old i := by
         apply add_le_add le_rfl
         calc _ ≤ ∑ i ∈ I.filter (fun i => ¬ P i), ε * old i :=
                Finset.sum_le_sum (fun i hi => hbad i (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i ∈ I, ε * old i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => bot_le)
              _ = _ := (Finset.mul_sum _ _ _).symm

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
