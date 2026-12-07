import Mathlib

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs

open Set MeasureTheory Finset

noncomputable section

open scoped Classical in
/-- Sum local pair estimates against the original reference totals, then
remove all incompatible pairs at once from the same incidence law. -/
theorem finite_pair_comparison_core {Ω D I J : Type*} [MeasurableSpace Ω]
    [Fintype D] [Fintype I] [Fintype J]
    (μ : Measure Ω) (E : D → I → Set Ω) (F : D → J → Set Ω)
    (hE : ∀ r i, MeasurableSet (E r i)) (hF : ∀ r j, MeasurableSet (F r j))
    (bad : D → I → J → Prop) (wE : D → I → ℝ) (wF : D → J → ℝ)
    {C budget mass kept : ℝ} (hC : 0 ≤ C) (hkept : 0 ≤ kept)
    (hweightsE : ∀ r i, 0 ≤ wE r i) (hweightsF : ∀ r j, 0 ≤ wF r j)
    (hbudget : (∑ r, ∑ i, wE r i) + (∑ r, ∑ j, wF r j) ≤ budget)
    (hmass : ENNReal.ofReal mass ≤ μ univ) (hkeep : kept + C * budget ≤ mass)
    (hpair : ∀ r, (∑ i, ∑ j ∈ Finset.univ.filter (bad r i), μ (E r i ∩ F r j)) ≤
      ENNReal.ofReal (C * ((∑ i, wE r i) + ∑ j, wF r j))) :
    ∃ ν : Measure Ω, ν ≤ μ ∧ ENNReal.ofReal kept ≤ ν univ ∧
      ∀ᵐ p ∂ν, ∀ r i j, p ∈ E r i → p ∈ F r j → ¬ bad r i j := by
  classical
  let Bad : Set Ω := ⋃ r, ⋃ i, ⋃ j ∈ Finset.univ.filter (bad r i), E r i ∩ F r j
  have hBad : MeasurableSet Bad := MeasurableSet.iUnion fun r =>
    MeasurableSet.iUnion fun i => Finset.measurableSet_biUnion _
      fun j _ => (hE r i).inter (hF r j)
  have hnn : ∀ r, 0 ≤ C * ((∑ i, wE r i) + ∑ j, wF r j) := by
    intro r
    exact mul_nonneg hC (add_nonneg (Finset.sum_nonneg fun i _ => hweightsE r i)
      (Finset.sum_nonneg fun j _ => hweightsF r j))
  have hB : μ Bad ≤ ENNReal.ofReal (C * budget) := by
    calc μ Bad ≤ ∑ r, μ (⋃ i, ⋃ j ∈ Finset.univ.filter (bad r i), E r i ∩ F r j) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ r, ∑ i, ∑ j ∈ Finset.univ.filter (bad r i), μ (E r i ∩ F r j) := by
          apply Finset.sum_le_sum
          intro r _
          exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
            measure_biUnion_finset_le _ _)
      _ ≤ ∑ r, ENNReal.ofReal (C * ((∑ i, wE r i) + ∑ j, wF r j)) :=
          Finset.sum_le_sum fun r _ => hpair r
      _ = ENNReal.ofReal (C * ((∑ r, ∑ i, wE r i) + ∑ r, ∑ j, wF r j)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => hnn r)]
          congr 1
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (C * budget) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbudget hC)
  have hbudget0 : 0 ≤ budget := by
    exact (add_nonneg (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => hweightsE r i)
      (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun j _ => hweightsF r j)).trans hbudget
  have hmass' : ENNReal.ofReal kept ≤ μ Badᶜ := by
    have h : ENNReal.ofReal (kept + C * budget) ≤ μ univ :=
      (ENNReal.ofReal_le_ofReal hkeep).trans hmass
    rw [ENNReal.ofReal_add hkept (mul_nonneg hC hbudget0)] at h
    have hsplit : μ univ ≤ μ Badᶜ + ENNReal.ofReal (C * budget) := by
      calc μ univ = μ Badᶜ + μ Bad := by rw [← measure_union disjoint_compl_left hBad, compl_union_self]
        _ ≤ μ Badᶜ + ENNReal.ofReal (C * budget) := add_le_add le_rfl hB
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (h.trans hsplit)
  refine ⟨μ.restrict Badᶜ, Measure.restrict_le_self, ?_, ?_⟩
  · simpa using hmass'
  · filter_upwards [ae_restrict_mem hBad.compl] with p hp r i j hi hj hb
    apply hp
    exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨j, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hi, hj⟩⟩⟩⟩

/-- Null entries can be omitted from a finite cover without any mass loss.
This permits the matching count to use only the earlier occupied entries. -/
theorem ae_mem_positive_entry {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (E : I → Set Ω) :
    ∀ᵐ p ∂μ, ∀ i, p ∈ E i → 0 < μ (E i) := by
  classical
  have hz : ∀ i, ∀ᵐ p ∂μ, p ∈ E i → 0 < μ (E i) := by
    intro i
    by_cases h : 0 < μ (E i)
    · exact Filter.Eventually.of_forall fun _ _ => h
    · have he : μ (E i) = 0 := le_antisymm (le_of_not_gt h) bot_le
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with p hp hmem
      exact (hp hmem).elim
  exact ae_all_iff.mpr hz

end

end Submission.Obl.k4_wide_three_layer_scalar_inputs
