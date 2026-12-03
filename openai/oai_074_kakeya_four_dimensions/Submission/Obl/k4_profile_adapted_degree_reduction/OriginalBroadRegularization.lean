import Submission.Obl.k4_profile_adapted_degree_reduction.DurationSourceCuts
import Submission.Obl.k4_profile_adapted_degree_reduction.StripSourceRetention
import Submission.Obl.k4_profile_adapted_degree_reduction.EfficientGroupRetention

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

/-- An original source law and product law agree on each measurable
subsource when their restrictions to the actual source agree. -/
theorem source_mass_eq_product {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ)) (ν : Measure X) {S C : Set (X × ℝ)}
    (hlaw : μ.restrict S = (ν.prod volume).restrict S)
    (hC : MeasurableSet C) (hCS : C ⊆ S) : μ C = (ν.prod volume) C := by
  have hh := congrArg (fun m : Measure (X × ℝ) => m C) hlaw
  simpa only [Measure.restrict_apply hC,inter_eq_left.mpr hCS] using hh

/-- Real original duration pruning, current-cell repair, and efficient-group
selection. All costs are charged to the ORIGINAL prior budget and the
ACTUAL mass deleted. The number of groups and cells never enters. -/
theorem regularize_original_broad_sources {I X Z : Type*} [Fintype I] [MeasurableSpace X]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (μ : I → Measure (X × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (ν : I → Measure X) [∀ i, SFinite (ν i)] (w : I → ENNReal)
    (S : I → Set (X × ℝ)) (A : I → Set X)
    (hS : ∀ i, MeasurableSet (S i)) (hA : ∀ i, MeasurableSet (A i))
    (hSA : ∀ i, S i ⊆ Prod.fst ⁻¹' A i)
    (hlaw : ∀ i, (μ i).restrict (S i) = ((ν i).prod volume).restrict (S i))
    (state : I → (X × ℝ) → Z) (hstate : ∀ i, Measurable (state i))
    (vel : I → (X × ℝ) → EuclideanSpace ℝ (Fin 2)) (hvel : ∀ i, Measurable (vel i))
    {width : ℝ} {θ h loss : ENNReal}
    (hb : ∀ i z (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 →
      ((μ i).restrict (S i)) ((state i ⁻¹' {z}) ∩ {x | |inner ℝ n (vel i x)-c| ≤ width}) ≤
        θ*((μ i).restrict (S i)) (state i ⁻¹' {z}))
    (hprior : (∑ i, w i*(h*ν i (A i))) ≤ 1) :
    ∃ (R : I → Set (X × ℝ)) (Λ : I → Set X),
      (∀ i, MeasurableSet (R i)) ∧ (∀ i, MeasurableSet (Λ i)) ∧
      (∀ i, Λ i ⊆ durationLines (S i) (loss*h)) ∧ (∀ i, R i ⊆ S i) ∧ (∀ i, R i ⊆ Prod.fst ⁻¹' Λ i) ∧
      (∀ i, (loss*h)*ν i (Λ i) ≤ 2*μ i (R i)) ∧
      ((∑ i, w i*μ i (S i \ R i)) ≤ 4*loss) ∧
      ∀ i z (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖n‖ = 1 →
        μ i ((R i ∩ state i ⁻¹' {z}) ∩ {x | |inner ℝ n (vel i x)-c| ≤ width}) ≤
          (2*θ)*μ i (R i ∩ state i ⁻¹' {z}) := by
  classical
  let C i := durationCut (S i) (loss*h)
  let Long i := durationLines (S i) (loss*h)
  have hCm i : MeasurableSet (C i) := durationCut_measurable (hS i) _
  have hLm i : MeasurableSet (Long i) := durationLines_measurable (hS i) _
  have hCS i : C i ⊆ S i := inter_subset_left
  have hCL i : C i ⊆ Prod.fst ⁻¹' Long i := inter_subset_right
  have hproduct i (D : Set (X × ℝ)) (hD : MeasurableSet D) (hDS : D ⊆ S i) :
      μ i D = ((ν i).prod volume) D := source_mass_eq_product (μ i) (ν i) (hlaw i) hD hDS
  have hDuration : (∑ i, w i*μ i (S i \ C i)) ≤ loss := by
    calc
      _ = ∑ i, w i*((ν i).prod volume) (S i \ C i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hproduct i _ ((hS i).diff (hCm i)) sdiff_subset]
      _ ≤ _ := weighted_duration_omission_le ν w S A hS hA hSA hprior
  have hLongPrior i : (loss*h)*ν i (Long i) ≤ μ i (C i) := by
    rw [hproduct i _ (hCm i) (hCS i)]
    exact durationCut_prior_floor (ν i) (hS i) _
  have hRepair i := restore_cell_strip_caps ((μ i).restrict (S i)) (state i) (hstate i)
    (vel i) (hb i) (C i) (hCm i)
  choose Q hQm hQC hcharge hcap using hRepair
  have hQS i : Q i ⊆ S i := (hQC i).trans (hCS i)
  have hQL i : Q i ⊆ Prod.fst ⁻¹' Long i := (hQC i).trans (hCL i)
  have hDeficit i : μ i (S i \ Q i) ≤ 2*μ i (S i \ C i) := by
    have heq (D : Set (X × ℝ)) : Dᶜ ∩ S i = S i \ D := by
      ext x
      simp only [mem_inter_iff,mem_compl_iff,mem_sdiff]
      tauto
    simpa only [Measure.restrict_apply (hQm i).compl,
      Measure.restrict_apply (hCm i).compl,heq] using hcharge i
  have hDeficitSum : (∑ i, w i*μ i (S i \ Q i)) ≤ 2*loss := by
    calc
      _ ≤ ∑ i, w i*(2*μ i (S i \ C i)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl (hDeficit i))
      _ = 2*(∑ i, w i*μ i (S i \ C i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := mul_le_mul' le_rfl hDuration
  obtain ⟨R,Λ,hRm,hΛm,hRQ,hRcases,hΛ,hRΛ,hRprior,hRcost⟩ :=
    retain_efficient_groups μ ν w C Q Long hCm hQm hLm hQC hQL hLongPrior
  have hRS i : R i ⊆ S i := (hRQ i).trans (hQS i)
  refine ⟨R,Λ,hRm,hΛm,hΛ,hRS,hRΛ,hRprior,?_,?_⟩
  · have hGroupCost : (∑ i, w i*μ i (Q i \ R i)) ≤ ∑ i, w i*μ i (S i \ Q i) := by
      apply hRcost.trans
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul' le_rfl (measure_mono (sdiff_subset_sdiff_left (hCS i)))
    calc
      _ ≤ (∑ i, w i*μ i (S i \ Q i))+(∑ i, w i*μ i (Q i \ R i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_add]
        apply mul_le_mul' le_rfl
        apply (measure_mono (show S i \ R i ⊆ (S i \ Q i) ∪ (Q i \ R i) from by
          intro x hx
          by_cases hxQ : x ∈ Q i
          · exact Or.inr ⟨hxQ,hx.2⟩
          · exact Or.inl ⟨hx.1,hxQ⟩)).trans (measure_union_le _ _)
      _ ≤ 2*(∑ i, w i*μ i (S i \ Q i)) := by
        simpa only [two_mul] using add_le_add le_rfl hGroupCost
      _ ≤ 2*(2*loss) := mul_le_mul' le_rfl hDeficitSum
      _ = 4*loss := by ring
  · intro i z n c hn
    rcases hRcases i with heq | heq
    · rw [heq]
      let cell := state i ⁻¹' {z}
      let strip := {x | |inner ℝ n (vel i x)-c| ≤ width}
      have hc : MeasurableSet cell := hstate i (measurableSet_singleton z)
      have hs : MeasurableSet strip := measurableSet_le
        ((continuous_const.inner continuous_id).measurable.comp (hvel i) |>.sub_const c |>.abs)
        measurable_const
      have hsub₁ : (Q i ∩ cell) ∩ strip ⊆ S i := fun x hx => hQS i hx.1.1
      have hsub₂ : Q i ∩ cell ⊆ S i := fun x hx => hQS i hx.1
      have hh := hcap i z n c hn
      change ((μ i).restrict (S i)) ((Q i ∩ cell) ∩ strip) ≤
        (2*θ)*((μ i).restrict (S i)) (Q i ∩ cell) at hh
      simpa only [Measure.restrict_apply (((hQm i).inter hc).inter hs),
        Measure.restrict_apply ((hQm i).inter hc),inter_eq_left.mpr hsub₁,
        inter_eq_left.mpr hsub₂] using hh
    · simp only [heq,empty_inter,measure_empty,mul_zero,le_refl]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
