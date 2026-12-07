import Mathlib

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal

noncomputable section

/-- Covers are chosen in each original group and their errors are summed
against the unchanged reference weights before restricting the current law. -/
theorem finite_group_coefficient_cover
    {Ω Γ Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Q]
    [MeasurableSingletonClass Γ] [MeasurableSingletonClass Q]
    [Countable Γ] [Countable Q] [DecidableEq Γ] [DecidableEq Q]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (group : Ω → Γ) (hg : Measurable group) (code : Ω → Q) (hc : Measurable code)
    (G : Finset Γ) (W : Γ → ℝ) (A δ E : ℝ)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hW : ∀ g, 0 ≤ W g)
    (hbad : μ {e | group e ∉ G} ≤ ENNReal.ofReal E)
    (hcover : ∀ g ∈ G, ∃ C : Finset Q, (C.card : ℝ) ≤ A ∧
      (μ.restrict {e | group e = g}).real {e | code e ∉ C} ≤ δ * W g) :
    ∃ (σ : Measure Ω) (C : Γ → Finset Q),
      σ ≤ μ ∧
      μ univ ≤ σ univ + ENNReal.ofReal E + ENNReal.ofReal (δ * ∑ g ∈ G, W g) ∧
      (∀ g, ((C g).card : ℝ) ≤ A) ∧
      ∀ᵐ e ∂σ, group e ∈ G ∧ code e ∈ C (group e) := by
  classical
  let C : Γ → Finset Q := fun g =>
    if h : g ∈ G then Classical.choose (hcover g h) else ∅
  have hC (g : Γ) : ((C g).card : ℝ) ≤ A := by
    dsimp only [C]
    split_ifs with h
    · exact (Classical.choose_spec (hcover g h)).1
    · simpa only [Finset.card_empty, Nat.cast_zero] using hA
  have herror (g : Γ) (hgG : g ∈ G) :
      μ {e | group e = g ∧ code e ∉ C g} ≤ ENNReal.ofReal (δ * W g) := by
    have hreal : (μ.restrict {e | group e = g}).real {e | code e ∉ C g} ≤ δ * W g := by
      simpa only [C, dif_pos hgG] using (Classical.choose_spec (hcover g hgG)).2
    have hsame : (μ.restrict {e | group e = g}) {e | code e ∉ C g} =
        μ {e | group e = g ∧ code e ∉ C g} := by
      have hbadc : MeasurableSet {e | code e ∉ C g} := (hc (C g).measurableSet).compl
      rw [Measure.restrict_apply hbadc]
      congr 1
      ext e
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [measureReal_def, hsame] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    exact hreal
  let F : Finset (Γ × Q) := G.biUnion (fun g => (C g).image (Prod.mk g))
  have hF (g : Γ) (q : Q) : (g, q) ∈ F ↔ g ∈ G ∧ q ∈ C g := by
    constructor
    · intro h
      obtain ⟨g', hg', hq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨q', hq', heq⟩ := Finset.mem_image.mp hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hg', hq'⟩
    · rintro ⟨hg, hq⟩
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  let U : Set Ω := (fun e => (group e, code e)) ⁻¹' (F : Set (Γ × Q))
  have hU : MeasurableSet U := (hg.prodMk hc) F.measurableSet
  let σ := μ.restrict U
  have hUiff (e : Ω) : e ∈ U ↔ group e ∈ G ∧ code e ∈ C (group e) := hF _ _
  have hsub : Uᶜ ⊆ {e | group e ∉ G} ∪ ⋃ g ∈ G, {e | group e = g ∧ code e ∉ C g} := by
    intro e he
    by_cases hgG : group e ∈ G
    · apply Or.inr
      refine Set.mem_iUnion.mpr ⟨group e, Set.mem_iUnion.mpr ⟨hgG, rfl, ?_⟩⟩
      exact fun h => he ((hUiff e).mpr ⟨hgG, h⟩)
    · exact Or.inl hgG
  have hcost : μ Uᶜ ≤ ENNReal.ofReal E + ENNReal.ofReal (δ * ∑ g ∈ G, W g) := by
    calc
      _ ≤ μ {e | group e ∉ G} + μ (⋃ g ∈ G, {e | group e = g ∧ code e ∉ C g}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal E + ∑ g ∈ G, μ {e | group e = g ∧ code e ∉ C g} :=
        add_le_add hbad (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal E + ∑ g ∈ G, ENNReal.ofReal (δ * W g) :=
        add_le_add le_rfl (Finset.sum_le_sum herror)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => mul_nonneg hδ (hW g)), Finset.mul_sum]
  refine ⟨σ, C, Measure.restrict_le_self, ?_, hC, ?_⟩
  · have hsplit := measure_add_measure_compl (μ := μ) hU
    rw [Measure.restrict_apply_univ]
    calc
      _ = μ U + μ Uᶜ := hsplit.symm
      _ ≤ μ U + (ENNReal.ofReal E + ENNReal.ofReal (δ * ∑ g ∈ G, W g)) := add_le_add le_rfl hcost
      _ = _ := by rw [add_assoc]
  · filter_upwards [ae_restrict_mem hU] with e he
    exact (hUiff e).mp he

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
