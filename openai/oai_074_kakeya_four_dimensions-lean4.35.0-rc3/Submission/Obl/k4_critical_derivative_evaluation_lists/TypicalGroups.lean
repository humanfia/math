import Mathlib

/- Adapted from this LOT tree o107, session x0353, commit 96bcaa7b51cc,
   file Submission/Obl/k4_finite_narrowness_path_improvement/TypicalGroups.lean. -/

/-! Typical groups retain their original prior and reference weights.
Deletion costs are charged before group normalization. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Finset Set
open scoped ENNReal Classical

theorem original_prior_typical_group_selection
    {X Y Γ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Γ]
    [DecidableEq Γ] [MeasurableSingletonClass Γ]
    (ν : Measure X) [IsFiniteMeasure ν] (μ : Measure Y) [IsFiniteMeasure μ]
    (prior : X → Γ) (current : Y → Γ) (hprior : Measurable prior) (hcurrent : Measurable current)
    (H : Finset Γ) (hνcover : ∀ᵐ x ∂ν, prior x ∈ H)
    (hμcover : ∀ᵐ y ∂μ, current y ∈ H)
    (W : Γ → ℝ) (K B L₀ L₁ : ℝ) (hW : ∀ g, 0 ≤ W g)
    (hK : 0 ≤ K) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hbudget : ∑ g ∈ H, W g ≤ B)
    (hcap : ∀ g, μ.real (current ⁻¹' {g}) ≤ K * W g) :
    ∃ G : Finset Γ, G ⊆ H ∧
      (∀ g ∈ G, 0 < W g ∧
        1 / L₀ ≤ μ.real (current ⁻¹' {g}) / W g ∧
        μ.real (current ⁻¹' {g}) / W g ≤ K ∧
        ν.real (prior ⁻¹' {g}) / W g ≤ K * L₁) ∧
      μ {y | current y ∉ G} ≤ ENNReal.ofReal (B / L₀ + ν.real Set.univ / L₁) := by
  let m := fun g => μ.real (current ⁻¹' {g})
  let n := fun g => ν.real (prior ⁻¹' {g})
  let G := H.filter (fun g => 0 < m g ∧ W g / L₀ ≤ m g ∧ n g / L₁ ≤ m g)
  have hm (g : Γ) : 0 ≤ m g := ENNReal.toReal_nonneg
  have hn (g : Γ) : 0 ≤ n g := ENNReal.toReal_nonneg
  refine ⟨G, Finset.filter_subset _ _, ?_, ?_⟩
  · intro g hg
    obtain ⟨hmg, hmgW, hmgν⟩ := (Finset.mem_filter.mp hg).2
    have hWpos : 0 < W g := by
      by_contra hnot
      have hz : W g = 0 := le_antisymm (le_of_not_gt hnot) (hW g)
      have hc := hcap g
      rw [hz, mul_zero] at hc
      exact not_lt_of_ge hc hmg
    refine ⟨hWpos, ?_, (div_le_iff₀ hWpos).mpr (hcap g), ?_⟩
    · exact (div_le_div_iff₀ hL₀ hWpos).mpr
        (by simpa only [one_mul] using (div_le_iff₀ hL₀).mp hmgW)
    · apply (div_le_iff₀ hWpos).mpr
      calc
        _ ≤ m g * L₁ := (div_le_iff₀ hL₁).mp hmgν
        _ ≤ (K * W g) * L₁ := mul_le_mul_of_nonneg_right (hcap g) hL₁.le
        _ = _ := by ring
  · have hcost (g : Γ) : 0 ≤ W g / L₀ + n g / L₁ :=
      add_nonneg (div_nonneg (hW g) hL₀.le) (div_nonneg (hn g) hL₁.le)
    have hbad (g : Γ) (hgH : g ∈ H) (hg : g ∉ G) : m g ≤ W g / L₀ + n g / L₁ := by
      by_cases hmg : 0 < m g
      swap
      · have hz : m g = 0 := le_antisymm (le_of_not_gt hmg) (hm g)
        rw [hz]
        exact hcost g
      by_cases hw : W g / L₀ ≤ m g
      · have hn' : m g < n g / L₁ := lt_of_not_ge (by
          intro hv
          exact hg (Finset.mem_filter.mpr ⟨hgH, hmg, hw, hv⟩))
        linarith [div_nonneg (hW g) hL₀.le]
      · have hw' : m g < W g / L₀ := lt_of_not_ge hw
        linarith [div_nonneg (hn g) hL₁.le]
    have hsumν : ∑ g ∈ H, n g = ν.real Set.univ := by
      have hh := sum_measureReal_preimage_singleton (μ := ν) H
        (fun g _ => hprior (measurableSet_singleton g))
      refine hh.trans ?_
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hνcover] with x hx
      simp only [Set.mem_preimage, Finset.mem_coe, hx, Set.mem_univ]
    have hsumm : (∑ g ∈ H.filter (fun g => g ∉ G), m g) =
        μ.real {y | current y ∉ G} := by
      have hh := sum_measureReal_preimage_singleton (μ := μ) (H.filter (fun g => g ∉ G))
        (fun g _ => hcurrent (measurableSet_singleton g))
      refine hh.trans ?_
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hμcover] with y hy
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, hy, true_and,
        Set.mem_ofPred_eq]
    have hmass : μ.real {y | current y ∉ G} ≤ B / L₀ + ν.real Set.univ / L₁ := by
      rw [← hsumm]
      calc
        _ ≤ ∑ g ∈ H.filter (fun g => g ∉ G), (W g / L₀ + n g / L₁) :=
          Finset.sum_le_sum (fun g hg => hbad g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2)
        _ ≤ ∑ g ∈ H, (W g / L₀ + n g / L₁) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun g _ _ => hcost g)
        _ = (∑ g ∈ H, W g) / L₀ + (∑ g ∈ H, n g) / L₁ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
        _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hbudget hL₀.le)
          (by rw [hsumν])
    have hh := ENNReal.ofReal_le_ofReal hmass
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hh

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
