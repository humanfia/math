import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupedInput
import Submission.Obl.k4_critical_derivative_evaluation_lists.TypicalGroups
import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupCoverAssembly

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal Classical
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

/-- Select typical original groups, cluster in their unchanged reference units,
and sum all cover errors before retaining the original current submeasure. -/
theorem reference_coefficient_groups (d c ε : ℝ)
    (hd : 0 ≤ d) (hd1 : d < 1) (hc : 0 < c) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ K τ : ℝ, 1 ≤ K → 0 < τ → K ≤ N ^ η → K * N ^ τ ≤ N ^ η →
      ∀ (α : Type) (Γ : Type*) [MeasurableSpace α] [MeasurableSpace Γ]
        [MeasurableSingletonClass Γ] [Countable Γ] [DecidableEq Γ]
        (p : GroupedScalarInput α Γ N K c d),
      ∃ (σ : Measure (α × ℝ)) (G : Finset Γ) (C : Γ → Finset (Fin 3 → ℤ)),
        G ⊆ p.groups ∧ (∀ g ∈ G, 0 < p.weight g) ∧ σ ≤ p.current ∧
        p.current univ ≤ σ univ +
          ENNReal.ofReal (K / N ^ τ + p.prior.real univ / N ^ τ) +
          ENNReal.ofReal (N ^ (-η) * ∑ g ∈ G, p.weight g) ∧
        (∀ g, ((C g).card : ℝ) ≤ N ^ (η + c * d + ε)) ∧
        ∀ᵐ z ∂σ, p.group z.1 ∈ G ∧
          coefficientCode (N ^ (-c)) (p.coefficients z.1) ∈ C (p.group z.1) := by
  obtain ⟨η, hη, hηε, N₀, hN₀, hcover⟩ :=
    scalar_weighted_cover_with_reference d c ε hd hd1 hc hε
  refine ⟨η, hη, hηε, N₀, hN₀, ?_⟩
  intro N hN K τ hK hτ hKN hKL α Γ _ _ _ _ _ p
  letI := p.prior_finite
  letI := p.current_finite
  have hNpos : 0 < N := by linarith [hN₀.trans hN]
  have hK0 : 0 ≤ K := by linarith
  have hLpos : 0 < N ^ τ := Real.rpow_pos_of_pos hNpos _
  have hgrp : Measurable (fun z : α × ℝ => p.group z.1) :=
    p.group_measurable.comp measurable_fst
  have hsetCurrent (g : Γ) : (fun z : α × ℝ => p.group z.1) ⁻¹' {g} =
      {z | p.group z.1 = g} := by ext z; simp
  have hsetPrior (g : Γ) : p.group ⁻¹' {g} = {l | p.group l = g} := by ext l; simp
  have hgroupCap (g : Γ) : p.current.real ((fun z : α × ℝ => p.group z.1) ⁻¹' {g}) ≤
      K * p.weight g := by
    rw [hsetCurrent]
    simpa only [measureReal_restrict_apply_univ] using p.group_mass g
  obtain ⟨G, hGsub, hG, hbad⟩ := original_prior_typical_group_selection p.prior p.current
    p.group (fun z : α × ℝ => p.group z.1) p.group_measurable hgrp p.groups
    p.prior_groups p.current_groups p.weight K K (N ^ τ) (N ^ τ) p.weight_nonneg
    hK0 hLpos hLpos p.weight_budget hgroupCap
  have hdiscover (g : Γ) (hg : g ∈ G) :
      ∃ C : Finset (Fin 3 → ℤ), (C.card : ℝ) ≤ N ^ (η + c * d + ε) ∧
        (p.current.restrict {z | p.group z.1 = g}).real
          {z | coefficientCode (N ^ (-c)) (p.coefficients z.1) ∉ C} ≤ N ^ (-η) * p.weight g := by
    have hW : 0 < p.weight g := (hG g hg).1
    letI : IsFiniteMeasure (p.priorGroup g) := by
      dsimp [GroupedScalarInput.priorGroup]
      infer_instance
    letI : IsFiniteMeasure (p.currentGroup g) := by
      dsimp [GroupedScalarInput.currentGroup]
      infer_instance
    have hprior : (p.priorGroup g).real univ ≤ p.weight g * N ^ η := by
      have hh : (p.priorGroup g).real univ / p.weight g ≤ K * N ^ τ := by
        simpa only [GroupedScalarInput.priorGroup, measureReal_restrict_apply_univ, hsetPrior] using (hG g hg).2.2.2
      have hupper := (div_le_iff₀ hW).mp hh
      exact hupper.trans (by nlinarith only [mul_le_mul_of_nonneg_right hKL hW.le])
    have hcurrent : (p.currentGroup g).real univ ≤ p.weight g * N ^ η := by
      exact (p.group_mass g).trans (by nlinarith only [mul_le_mul_of_nonneg_right hKN hW.le])
    have hdom : p.currentGroup g ≤ ENNReal.ofReal (N ^ η) • ((p.priorGroup g).prod volume) := by
      refine (p.currentGroup_domination g).trans (Measure.le_iff.mpr ?_)
      intro U hU
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKN) (zero_le : (0 : ℝ≥0∞) ≤ _)
    obtain ⟨C, hC, herror⟩ := hcover N hN α (p.priorGroup g) (p.currentGroup g)
      p.coefficients (p.groupGood g) (p.support g) (p.weight g) hW p.coefficients_measurable
      (p.groupGood_measurable g) (Set.inter_subset_left.trans p.good_window)
      (p.currentGroup_good_full g) hdom (fun l => (p.coefficients_bound l).trans hKN)
      hprior hcurrent
      ((p.support_card g).trans (mul_le_mul_of_nonneg_right hKN (by positivity)))
      (by
        intro l t hlt
        have hgl : p.group l = g := hlt.2
        simpa only [hgl] using p.support_contains (l, t) hlt.1)
      (by
        intro b r hr hex
        exact (p.band g b r hr hex).trans (by
          have hr0 : 0 ≤ r := (Real.rpow_nonneg hNpos.le _).trans hr
          nlinarith only [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKN hW.le) (Real.rpow_nonneg hr0 d)]))
    exact ⟨C, hC, by simpa only [GroupedScalarInput.currentGroup, mul_comm] using herror⟩
  have hcode : Measurable (fun z : α × ℝ => coefficientCode (N ^ (-c)) (p.coefficients z.1)) :=
    (measurable_coefficientCode _).comp (p.coefficients_measurable.comp measurable_fst)
  obtain ⟨σ, C, hσ, hbudget, hcard, hmem⟩ := finite_group_coefficient_cover p.current
    (fun z : α × ℝ => p.group z.1) hgrp
    (fun z : α × ℝ => coefficientCode (N ^ (-c)) (p.coefficients z.1)) hcode
    G p.weight (N ^ (η + c * d + ε)) (N ^ (-η))
    (K / N ^ τ + p.prior.real univ / N ^ τ)
    (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _) p.weight_nonneg hbad hdiscover
  exact ⟨σ, G, C, hGsub, fun g hg => (hG g hg).1, hσ, hbudget, hcard, hmem⟩

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
