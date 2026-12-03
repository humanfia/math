import Submission.Obl.k4_critical_derivative_evaluation_lists.ScaledCover
import Submission.Obl.k4_critical_derivative_evaluation_lists.PriorRestriction

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

/-- Fixed-sample scalar data in original trajectory-prior and current units.
The spacetime support and band estimates are the geometric input; reference
weights and every subsequent restriction remain unnormalized. -/
structure GroupedScalarInput (α Γ : Type*) [MeasurableSpace α] [MeasurableSpace Γ]
    (N K c d : ℝ) where
  prior : Measure α
  current : Measure (α × ℝ)
  prior_finite : IsFiniteMeasure prior
  current_finite : IsFiniteMeasure current
  coefficients : α → Coeff
  coefficients_measurable : Measurable coefficients
  coefficients_bound : ∀ l, ‖coefficients l‖ ≤ K
  group : α → Γ
  group_measurable : Measurable group
  groups : Finset Γ
  prior_groups : ∀ᵐ l ∂prior, group l ∈ groups
  current_groups : ∀ᵐ p ∂current, group p.1 ∈ groups
  weight : Γ → ℝ
  weight_nonneg : ∀ g, 0 ≤ weight g
  weight_budget : ∑ g ∈ groups, weight g ≤ K
  prior_mass : prior.real univ ≤ 1
  current_mass : K⁻¹ ≤ current.real univ
  dominated : current ≤ ENNReal.ofReal K • (prior.prod volume)
  good : Set (α × ℝ)
  good_measurable : MeasurableSet good
  good_window : good ⊆ univ ×ˢ Icc (0 : ℝ) 1
  good_full : current goodᶜ = 0
  support : Γ → Finset (ℤ × ℤ)
  support_card : ∀ g, ((support g).card : ℝ) ≤ K * (N ^ (-c)) ^ (-1 - d)
  support_contains : ∀ p ∈ good,
    (⌊p.2 / N ^ (-c)⌋, ⌊quadratic (coefficients p.1) p.2 / N ^ (-c)⌋) ∈ support (group p.1)
  group_mass : ∀ g, (current.restrict {p | group p.1 = g}).real univ ≤ K * weight g
  band : ∀ g (b : Coeff) (r : ℝ), N ^ (-c) ≤ r →
    (∃ l, coefficients l ∈ Metric.ball b r) →
    (current.restrict {p | group p.1 = g}).real
      {p | |quadratic (coefficients p.1) p.2 - quadratic b p.2| ≤ 3 * r} ≤ K * weight g * r ^ d
  subbin_band : ∀ g (u j : ℤ),
    (current.restrict {p | group p.1 = g ∧ ⌊p.2 / N ^ (-4 * c)⌋ = u}).real
      {p | |quadratic (coefficients p.1) p.2 - N ^ (-c) * (j : ℝ)| ≤
        10 * N ^ (-c) + 3 * K * N ^ (-4 * c)} ≤ K * N ^ (-4 * c) * weight g * (N ^ (-c)) ^ d

namespace GroupedScalarInput

variable {α Γ : Type*} [MeasurableSpace α] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] [Countable Γ] [DecidableEq Γ]
    {N K c d : ℝ} (p : GroupedScalarInput α Γ N K c d)

def priorGroup (g : Γ) : Measure α := p.prior.restrict {l | p.group l = g}
def currentGroup (g : Γ) : Measure (α × ℝ) := p.current.restrict {z | p.group z.1 = g}
def groupGood (g : Γ) : Set (α × ℝ) := p.good ∩ {z | p.group z.1 = g}

theorem currentGroup_domination (g : Γ) :
    p.currentGroup g ≤ ENNReal.ofReal K • ((p.priorGroup g).prod volume) := by
  letI := p.prior_finite
  letI := p.current_finite
  have hG : MeasurableSet {l | p.group l = g} :=
    measurableSet_eq_fun p.group_measurable measurable_const
  have hGc : MeasurableSet {z : α × ℝ | p.group z.1 = g} :=
    measurableSet_eq_fun (p.group_measurable.comp measurable_fst) measurable_const
  apply dominated_product_restrict_prior p.prior (p.currentGroup g) _ hG
    (ENNReal.ofReal K) (Measure.restrict_le_self.trans p.dominated)
  exact ae_restrict_mem hGc

theorem groupGood_measurable (g : Γ) : MeasurableSet (p.groupGood g) :=
  p.good_measurable.inter (measurableSet_eq_fun
    (p.group_measurable.comp measurable_fst) measurable_const)

theorem currentGroup_good_full (g : Γ) : (p.currentGroup g) (p.groupGood g)ᶜ = 0 := by
  have hgood : ∀ᵐ z ∂p.current, z ∈ p.good := by rw [ae_iff]; exact p.good_full
  have hgrp : ∀ᵐ z ∂p.currentGroup g, p.group z.1 = g :=
    ae_restrict_mem (measurableSet_eq_fun (p.group_measurable.comp measurable_fst) measurable_const)
  have hboth : ∀ᵐ z ∂p.currentGroup g, z ∈ p.groupGood g := by
    filter_upwards [ae_mono Measure.restrict_le_self hgood, hgrp] with z hz hg
    exact ⟨hz, hg⟩
  exact ae_iff.mp hboth

end GroupedScalarInput
end
end Submission.Obl.k4_critical_derivative_evaluation_lists
