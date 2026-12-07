import Submission.Obl.k4_horizontal_supercritical_rate_candidates.ChartPartition
import Submission.Lib.K4ReferencePruning

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

open MeasureTheory Set

noncomputable section

def chartPriorCell {α : Type*} (b : α → Fin 6 → ℝ) (D χ : ℝ)
    (q : (ℤ × ℤ) × ℤ) : Set α := {l | chartLabel D χ (b l) = q}

theorem measurableSet_chartPriorCell {α : Type*} [MeasurableSpace α]
    {b : α → Fin 6 → ℝ} (hb : Measurable b) (D χ : ℝ) (q : (ℤ × ℤ) × ℤ) :
    MeasurableSet (chartPriorCell b D χ q) := by
  change MeasurableSet ((fun l => chartLabel D χ (b l)) ⁻¹' {q})
  exact measurable_chartLabel hb D χ (measurableSet_singleton q)

/-- Full original prior weights have total at most one, even if only a
finite subset of the chart labels is under consideration. -/
theorem chart_prior_budget {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (b : α → Fin 6 → ℝ) (hb : Measurable b)
    (D χ : ℝ) (Q : Finset ((ℤ × ℤ) × ℤ)) :
    (∑ q ∈ Q, ν (chartPriorCell b D χ q)) ≤ 1 := by
  change (∑ q ∈ Q, ν ((fun l => chartLabel D χ (b l)) ⁻¹' {q})) ≤ 1
  rw [sum_measure_preimage_singleton Q
    (fun q _ => measurable_chartLabel hb D χ (measurableSet_singleton q))]
  exact (measure_mono (subset_univ _)).trans_eq (measure_univ : ν univ = 1)

/-- One finite-supported reference controls both the unchanged full prior
and the physical chart numerator in a single pruning step. -/
def chartReferenceWeights {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (π : Measure ℝ) (b : α → Fin 6 → ℝ) (D χ K : ℝ)
    (q : (ℤ × ℤ) × ℤ) : ENNReal :=
  if q ∈ chartLabels D χ K then
    ENNReal.ofReal (D ^ 2) * π (Ico ((q.2 : ℝ) * χ) (((q.2 : ℝ) + 1) * χ)) +
      ν (chartPriorCell b D χ q)
  else 0

theorem chart_reference_weights_budget {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (π : Measure ℝ) [IsProbabilityMeasure π]
    (b : α → Fin 6 → ℝ) (hb : Measurable b)
    {D χ K : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) (hχ : 0 < χ) (hK : 1 ≤ K) :
    (∑' q, chartReferenceWeights ν π b D χ K q) ≤ ENNReal.ofReal (49 * K ^ 2) + 1 := by
  let Q := chartLabels D χ K
  have hpal : (∑ q ∈ Q, ENNReal.ofReal (D ^ 2) *
      π (Ico ((q.2 : ℝ) * χ) (((q.2 : ℝ) + 1) * χ))) ≤ ENNReal.ofReal (49 * K ^ 2) := by
    simpa only [Q, chartLabels] using
      chart_reference_budget_ennreal π hD hD1 hχ hK (intervalBins χ 0 K)
  calc
    _ = ∑ q ∈ Q, chartReferenceWeights ν π b D χ K q :=
      tsum_eq_sum (fun q hq => by simp only [chartReferenceWeights, Q] at hq ⊢; simp [hq])
    _ = ∑ q ∈ Q, (ENNReal.ofReal (D ^ 2) *
        π (Ico ((q.2 : ℝ) * χ) (((q.2 : ℝ) + 1) * χ)) + ν (chartPriorCell b D χ q)) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact if_pos hq
    _ = (∑ q ∈ Q, ENNReal.ofReal (D ^ 2) *
        π (Ico ((q.2 : ℝ) * χ) (((q.2 : ℝ) + 1) * χ))) +
        ∑ q ∈ Q, ν (chartPriorCell b D χ q) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add hpal (chart_prior_budget ν b hb D χ Q)

def chartKeep {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (π : Measure ℝ) (μ : Measure (α × ℝ))
    (b : α → Fin 6 → ℝ) (D χ K : ℝ) (δ : ENNReal) : Set (α × ℝ) :=
  Submission.Lib.K4ReferencePruning.referenceKeep μ
    (fun p => chartLabel D χ (b p.1)) (chartReferenceWeights ν π b D χ K) δ

/-- Chart pruning pays the earlier physical and full-prior budgets. No
renormalization of the original direction palette is performed. -/
theorem chart_pruning_mass_budget {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (π : Measure ℝ) [IsProbabilityMeasure π]
    (μ : Measure (α × ℝ)) (b : α → Fin 6 → ℝ) (hb : Measurable b)
    {D χ K : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) (hχ : 0 < χ) (hK : 1 ≤ K)
    (δ : ENNReal) :
    μ univ ≤ (μ.restrict (chartKeep ν π μ b D χ K δ)) univ +
      δ * (ENNReal.ofReal (49 * K ^ 2) + 1) := by
  have hstate : Measurable (fun p : α × ℝ => chartLabel D χ (b p.1)) :=
    (measurable_chartLabel hb D χ).comp measurable_fst
  have h := Submission.Lib.K4ReferencePruning.reference_pruning_mass_budget μ
    (fun p : α × ℝ => chartLabel D χ (b p.1)) hstate (chartReferenceWeights ν π b D χ K) δ
  exact h.trans (add_le_add le_rfl (mul_le_mul' le_rfl
    (chart_reference_weights_budget ν π b hb hD hD1 hχ hK)))

end

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
