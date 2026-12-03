import Mathlib

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set
open scoped ENNReal

/-- A pointwise trajectory bound may be imposed on the prior when the original
current law already carries it almost everywhere. The current law is unchanged. -/
theorem dominated_product_restrict_prior {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ))
    (G : Set α) (hG : MeasurableSet G) (A : ℝ≥0∞)
    (hdom : μ ≤ A • (ν.prod volume)) (hfull : ∀ᵐ p ∂μ, p.1 ∈ G) :
    μ ≤ A • ((ν.restrict G).prod volume) := by
  apply Measure.le_iff.mpr
  intro E hE
  have heq : μ E = μ (E ∩ (G ×ˢ univ)) := by
    apply measure_congr
    filter_upwards [hfull] with p hp
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, hp, and_self, and_true]
  calc
    _ = μ (E ∩ (G ×ˢ univ)) := heq
    _ ≤ (A • (ν.prod volume)) (E ∩ (G ×ˢ univ)) := hdom _
    _ = _ := by
      rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_prod_eq_prod_univ,
        Measure.restrict_apply hE]

/-- An original-prior almost-everywhere trajectory property lifts to every
incidence law dominated by that prior times Lebesgue time. -/
theorem ae_trajectory_of_dominated_product {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SFinite ν] (μ : Measure (α × ℝ))
    (G : Set α) (hG : MeasurableSet G) (A : ℝ≥0∞)
    (hdom : μ ≤ A • (ν.prod volume)) (hfull : ∀ᵐ l ∂ν, l ∈ G) :
    ∀ᵐ p ∂μ, p.1 ∈ G := by
  apply (Measure.absolutelyContinuous_of_le_smul hdom).ae_le
  apply (Measure.ae_prod_iff_ae_ae (hG.preimage measurable_fst)).mpr
  filter_upwards [hfull] with l hl
  exact Filter.Eventually.of_forall fun _ => hl

end Submission.Obl.k4_critical_derivative_evaluation_lists
