import Submission.Obl.k4_subcritical_corrected_scalar_charts.BlockSignal

namespace Submission.Obl.k4_horizontal_strict_parameter_step

open MeasureTheory Set
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split (I)
open Submission.Obl.k4_subcritical_corrected_scalar_charts

noncomputable section

/-- Assemble the selected native rows on the original closed dyadic time blocks,
then clip the null exceptional endpoints to retain an everywhere bound. -/
def boundedBlockRow (T : ℕ) (M : ℝ)
    (row : Fin (2 ^ T) → ℝ → Fin 2 → ℝ) (t : ℝ) (e : Fin 2) : ℝ :=
  max (-M) (min M (blockSignal T (fun j u => row j u e) t))

theorem measurable_boundedBlockRow (T : ℕ) (M : ℝ)
    (row : Fin (2 ^ T) → ℝ → Fin 2 → ℝ) (hm : ∀ j, Measurable (row j)) :
    Measurable (boundedBlockRow T M row) := by
  apply Measurable.of_eval
  intro e
  have hs := measurable_blockSignal T (fun j u => row j u e)
    (fun j => (measurable_pi_apply e).comp (hm j))
  exact measurable_const.max (measurable_const.min hs)

theorem boundedBlockRow_bound (T : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (row : Fin (2 ^ T) → ℝ → Fin 2 → ℝ) (t : ℝ) (e : Fin 2) :
    |boundedBlockRow T M row t e| ≤ M := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The bounded time-only row agrees with each selected native row almost
everywhere under the unchanged product-dominated original law. -/
theorem boundedBlockRow_eq_row_ae {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ))
    (C : ENNReal) (hdom : μ ≤ C • (ν.prod volume))
    (T : ℕ) (M : ℝ) (row : Fin (2 ^ T) → ℝ → Fin 2 → ℝ)
    (hbound : ∀ j t, t ∈ I T j → ∀ e, |row j t e| ≤ M) :
    ∀ᵐ p ∂μ, ∀ j, p.2 ∈ I T j → boundedBlockRow T M row p.2 = row j p.2 := by
  have heq : ∀ e : Fin 2, ∀ᵐ p ∂μ, ∀ j, p.2 ∈ I T j →
      blockSignal T (fun j u => row j u e) p.2 = row j p.2 e :=
    fun e => blockSignal_eq_row_ae ν μ C hdom T (fun j u => row j u e)
  filter_upwards [ae_all_iff.mpr heq] with p hp j ht
  funext e
  have hb := abs_le.mp (hbound j p.2 ht e)
  simp only [boundedBlockRow, hp e j ht, min_eq_right hb.2, max_eq_right hb.1]

end

end Submission.Obl.k4_horizontal_strict_parameter_step
