import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

/-- A positive integrable function has a positive average, and subtracting that
average gives the compatibility condition for the Poisson equation. -/
lemma positive_average_and_centered_integral
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ] [NeZero μ]
    (K : M → ℝ) (hK : Integrable K μ) (hpos : ∀ x, 0 < K x) :
    let k := (∫ x, K x ∂μ) / μ.real Set.univ
    0 < k ∧ Integrable (fun x ↦ K x - k) μ ∧ ∫ x, (K x - k) ∂μ = 0 := by
  dsimp only
  have hmass : 0 < μ.real Set.univ := measureReal_univ_pos
  have hsupport : Function.support K = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hpos x).ne'
  have hint : 0 < ∫ x, K x ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hK).mpr (by
      rw [hsupport]
      exact Measure.measure_univ_pos.mpr (NeZero.ne μ))
  refine ⟨div_pos hint hmass, hK.sub (integrable_const _), ?_⟩
  rw [integral_sub hK (integrable_const _), integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring

end Submission.Obl.SphereFlow__surface_poisson_normalization
