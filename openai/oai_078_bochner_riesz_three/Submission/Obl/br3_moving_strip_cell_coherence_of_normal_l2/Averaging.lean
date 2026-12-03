-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/SamplingAverage.lean. Namespace and imports adapted.
import Mathlib

open Set MeasureTheory
open scoped BigOperators

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

/-- Local averaging followed by a literal finite overlap bound. -/
theorem sum_samples_le_of_local_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {m : ℕ} (box : Fin m → Set α) (q : Fin m → ℝ)
    (E : α → ℝ) {v C N : ℝ}
    (hbox : ∀ i, MeasurableSet (box i)) (hfin : ∀ i, μ (box i) ≠ ⊤)
    (hvol : ∀ i, (μ (box i)).toReal = v) (hC : 0 ≤ C)
    (hE : Integrable E μ) (hE0 : ∀ x, 0 ≤ E x)
    (hlocal : ∀ i x, x ∈ box i → q i ≤ C * E x)
    (hoverlap : ∀ x, ∑ i, (box i).indicator (fun _ => (1 : ℝ)) x ≤ N) :
    v * ∑ i, q i ≤ C * N * ∫ x, E x ∂μ := by
  have htest (i : Fin m) : v * q i ≤ C * ∫ x in box i, E x ∂μ := by
    calc
      _ = ∫ x in box i, q i ∂μ := by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol i]
      _ ≤ ∫ x in box i, C * E x ∂μ := by
        apply integral_mono_ae (show IntegrableOn (fun _ : α => q i) (box i) μ from integrableOn_const (hfin i)) (hE.const_mul C).restrict
        exact (ae_restrict_iff' (hbox i)).mpr (Filter.Eventually.of_forall (hlocal i))
      _ = _ := integral_const_mul C E
  have hi (i : Fin m) : Integrable ((box i).indicator E) μ := hE.indicator (hbox i)
  have hsum : ∑ i, ∫ x in box i, E x ∂μ =
      ∫ x, (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) * E x ∂μ := by
    simp_rw [← integral_indicator (hbox _)]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change ∑ i, (box i).indicator E x = (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) * E x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hx : x ∈ box i
      · simp only [Set.indicator_of_mem hx, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
  have hbound : (∫ x, (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) * E x ∂μ) ≤
      N * ∫ x, E x ∂μ := by
    rw [← integral_const_mul]
    have hsumInt := integrable_finsetSum Finset.univ (fun i _ => hi i)
    have hid : (fun x => (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) * E x) =
        fun x => ∑ i, (box i).indicator E x := by
      funext x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hx : x ∈ box i
      · simp only [Set.indicator_of_mem hx, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    have hInt : Integrable (fun x => (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) * E x) μ := by
      rw [hid]
      exact hsumInt
    apply integral_mono hInt (hE.const_mul N)
    intro x
    exact mul_le_mul_of_nonneg_right (hoverlap x) (hE0 x)
  calc
    _ = ∑ i, v * q i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, C * ∫ x in box i, E x ∂μ := Finset.sum_le_sum (fun i _ => htest i)
    _ = C * ∫ x, (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) * E x ∂μ := by
      rw [← Finset.mul_sum, hsum]
    _ ≤ C * (N * ∫ x, E x ∂μ) := mul_le_mul_of_nonneg_left hbound hC
    _ = _ := by ring


end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
