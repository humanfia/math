-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/SamplingAverage.lean. Namespace and imports adapted.
import Mathlib

open Set MeasureTheory
open scoped BigOperators

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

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

/-- A summable family of uniformly bounded nonnegative mode energies may
be integrated term by term on a finite output region. -/
theorem integral_weighted_modes_le {α β : Type*} [MeasurableSpace α] [Countable β]
    (μ : Measure α) [IsFiniteMeasure μ] (w : β → ℝ) (G : β → α → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hws : Summable w) {B H : ℝ}
    (hm : ∀ n, Measurable (G n)) (hG : ∀ n x, 0 ≤ G n x ∧ G n x ≤ B)
    (hInt : ∀ n, ∫ x, G n x ∂μ ≤ H) :
    Integrable (fun x => ∑' n, w n * G n x) μ ∧
      (∫ x, ∑' n, w n * G n x ∂μ) ≤ (∑' n, w n) * H := by
  have hGi (n : β) : Integrable (G n) μ := by
    apply (integrable_const B).mono' (hm n).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hG n x).1]; exact (hG n x).2
  have hsum (x : α) : Summable (fun n => w n * G n x) :=
    (hws.mul_right B).of_nonneg_of_le (fun n => mul_nonneg (hw n) (hG n x).1)
      (fun n => mul_le_mul_of_nonneg_left (hG n x).2 (hw n))
  have hE0 (x : α) : 0 ≤ ∑' n, w n * G n x :=
    tsum_nonneg (fun n => mul_nonneg (hw n) (hG n x).1)
  have hEb (x : α) : (∑' n, w n * G n x) ≤ (∑' n, w n) * B := by
    rw [← tsum_mul_right]
    exact (hsum x).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hG n x).2 (hw n)) (hws.mul_right B)
  have hEi : Integrable (fun x => ∑' n, w n * G n x) μ := by
    apply (integrable_const ((∑' n, w n) * B)).mono'
      (Measurable.tsum (fun n => measurable_const.mul (hm n))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖∑' n, w n * G n x‖ ≤ _
      rw [Real.norm_of_nonneg (hE0 x)]
      exact hEb x
  have hFi (n : β) : Integrable (fun x => w n * G n x) μ := (hGi n).const_mul (w n)
  have hFsum : Summable (fun n => ∫ x, ‖w n * G n x‖ ∂μ) := by
    apply (hws.mul_right (B * (μ Set.univ).toReal)).of_nonneg_of_le
      (fun n => integral_nonneg (fun x => norm_nonneg _))
    intro n
    calc
      _ ≤ ∫ _x : α, w n * B ∂μ := by
        apply integral_mono (hFi n).norm (integrable_const _)
        intro x
        change ‖w n * G n x‖ ≤ w n * B
        rw [Real.norm_of_nonneg (mul_nonneg (hw n) (hG n x).1)]
        exact mul_le_mul_of_nonneg_left (hG n x).2 (hw n)
      _ = w n * (B * (μ Set.univ).toReal) := by rw [integral_const, smul_eq_mul, Measure.real]; ring
  have hs := hasSum_integral_of_summable_integral_norm hFi hFsum
  refine ⟨hEi, ?_⟩
  rw [← hs.tsum_eq, ← tsum_mul_right]
  apply hs.summable.tsum_le_tsum _ (hws.mul_right H)
  intro n
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hInt n) (hw n)

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
