-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/WeightedSeries.lean. Namespace and imports adapted.
import Mathlib

open Finset Filter
open scoped BigOperators Topology

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

/-- A uniform summable coefficient majorant bounds every pairing by a
weighted sum of squared common-mode pairings. -/
theorem norm_sq_hasSum_le_weighted {I : Type*}
    (w : I → ℝ) (b z : I → ℂ) (F : ℂ) {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, ‖b i‖ ≤ C * w i)
    (hws : Summable w) (hEs : Summable (fun i => w i * ‖z i‖ ^ 2))
    (hsum : HasSum (fun i => b i * z i) F) :
    ‖F‖ ^ 2 ≤ C ^ 2 * (∑' i, w i) * ∑' i, w i * ‖z i‖ ^ 2 := by
  classical
  have hpart (s : Finset I) : ‖∑ i ∈ s, b i * z i‖ ^ 2 ≤
      C ^ 2 * (∑' i, w i) * ∑' i, w i * ‖z i‖ ^ 2 := by
    have hnorm : ‖∑ i ∈ s, b i * z i‖ ≤ C * ∑ i ∈ s, w i * ‖z i‖ := by
      calc
        _ ≤ ∑ i ∈ s, ‖b i * z i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ s, C * w i * ‖z i‖ :=
          sum_le_sum (fun i hi => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))
        _ = _ := by simp only [mul_sum, mul_assoc]
    have hcs : (∑ i ∈ s, w i * ‖z i‖) ^ 2 ≤
        (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖z i‖ ^ 2 := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (fun i hi => hw i) (fun i hi => mul_nonneg (hw i) (sq_nonneg _))
      intro i hi
      exact le_of_eq (by ring)
    calc
      _ ≤ (C * ∑ i ∈ s, w i * ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = C ^ 2 * (∑ i ∈ s, w i * ‖z i‖) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ ≤ C ^ 2 * ((∑' i, w i) * ∑' i, w i * ‖z i‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        exact mul_le_mul (hws.sum_le_tsum s (fun i hi => hw i))
          (hEs.sum_le_tsum s (fun i hi => mul_nonneg (hw i) (sq_nonneg _)))
          (sum_nonneg (fun i hi => mul_nonneg (hw i) (sq_nonneg _)))
          (tsum_nonneg hw)
      _ = _ := by ring
  have hlim : Tendsto (fun s : Finset I => ‖∑ i ∈ s, b i * z i‖ ^ 2) atTop (𝓝 (‖F‖ ^ 2)) :=
    ((show Tendsto (fun s : Finset I => ∑ i ∈ s, b i * z i) atTop (𝓝 F) from hsum).norm).pow 2
  exact le_of_tendsto hlim (Eventually.of_forall hpart)

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
