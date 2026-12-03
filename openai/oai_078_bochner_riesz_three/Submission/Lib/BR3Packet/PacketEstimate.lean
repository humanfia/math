/-
Adapted from: here:o023
-/

import Submission.Lib.BR3Packet.Endpoint
import Submission.Lib.BR3Packet.LogSum

/-!
A complete finite interface from a score-growth bound to the restricted L3
estimate. Construction of the packet family and its growth bound are inputs.
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Lib.BR3Packet

/-- The finite endpoint conclusion of Section 12.1, from its score bound. -/
theorem eLpNorm_three_le_of_packet_scores
    {Q I : Type*} [MeasurableSpace Q] {μ : Measure Q}
    (sites : Finset I) (box : I → Set Q) (mass : I → ℝ) (g : Q → ℂ)
    (hg : AEStronglyMeasurable g μ)
    (hbox : ∀ i ∈ sites, MeasurableSet (box i))
    (hcover : ∀ q, g q ≠ 0 → ∃ i ∈ sites, q ∈ box i)
    (hmass : ∀ i ∈ sites, 0 ≤ mass i)
    (htest : ∀ i ∈ sites, ∀ q ∈ box i, ‖g q‖ ^ 3 ≤ mass i ^ ((3 : ℝ) / 2))
    {lam V K loss : ℝ} (hlam : 1 < lam) (hV : 0 < V) (Cv : ℝ≥0∞)
    (hvol : ∀ i ∈ sites, μ (box i) ≤ Cv * ENNReal.ofReal lam ^ (-3 : ℝ))
    (hscore : ∀ p : I → ℝ,
      (∀ i ∈ sites, 0 ≤ p i) → (∑ i ∈ sites, p i = 1) →
      (∀ i ∈ sites, 0 < p i → 0 < mass i) →
      (∑ i ∈ sites, p i * ((3 / 2 : ℝ) * Real.log (mass i) - Real.log (p i))) /
        Real.log lam ≤ Real.log V / Real.log lam + K / Real.log lam + loss) :
    eLpNorm g 3 μ ≤ (Cv * ENNReal.ofReal (Real.exp K)) ^ ((1 : ℝ) / 3) *
      ENNReal.ofReal lam ^ (-1 + loss / 3) * ENNReal.ofReal V ^ ((1 : ℝ) / 3) := by
  have hmoment := endpoint_moment_of_score_bound sites mass hmass hlam hV hscore
  apply eLpNorm_three_le_of_endpoint_growth sites box (fun i => ENNReal.ofReal (mass i))
    g hg hbox hcover ?_ (by linarith) loss Cv (ENNReal.ofReal (Real.exp K))
    (ENNReal.ofReal V) hvol ?_
  · intro i hi q hq
    have h := ENNReal.ofReal_le_ofReal (htest i hi q hq)
    rw [ENNReal.ofReal_rpow_of_nonneg (hmass i hi) (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ENNReal.rpow_ofNat]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h
  · rw [ENNReal.ofReal_rpow_of_pos (by linarith : 0 < lam),
      ← ENNReal.ofReal_mul (Real.exp_pos K).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos K).le
        (Real.rpow_nonneg (by linarith : 0 ≤ lam) _))]
    calc
      _ = ENNReal.ofReal (∑ i ∈ sites, mass i ^ ((3 : ℝ) / 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => Real.rpow_nonneg (hmass i hi) _)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ENNReal.ofReal_rpow_of_nonneg (hmass i hi) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmoment

end Submission.Lib.BR3Packet
