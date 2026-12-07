/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.ScoreLogSum

/-!
# The packet score in the spelled-out form of the frozen statements

The frozen statements of o110 (`br3_packet_preliminary_rate`) and its siblings
write the packet score of a table `q` on observations × aperture labels as

  `∑ᵢ negMulLog (∑ⱼ qᵢⱼ) + ½ ∑ᵢⱼ qᵢⱼ log ((∑ₗ qₗⱼ) / qᵢⱼ)
     + (3/2) ∑ᵢⱼ qᵢⱼ log ωᵢ + (ℓ/2) ∑ᵢⱼ qᵢⱼ wⱼ`.

For a nonnegative table this is exactly `packetScoreNat q ω w ℓ`, so the score
calculus (coarsening, splits, contributor chain, the bounds of Prop 9.6 and
Lemma 10.3) applies to it verbatim.
-/

namespace Submission.Lib.BR3PacketScore

variable {O D : Type*} [Fintype O] [Fintype D]

/-- **The frozen spelling of the packet score.** -/
theorem packetScoreNat_eq_frozen (q : O → D → ℝ) (hq : ∀ o d, 0 ≤ q o d) (ω : O → ℝ)
    (wt : D → ℝ) (ℓ : ℝ) :
    packetScoreNat q ω wt ℓ =
      (∑ i, Real.negMulLog (∑ j, q i j)) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j)) +
      (3 / 2 : ℝ) * (∑ i, ∑ j, q i j * Real.log (ω i)) +
      (ℓ / 2) * (∑ i, ∑ j, q i j * wt j) := by
  unfold packetScoreNat obsLogSum condLogSum
  have hobs : ∑ o, rowMass q o * (Real.log (ω o) - Real.log (rowMass q o)) =
      (∑ i, Real.negMulLog (∑ j, q i j)) + ∑ i, ∑ j, q i j * Real.log (ω i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.sum_mul, Real.negMulLog]
    unfold rowMass
    ring
  have hcond : ∑ o, ∑ d, q o d * (Real.log (ω o) - Real.log (q o d / colMass q d)) =
      (∑ i, ∑ j, q i j * Real.log (ω i)) +
        ∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rcases (hq o d).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · have hc : 0 < colMass q d :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun o' _ => hq o' d) (Finset.mem_univ o))
      unfold colMass at hc ⊢
      rw [Real.log_div hpos.ne' hc.ne', Real.log_div hc.ne' hpos.ne']
      ring
  rw [hobs, hcond]
  ring

end Submission.Lib.BR3PacketScore
