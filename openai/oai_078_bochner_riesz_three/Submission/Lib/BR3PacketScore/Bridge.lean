/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.ScoreLogSum
import Submission.Lib.BR3PacketFinite.Information

/-!
# Table scores in the entropy API

The table form `packetScoreNat` of the packet score agrees with the
random-variable entropies of the accepted `BR3PacketFinite.Information` API
(x0111) on the table measure of the joint law:

  `packetScoreNat p m wt ℓ = H(O) + ½ H(O | D) + (3/2) 𝔼 log m + (ℓ/2) 𝔼 w`.

This lets the chain rules of that API (and `contributor_score_le`) be applied to
the table scores of `ScoreLogSum`, `ScoreSplit` and `LabelSplit`.
-/

open MeasureTheory Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketScore

variable {O D : Type*} [Fintype O] [Fintype D]
  [MeasurableSpace O] [MeasurableSpace D] [MeasurableSingletonClass O]
  [MeasurableSingletonClass D]

/-- The joint table as a function on pairs. -/
def pairTable (p : O → D → ℝ) (x : O × D) : ℝ := p x.1 x.2

omit [MeasurableSpace O] [MeasurableSpace D] [MeasurableSingletonClass O]
  [MeasurableSingletonClass D] in
theorem sum_pairTable (p : O → D → ℝ) (F : O × D → ℝ) :
    ∑ x, pairTable p x * F x = ∑ o, ∑ d, p o d * F (o, d) := by
  rw [Fintype.sum_prod_type]
  rfl

/-- **Bridge.** The table score in entropy form. -/
theorem packetScoreNat_eq_pairEntropy (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hsum : ∑ o, ∑ d, p o d = 1) (m : O → ℝ) (wt : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m wt ℓ =
      entropy (tableMeasure (pairTable p)) (fun x : O × D => x.1) +
      (1 / 2 : ℝ) * conditional (tableMeasure (pairTable p))
        (fun x : O × D => x.1) (fun x : O × D => x.2) +
      (3 / 2 : ℝ) * (∑ o, ∑ d, p o d * Real.log (m o)) +
      (ℓ / 2) * ∑ o, ∑ d, p o d * wt d := by
  classical
  have hpt : ∀ x, 0 ≤ pairTable p x := fun x => hp x.1 x.2
  have hptsum : ∑ x, pairTable p x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hsum
  -- the three marginals
  have hrow : ∀ o, fiberMass (pairTable p) (fun x : O × D => x.1) o = rowMass p o := by
    intro o
    unfold fiberMass rowMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · simp [pairTable]
    · intro o' _ ho'
      simp [ho']
    · simp
  have hcol : ∀ d, fiberMass (pairTable p) (fun x : O × D => x.2) d = colMass p d := by
    intro d
    unfold fiberMass colMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro o _
    rw [Finset.sum_eq_single d]
    · simp [pairTable]
    · intro d' _ hd'
      simp [hd']
    · simp
  have hpair : ∀ o d, fiberMass (pairTable p) (fun x : O × D => (x.1, x.2)) (o, d) = p o d := by
    intro o d
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single d]
      · simp [pairTable]
      · intro d' _ hd'
        simp [hd']
      · simp
    · intro o' _ ho'
      apply Finset.sum_eq_zero
      intro d' _
      simp [ho']
    · simp
  rw [entropy_table_expectation (pairTable p) hpt hptsum,
    conditional_table_eq_sum (pairTable p) hpt hptsum]
  rw [sum_pairTable p (fun x => Real.log (fiberMass (pairTable p) (fun x : O × D => x.1) x.1)),
    sum_pairTable p (fun x => Real.log (fiberMass (pairTable p) (fun x : O × D => x.2) x.2) -
      Real.log (fiberMass (pairTable p) (fun x : O × D => (x.1, x.2)) (x.1, x.2)))]
  simp only [hrow, hcol, hpair]
  unfold packetScoreNat obsLogSum condLogSum
  have hobs : ∑ o, rowMass p o * (Real.log (m o) - Real.log (rowMass p o)) =
      ∑ o, ∑ d, p o d * Real.log (m o) - ∑ o, ∑ d, p o d * Real.log (rowMass p o) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.sum_sub_distrib, rowMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hcond : ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (p o d / colMass p d)) =
      ∑ o, ∑ d, p o d * Real.log (m o) +
        ∑ o, ∑ d, p o d * (Real.log (colMass p d) - Real.log (p o d)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rcases (hp o d).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · have hc : 0 < colMass p d :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun o' _ => hp o' d) (Finset.mem_univ o))
      rw [Real.log_div hpos.ne' hc.ne']
      ring
  rw [hobs, hcond]
  ring

end Submission.Lib.BR3PacketScore
