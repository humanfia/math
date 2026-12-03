/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketScore.ScoreLogSum

/-!
# The log-sum bound for packet scores from total and cap masses

For any law `p` on (observation, aperture label) supported where the masses are
positive, the two log-sum inequalities
`H(O) + 𝔼 log m ≤ log M_tot` and `H(O | D) + 𝔼 log m ≤ 𝔼 log M_D`
give

  `ℓ P ≤ log M_tot + ½ ∑_d P(D = d) (log M_d + ℓ w(d))`,

where `M_tot` bounds the total mass and `M_d` the mass of the observations
compatible with `d`.  This is the root-score estimate of Proposition 9.5 and of
§12.1 (with `M_d ≤ C ε^{a+b}` it gives `K_0 ≤ log_{1/ε} |F| + C/ℓ`).
-/

namespace Submission.Lib.BR3PacketScore

open Finset

variable {O D : Type*} [Fintype O] [Fintype D]

/-- **Root/endpoint log-sum score bound.** -/
theorem packetScoreNat_le_mass_bounds (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hsum : ∑ o, ∑ d, p o d = 1) (m : O → ℝ) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) (wt : D → ℝ) (ℓ : ℝ)
    {Mtot : ℝ} (hMtot : ∑ o, m o ≤ Mtot) (Mcap : D → ℝ)
    (hMcap : ∀ d, ∑ o, (if 0 < p o d then m o else 0) ≤ Mcap d) :
    packetScoreNat p m wt ℓ ≤
      Real.log Mtot + (1 / 2 : ℝ) * ∑ d, colMass p d * (Real.log (Mcap d) + ℓ * wt d) := by
  classical
  -- the unconditional log-sum
  have hrow_nn : ∀ o, 0 ≤ rowMass p o := fun o => Finset.sum_nonneg fun d _ => hp o d
  have hrow_sum : ∑ o, rowMass p o = 1 := hsum
  have hrowpos : ∀ o, 0 < rowMass p o → 0 < m o := by
    intro o ho
    obtain ⟨d, _, hd⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => hp o d)).mp ho
    exact hpos o d hd
  have hO : obsLogSum p m ≤ Real.log Mtot :=
    Submission.Lib.BR3Packet.finite_log_sum_le_log_bound Finset.univ (rowMass p) m
      (fun o _ => hrow_nn o) hrow_sum (fun o _ => hm o) (fun o _ ho => hrowpos o ho) hMtot
  -- the conditional log-sum, one aperture label at a time
  have hcol_nn : ∀ d, 0 ≤ colMass p d := fun d => Finset.sum_nonneg fun o _ => hp o d
  have hC : condLogSum p m ≤ ∑ d, colMass p d * Real.log (Mcap d) := by
    unfold condLogSum
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro d _
    rcases (hcol_nn d).eq_or_lt with h0 | hc
    · -- an empty column contributes nothing
      have hzero : ∀ o, p o d = 0 := by
        intro o
        have hle : p o d ≤ colMass p d :=
          Finset.single_le_sum (fun o' _ => hp o' d) (Finset.mem_univ o)
        rw [← h0] at hle
        exact le_antisymm hle (hp o d)
      rw [← h0, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro o _
      rw [hzero o, zero_mul]
    · -- Gibbs for the conditional law `p(·, d) / P(d)` with weights `m` on the support
      set q : O → ℝ := fun o => p o d / colMass p d with hqdef
      have hq_nn : ∀ o, 0 ≤ q o := fun o => div_nonneg (hp o d) hc.le
      have hq_sum : ∑ o, q o = 1 := by
        simp only [hqdef, ← Finset.sum_div]
        exact div_self hc.ne'
      set w' : O → ℝ := fun o => if 0 < p o d then m o else 0 with hw'def
      have hw'_nn : ∀ o, 0 ≤ w' o := fun o => by
        simp only [hw'def]
        split_ifs
        · exact hm o
        · exact le_rfl
      have hw'pos : ∀ o, 0 < q o → 0 < w' o := by
        intro o hqo
        have hpo : 0 < p o d := by
          by_contra hneg
          have : p o d = 0 := le_antisymm (not_lt.mp hneg) (hp o d)
          simp [hqdef, this] at hqo
        simp only [hw'def, if_pos hpo]
        exact hpos o d hpo
      have hG := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound Finset.univ q w'
        (fun o _ => hq_nn o) hq_sum (fun o _ => hw'_nn o) (fun o _ ho => hw'pos o ho) (hMcap d)
      -- rescale by `P(d)`
      have hterm : ∀ o, p o d * (Real.log (m o) - Real.log (p o d / colMass p d)) =
          colMass p d * (q o * (Real.log (w' o) - Real.log (q o))) := by
        intro o
        rcases (hp o d).eq_or_lt with h0' | hpo
        · have hq0 : q o = 0 := by simp [hqdef, ← h0']
          rw [hq0, ← h0']
          ring
        · simp only [hqdef, hw'def, if_pos hpo]
          field_simp
      rw [Finset.sum_congr rfl (fun o _ => hterm o), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hG hc.le
  -- the weight term
  have hW : ∑ o, ∑ d, p o d * wt d = ∑ d, colMass p d * wt d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [colMass, Finset.sum_mul]
  unfold packetScoreNat
  rw [hW]
  have hsplit : (1 / 2 : ℝ) * ∑ d, colMass p d * (Real.log (Mcap d) + ℓ * wt d) =
      (1 / 2 : ℝ) * ∑ d, colMass p d * Real.log (Mcap d) +
        (ℓ / 2) * ∑ d, colMass p d * wt d := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsplit]
  linarith

end Submission.Lib.BR3PacketScore
