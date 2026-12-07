/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/ScaleBudget.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part22
import Submission.Obl.br3_weighted_graph_separation.Scales

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

namespace Pruning

/-- The predecessor inequality in the frozen statement bounds the total
number of block levels by the logarithmic precision. -/
theorem block_depth_le_log_gen {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) {N n : ℕ}
    (hN : 0 < N) (hprev : ρ / C < 1 / (2 : ℝ) ^ (N * (n - 1))) :
    (n : ℝ) + 1 ≤ Real.log (C / ρ) / Real.log 2 + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_lt_log (by positivity : 0 < ρ / C) hprev
  rw [Real.log_div hρ.ne' hC.ne', one_div, Real.log_inv, Real.log_pow] at hl
  have hmul : n - 1 ≤ N * (n - 1) := by
    calc
      _ = 1 * (n - 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hN
  have hnm : n ≤ (n - 1) + 1 := by omega
  have hmul' : ((n - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (n - 1 : ℕ) := by
    exact_mod_cast hmul
  have hnm' : (n : ℝ) ≤ (n - 1 : ℕ) + 1 := by exact_mod_cast hnm
  have hcast : ((N * (n - 1) : ℕ) : ℝ) = (N : ℝ) * (n - 1 : ℕ) := by norm_cast
  rw [hcast] at hl
  have hlog : Real.log (C / ρ) = Real.log C - Real.log ρ :=
    Real.log_div hC.ne' hρ.ne'
  apply (mul_le_mul_iff_right₀ hlog2).mp
  have heq : Real.log 2 * (Real.log (C / ρ) / Real.log 2 + 2) =
      Real.log (C / ρ) + 2 * Real.log 2 := by field_simp
  rw [heq]
  rw [hlog]
  nlinarith

/-- The frozen predecessor inequality gives the usual four-unit budget. -/
theorem block_depth_le_log {ρ : ℝ} (hρ : 0 < ρ) {N n : ℕ}
    (hN : 0 < N) (hprev : ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1))) :
    (n : ℝ) + 1 ≤ Real.log (4 / ρ) / Real.log 2 + 2 :=
  block_depth_le_log_gen hρ (by norm_num) hN hprev

/-- The number of prefixes is absorbed by any positive incidence-loss
power. The threshold is uniform in the positive block length. -/
theorem exists_prefix_loss_budget_gen (B : ℝ) (hB : 1 ≤ B) {τ : ℝ} (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ N n : ℕ, 0 < N → ρ / B < 1 / (2 : ℝ) ^ (N * (n - 1)) →
        ((n : ℝ) + 1) * ρ ^ τ ≤ 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 2 + (Real.log 2)⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨D₁, hD₁, hlog⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain.logarithm_power_bound
      hB (by positivity : 0 < τ / 2)
  obtain ⟨D₂, hD₂, hsmall⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (by positivity : 0 < τ / 2) (show 0 < 2 * C by positivity)
  refine ⟨min D₁ D₂, lt_min hD₁ hD₂, ?_⟩
  intro ρ hρ hρD hρ1 N n hN hprev
  have hL : 0 ≤ Real.log (B / ρ) := Real.log_nonneg (by
    apply (le_div_iff₀ hρ).mpr
    linarith)
  have hdepth := block_depth_le_log_gen hρ (lt_of_lt_of_le zero_lt_one hB) hN hprev
  have hfactor : (n : ℝ) + 1 ≤ C * (1 + Real.log (B / ρ)) := by
    calc
      _ ≤ Real.log (B / ρ) / Real.log 2 + 2 := hdepth
      _ ≤ _ := by dsimp [C]; rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hlog2]
  have hlog' := hlog ρ hρ hρ1.le (hρD.trans_le (min_le_left _ _)).le
  have hsmall' := hsmall ρ hρ (hρD.trans_le (min_le_right _ _))
  calc
    _ ≤ (C * (1 + Real.log (B / ρ))) * ρ ^ τ :=
      mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hρ.le _)
    _ ≤ (C * ρ ^ (-(τ / 2))) * ρ ^ τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hC.le)
        (Real.rpow_nonneg hρ.le _)
    _ = C * ρ ^ (τ / 2) := by
      rw [mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring
    _ ≤ _ := by linarith

/-- The original prefix budget is the fixed-denominator specialization. -/
theorem exists_prefix_loss_budget {τ : ℝ} (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ N n : ℕ, 0 < N → ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
        ((n : ℝ) + 1) * ρ ^ τ ≤ 1 / 2 :=
  exists_prefix_loss_budget_gen 4 (by norm_num) hτ

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
