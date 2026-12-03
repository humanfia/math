-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/EightBudgets.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteLayers

namespace Submission.Obl.br3_ren_wang.WeightedChart

/-- Uniform fixed-factor budgets for the eightfold incidence-width
normalization. Its cutoff precedes the old source tolerance and its size. -/
theorem exists_eight_chart_budgets {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 / 64 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ D →
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        (83521 : ℝ) * σ ^ (-η) ≤ (8 * σ) ^ (-(η + τ / 4))) ∧
      ((83521 : ℝ) * (8 * σ) ^ (-(τ / 2)) ≤ σ ^ (-τ)) ∧
      ((83521 : ℝ) * σ ^ τ ≤ (8 * σ) ^ (τ / 2)) ∧
      (∀ C : ℝ, 0 < C → σ ^ (-C) ≤ (8 * σ) ^ (-(2 * C))) := by
  obtain ⟨D₀, hD₀, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := τ / 4) (B := 1 / (83521 * 64)) (by positivity) (by norm_num)
  refine ⟨min D₀ (1 / 64), lt_min hD₀ (by norm_num), min_le_right _ _, ?_⟩
  intro σ hσ hσD
  have hσsmall : σ ≤ 1 / 64 := hσD.trans (min_le_right _ _)
  have hσ1 : σ ≤ 1 := by linarith
  have hσδ : σ ≤ 8 * σ := by linarith
  have hδ : 0 < 8 * σ := by positivity
  have hbudget : (83521 * 64 : ℝ) * σ ^ (τ / 4) ≤ 1 := by
    have hh := hsmall σ hσ (hσD.trans (min_le_left _ _))
    linarith
  have hhalf : (83521 : ℝ) * σ ^ (τ / 2) ≤ 1 := by
    have hh : σ ^ (τ / 2) ≤ σ ^ (τ / 4) :=
      Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
    have hp : 0 ≤ σ ^ (τ / 4) := Real.rpow_nonneg hσ.le _
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη hη1
    have h8 : (8 : ℝ) ^ (η + τ / 4) ≤ 64 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
        (show η + τ / 4 ≤ (2 : ℝ) by linarith)
      norm_num at hh ⊢
      exact hh
    have hpow : ((83521 : ℝ) * σ ^ (-η)) * (8 * σ) ^ (η + τ / 4) =
        83521 * (8 : ℝ) ^ (η + τ / 4) * σ ^ (τ / 4) := by
      rw [Real.mul_rpow (by norm_num) hσ.le]
      calc
        _ = 83521 * (8 : ℝ) ^ (η + τ / 4) * (σ ^ (-η) * σ ^ (η + τ / 4)) := by ring
        _ = _ := by rw [← Real.rpow_add hσ]; congr 2; ring
    have hrec : (8 * σ) ^ (-(η + τ / 4)) = 1 / (8 * σ) ^ (η + τ / 4) := by
      rw [Real.rpow_neg hδ.le, one_div]
    rw [hrec]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr
    rw [hpow]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8 (by norm_num)) (Real.rpow_nonneg hσ.le _)).trans hbudget
  · calc
      _ ≤ 83521 * σ ^ (-(τ / 2)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hσ hσδ (by linarith)) (by norm_num)
      _ = (83521 * σ ^ (τ / 2)) * σ ^ (-τ) := by
        rw [mul_assoc, ← Real.rpow_add hσ]
        congr 1
        ring
      _ ≤ 1 * σ ^ (-τ) := mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hσ.le _)
      _ = _ := one_mul _
  · calc
      _ = (83521 * σ ^ (τ / 2)) * σ ^ (τ / 2) := by
        rw [mul_assoc, ← Real.rpow_add hσ]
        congr 1
        ring
      _ ≤ 1 * σ ^ (τ / 2) := mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hσ.le _)
      _ = σ ^ (τ / 2) := one_mul _
      _ ≤ (8 * σ) ^ (τ / 2) := Real.rpow_le_rpow hσ.le hσδ (by positivity)
  · intro C hC
    have hsquare : (8 * σ) ^ (2 : ℕ) ≤ σ := by nlinarith
    calc
      _ ≤ ((8 * σ) ^ (2 : ℕ)) ^ (-C) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsquare (by linarith)
      _ = (8 * σ) ^ (-(2 * C)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
        congr 1
        norm_num

end Submission.Obl.br3_ren_wang.WeightedChart
