-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/CutStability.lean; prior attribution follows.
-- Fine S1 cost weakened to its raw central branch by o005/x0093, 2026-10-21.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/CutStability.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Shapes

/-!
# Stability of the full cut cost

Own code of session x0827 (o209). For positive exponents at most one, and `0 ≤ γ ≤ 1`, the
accepted `cutCost` moves by at most
`|ΔA| + |ΔB| + |Δtail| + 2 |ΔL| + L₁ |Δp|`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Lib.BR3ChartChainCuts (cutCost)

theorem max_sub_le_of_le {a b c d x : ℝ} (h1 : a - c ≤ x) (h2 : b - d ≤ x) :
    max a b - max c d ≤ x := by
  have := le_max_left c d
  have := le_max_right c d
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- `cutCost` is stable in all its arguments. -/
theorem cutCost_sub_le {p₁ p₂ γ L₁ L₂ A₁ A₂ B₁ B₂ t₁ t₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL₁ : 0 ≤ L₁) :
    cutCost p₂ γ L₂ A₂ B₂ t₂ - cutCost p₁ γ L₁ A₁ B₁ t₁ ≤
      |A₂ - A₁| + |B₂ - B₁| + |t₂ - t₁| + 2 * |L₂ - L₁| + L₁ * |p₂ - p₁| := by
  unfold cutCost
  simp only [hp₁.ne', hp₂.ne', ite_false]
  have hA := le_abs_self (A₂ - A₁)
  have hB := le_abs_self (B₂ - B₁)
  have hT := le_abs_self (t₂ - t₁)
  have hLa := le_abs_self (L₂ - L₁)
  have hLb := neg_abs_le (L₂ - L₁)
  have hpa := le_abs_self (p₂ - p₁)
  have hpb := neg_abs_le (p₂ - p₁)
  have hAa := abs_nonneg (A₂ - A₁)
  have hBa := abs_nonneg (B₂ - B₁)
  have hTa := abs_nonneg (t₂ - t₁)
  have hLaa := abs_nonneg (L₂ - L₁)
  have hpaa := abs_nonneg (p₂ - p₁)
  have hLp : 0 ≤ L₁ * |p₂ - p₁| := mul_nonneg hL₁ hpaa
  -- p₂ L₂ - p₁ L₁ = p₂ (L₂ - L₁) + L₁ (p₂ - p₁)
  have hpL : p₂ * L₂ - p₁ * L₁ ≤ |L₂ - L₁| + L₁ * |p₂ - p₁| := by
    have e1 : p₂ * L₂ - p₁ * L₁ = p₂ * (L₂ - L₁) + L₁ * (p₂ - p₁) := by ring
    have h1 : p₂ * (L₂ - L₁) ≤ |L₂ - L₁| := by
      calc p₂ * (L₂ - L₁) ≤ |p₂ * (L₂ - L₁)| := le_abs_self _
        _ = |p₂| * |L₂ - L₁| := abs_mul _ _
        _ ≤ 1 * |L₂ - L₁| := by
          apply mul_le_mul_of_nonneg_right _ hLaa
          rw [abs_of_pos hp₂]; exact hp₂1
        _ = |L₂ - L₁| := one_mul _
    have h2 : L₁ * (p₂ - p₁) ≤ L₁ * |p₂ - p₁| := mul_le_mul_of_nonneg_left hpa hL₁
    linarith
  have hpL' : (p₂ - 1) * L₂ - (p₁ - 1) * L₁ ≤ |L₂ - L₁| + L₁ * |p₂ - p₁| := by
    have e1 : (p₂ - 1) * L₂ - (p₁ - 1) * L₁ = (p₂ - 1) * (L₂ - L₁) + L₁ * (p₂ - p₁) := by ring
    have h1 : (p₂ - 1) * (L₂ - L₁) ≤ |L₂ - L₁| := by
      calc (p₂ - 1) * (L₂ - L₁) ≤ |(p₂ - 1) * (L₂ - L₁)| := le_abs_self _
        _ = |p₂ - 1| * |L₂ - L₁| := abs_mul _ _
        _ ≤ 1 * |L₂ - L₁| := by
          apply mul_le_mul_of_nonneg_right _ hLaa
          rw [abs_le]; constructor <;> linarith
        _ = |L₂ - L₁| := one_mul _
    have h2 : L₁ * (p₂ - p₁) ≤ L₁ * |p₂ - p₁| := mul_le_mul_of_nonneg_left hpa hL₁
    linarith
  have hγL : γ * L₁ - γ * L₂ ≤ |L₂ - L₁| := by
    have e1 : γ * L₁ - γ * L₂ = γ * (L₁ - L₂) := by ring
    rw [e1]
    calc γ * (L₁ - L₂) ≤ |γ * (L₁ - L₂)| := le_abs_self _
      _ = |γ| * |L₁ - L₂| := abs_mul _ _
      _ ≤ 1 * |L₁ - L₂| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_of_nonneg hγ0]; exact hγ1
      _ = |L₂ - L₁| := by rw [one_mul, abs_sub_comm]
  have key : max (A₂ + p₂ * L₂) (max ((A₂ + B₂) / 2) (max ((A₂ + B₂ + p₂ * L₂) / 2 - γ * L₂)
      (B₂ + (p₂ - 1) * L₂))) -
      max (A₁ + p₁ * L₁) (max ((A₁ + B₁) / 2) (max ((A₁ + B₁ + p₁ * L₁) / 2 - γ * L₁)
      (B₁ + (p₁ - 1) * L₁))) ≤
      |A₂ - A₁| + |B₂ - B₁| + 2 * |L₂ - L₁| + L₁ * |p₂ - p₁| := by
    apply max_sub_le_of_le (by linarith)
    apply max_sub_le_of_le (by linarith)
    apply max_sub_le_of_le (by linarith) (by linarith)
  linarith

/-- The raw outer cost satisfies the same (loose) perturbation bound as
the full cut cost, so the finite scalar transfer constants are retained. -/
theorem tubeOuterCost_sub_le {p₁ p₂ γ L₁ L₂ A₁ A₂ B₁ B₂ t₁ t₂ : ℝ}
    (_hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL₁ : 0 ≤ L₁) :
    tubeOuterCost p₂ γ L₂ A₂ B₂ t₂ - tubeOuterCost p₁ γ L₁ A₁ B₁ t₁ ≤
      |A₂ - A₁| + |B₂ - B₁| + |t₂ - t₁| + 2 * |L₂ - L₁| + L₁ * |p₂ - p₁| := by
  have hκ : |p₂ / 2 - γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc : (p₂ / 2 - γ) * (L₂ - L₁) ≤ |L₂ - L₁| := by
    calc
      _ ≤ |(p₂ / 2 - γ) * (L₂ - L₁)| := le_abs_self _
      _ = |p₂ / 2 - γ| * |L₂ - L₁| := abs_mul _ _
      _ ≤ 1 * |L₂ - L₁| := mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
      _ = _ := one_mul _
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (p₂ - p₁)) hL₁
  have hp0 := mul_nonneg hL₁ (abs_nonneg (p₂ - p₁))
  have hf : (p₂ / 2 - γ) * L₂ - (p₁ / 2 - γ) * L₁ ≤
      |L₂ - L₁| + L₁ * |p₂ - p₁| := by
    nlinarith only [hc, hp, hp0]
  have hA := le_abs_self (A₂ - A₁)
  have hB := le_abs_self (B₂ - B₁)
  have hT := le_abs_self (t₂ - t₁)
  have hA0 := abs_nonneg (A₂ - A₁)
  have hB0 := abs_nonneg (B₂ - B₁)
  have hL0 := abs_nonneg (L₂ - L₁)
  unfold tubeOuterCost
  nlinarith only [hf, hA, hB, hT, hA0, hB0, hL0]

end Submission.Obl.br3_ren_wang.Narrow.Scalar
