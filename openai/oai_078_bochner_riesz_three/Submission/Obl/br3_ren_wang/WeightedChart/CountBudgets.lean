-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/CountBudgets.lean; existing attribution follows.
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ScaleBudget
import Submission.Obl.br3_ren_wang.WeightedChart.PencilBudgets

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- Every loss used by the literal tube selection is uniformly small.
The accepted prefix-loss budget pays ALL selected native levels; the
same original cutoff controls row trimming, retained tube fractions and
the final law's domination by the ORIGINAL uniform incidence law. -/
theorem exists_original_count_budgets {ζ χ κ ℓ a ζ₀ θ : ℝ}
    (hζ : 0 < ζ) (hχ : 0 < χ) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hgap : a < ζ₀) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ σ : ℝ,
      0 < ρ → ρ < D → ρ < 1 → 0 < σ → ρ / 4 ≤ σ → σ ≤ ρ ^ ℓ →
      7 * ρ ^ χ ≤ 1 / 2 ∧ σ ^ κ ≤ θ ∧ σ ^ (-a) / θ ≤ ρ ^ (-ζ₀) ∧
      ∀ J v : ℕ, 0 < J → 2 * σ < mesh J (v - 1) →
        ((v : ℝ) + 1) * ρ ^ ζ ≤ θ := by
  obtain ⟨D₁, hD₁, hprefix⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.exists_prefix_loss_budget
      (half_pos hζ)
  obtain ⟨D₂, hD₂, hrow⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := χ) (B := 1 / 14) hχ (by norm_num)
  obtain ⟨D₃, hD₃, hlevels⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := ζ / 2) (B := 2 * θ) (half_pos hζ) (by positivity)
  obtain ⟨D₄, hD₄, htube⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := ℓ * κ) (B := θ) (mul_pos hℓ hκ) hθ
  obtain ⟨D₅, hD₅, hdensity⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy.constant_power_cutoff
      (show 0 < (4 : ℝ) ^ a / θ by positivity) (sub_pos.mpr hgap)
  let D := min D₁ (min D₂ (min D₃ (min D₄ D₅)))
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro ρ σ hρ hρD hρ1 hσ hlow hhigh
  have hρD₁ : ρ < D₁ := hρD.trans_le (min_le_left _ _)
  have hρD₂ : ρ ≤ D₂ := hρD.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₃ : ρ ≤ D₃ := hρD.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρD₄ : ρ ≤ D₄ := hρD.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρD₅ : ρ ≤ D₅ := hρD.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsmallRow := hrow ρ hρ hρD₂
  have htubeCost : σ ^ κ ≤ θ := by
    calc
      _ ≤ (ρ ^ ℓ) ^ κ := Real.rpow_le_rpow hσ.le hhigh hκ.le
      _ = ρ ^ (ℓ * κ) := (Real.rpow_mul hρ.le _ _).symm
      _ ≤ θ := htube ρ hρ hρD₄
  have hσpow : σ ^ (-a) ≤ (4 : ℝ) ^ a * ρ ^ (-a) := by
    have hh := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < ρ / 4) hlow
      (show -a ≤ 0 by linarith only [ha])
    have he : (ρ / 4) ^ (-a) = (4 : ℝ) ^ a * ρ ^ (-a) := by
      rw [Real.div_rpow hρ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, mul_comm]
    exact hh.trans_eq he
  have hdensityCost : σ ^ (-a) / θ ≤ ρ ^ (-ζ₀) := by
    calc
      _ ≤ ((4 : ℝ) ^ a * ρ ^ (-a)) / θ := div_le_div_of_nonneg_right hσpow hθ.le
      _ = ((4 : ℝ) ^ a / θ) * ρ ^ (-a) := by ring
      _ ≤ ρ ^ (-(ζ₀ - a)) * ρ ^ (-a) :=
        mul_le_mul_of_nonneg_right (hdensity ρ hρ hρD₅) (by positivity)
      _ = _ := by rw [← Real.rpow_add hρ]; congr 1; ring
  refine ⟨by linarith only [hsmallRow], htubeCost, hdensityCost, ?_⟩
  intro J v hJ hprev
  have hprevρ : ρ / 4 < mesh J (v - 1) :=
    (show ρ / 4 ≤ 2 * σ by linarith only [hlow, hσ]).trans_lt hprev
  have hp := hprefix ρ hρ hρD₁ hρ1 J v hJ hprevρ
  have hl := hlevels ρ hρ hρD₃
  calc
    _ = (((v : ℝ) + 1) * ρ ^ (ζ / 2)) * ρ ^ (ζ / 2) := by
      rw [mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring
    _ ≤ (1 / 2 : ℝ) * (2 * θ) := mul_le_mul hp hl (by positivity) (by norm_num)
    _ = θ := by ring

end Submission.Obl.br3_ren_wang.WeightedChart
