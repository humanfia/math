-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PencilBudgets.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.PencilProfileCaps
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part32

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

/-- A strict exponent reserve pays every fixed chart constant at small
scales. The ORIGINAL source loss is transferred using the imported
physical-scale power comparison, before the block sizes are chosen. -/
theorem exists_scaled_power_budget {C u v w η ℓ : ℝ}
    (hC : 0 < C) (hw : 0 ≤ w) (hsource : u ≤ ℓ * w) (hgap : v + w < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ σ : ℝ,
      0 < ρ → ρ ≤ 1 → 0 < σ → σ ≤ D → σ ≤ ρ ^ ℓ →
      C * ρ ^ (-u) * σ ^ (-v) ≤ (8 * σ) ^ (-η) := by
  obtain ⟨D, hD, hconstant⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy.constant_power_cutoff
      (show 0 < C * (8 : ℝ) ^ η by positivity) (sub_pos.mpr hgap)
  refine ⟨D, hD, ?_⟩
  intro ρ σ hρ hρ1 hσ hσD hscale
  have hsourceCost :=
    Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget.point_cost
      hρ hρ1 hσ hscale hw hsource
  have hconst : C ≤ (8 : ℝ) ^ (-η) * σ ^ (-(η - (v + w))) := by
    calc
      C = (8 : ℝ) ^ (-η) * (C * (8 : ℝ) ^ η) := by
        calc
          _ = C * ((8 : ℝ) ^ (-η) * (8 : ℝ) ^ η) := by rw [← Real.rpow_add (by norm_num)]; simp
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hconstant σ hσ hσD) (by positivity)
  calc
    _ ≤ C * σ ^ (-w) * σ ^ (-v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsourceCost hC.le) (by positivity)
    _ = C * σ ^ (-(v + w)) := by
      rw [mul_assoc, ← Real.rpow_add hσ]
      congr 1
      ring
    _ ≤ ((8 : ℝ) ^ (-η) * σ ^ (-(η - (v + w)))) * σ ^ (-(v + w)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (8 : ℝ) ^ (-η) * σ ^ (-η) := by
      rw [mul_assoc, ← Real.rpow_add hσ]
      congr 1
      ring
    _ = _ := (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hσ.le).symm

/-- The exact rounding, original pencil loss, row-floor loss, pair
regularization and point-spread factors satisfy the native pencil-prefix
budget under a strict reserve. N affects only the final cutoff. -/
theorem exists_native_pencil_budget
    {ηTail χRow τ κ w η ℓ β : ℝ} (N : ℕ)
    (hw : 0 ≤ w) (hsource : ηTail + χRow ≤ ℓ * w)
    (hgap : τ + 4 * κ + w < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ σ : ℝ,
      0 < ρ → ρ ≤ 1 → 0 < σ → σ ≤ D → σ ≤ ρ ^ ℓ →
      ∀ J j : ℕ,
        16 * ((386 * σ ^ (-(2 * κ))) *
          ((28 * ρ ^ (-ηTail) / ρ ^ χRow) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) /
            σ ^ (τ + 2 * κ)) ≤ (8 * σ) ^ (-η) * (mesh J j) ^ β := by
  let C := (16 * 386 * 28 : ℝ) * ((2 : ℝ) ^ (N + 2)) ^ β
  obtain ⟨D, hD, hbudget⟩ := exists_scaled_power_budget
    (C := C) (show 0 < C by dsimp only [C]; positivity) hw hsource hgap
  refine ⟨D, hD, ?_⟩
  intro ρ σ hρ hρ1 hσ hσD hscale J j
  have hρpow : ρ ^ (-ηTail) / ρ ^ χRow = ρ ^ (-(ηTail + χRow)) := by
    rw [← Real.rpow_sub hρ]
    congr 1
    ring
  have hσpow : σ ^ (-(2 * κ)) / σ ^ (τ + 2 * κ) = σ ^ (-(τ + 4 * κ)) := by
    rw [← Real.rpow_sub hσ]
    congr 1
    ring
  calc
    _ = C * (ρ ^ (-ηTail) / ρ ^ χRow) *
        (σ ^ (-(2 * κ)) / σ ^ (τ + 2 * κ)) * (mesh J j) ^ β := by dsimp only [C]; ring
    _ = C * ρ ^ (-(ηTail + χRow)) * σ ^ (-(τ + 4 * κ)) * (mesh J j) ^ β := by
      rw [hρpow, hσpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbudget ρ σ hρ hρ1 hσ hσD hscale)
      (Real.rpow_nonneg (mesh_pos J j).le β)

end Submission.Obl.br3_ren_wang.WeightedChart
