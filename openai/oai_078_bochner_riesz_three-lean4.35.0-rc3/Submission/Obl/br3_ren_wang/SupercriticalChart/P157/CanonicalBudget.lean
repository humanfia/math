-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalBudget.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalPruning

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalBudget.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

/-- The two losses in canonical pruning admit a common positive power.
This choice precedes every grid and every bounded-overlap constant. -/
theorem exists_canonical_loss_budget {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ ζ D : ℝ, 0 < ζ ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
      7 * (δ ^ (η / 4) + δ ^ a) ≤ δ ^ ζ ∧ δ ^ ζ ≤ 1 / 2 := by
  let ζ := min (η / 4) a / 2
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζa : 2 * ζ ≤ a := by
    dsimp [ζ]
    linarith only [min_le_right (η / 4) a]
  have hζη : 2 * ζ ≤ η / 4 := by
    dsimp [ζ]
    linarith only [min_le_left (η / 4) a]
  obtain ⟨D, hD, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    hζ (show (0 : ℝ) < 28 by norm_num)
  refine ⟨ζ, D, hζ, hD, ?_⟩
  intro δ hδ hδD hδ1
  have hh := hsmall δ hδ hδD
  have hpη := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hζη
  have hpa := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hζa
  have he : δ ^ (2 * ζ) = (δ ^ ζ) ^ 2 := by
    rw [pow_two, ← Real.rpow_add hδ]
    congr 1
    ring
  rw [he] at hpη hpa
  have hp0 : 0 ≤ δ ^ ζ := Real.rpow_nonneg hδ.le _
  constructor
  · nlinarith only [hpη, hpa, hh, hp0]
  · linarith only [hh]

/-- Fixed point and pencil constants in the canonical chart use a quarter
of the reference tolerance. The light threshold uses another quarter. -/
theorem canonical_nc_budget {δ η s Cp Cl : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hCp : 0 ≤ Cp) (hCl : 0 ≤ Cl) :
    Cp * δ ^ (-(η / 4)) ≤ (7 + Cp + Cl * (12 : ℝ) ^ s) * δ ^ (-η) ∧
      (Cl * δ ^ (-(η / 4))) * (12 : ℝ) ^ s / δ ^ (η / 4) ≤
        (7 + Cp + Cl * (12 : ℝ) ^ s) * δ ^ (-η) := by
  have hpow := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -η ≤ -(η / 4) by linarith)
  have hhalf := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -η ≤ -(η / 2) by linarith)
  have h12 : 0 ≤ (12 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  constructor
  · exact (mul_le_mul_of_nonneg_left hpow hCp).trans
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hCl h12] : Cp ≤ 7 + Cp + Cl * (12 : ℝ) ^ s)
        (Real.rpow_nonneg hδ.le _))
  · have he : (Cl * δ ^ (-(η / 4))) * (12 : ℝ) ^ s / δ ^ (η / 4) =
        (Cl * (12 : ℝ) ^ s) * δ ^ (-(η / 2)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hδ.le]
      calc _ = (Cl * (12 : ℝ) ^ s) * (δ ^ (-(η / 4)) * δ ^ (-(η / 4))) := by ring
        _ = _ := by rw [← Real.rpow_add hδ]; congr 2 <;> ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hhalf (mul_nonneg hCl h12)).trans
      (mul_le_mul_of_nonneg_right (by linarith : Cl * (12 : ℝ) ^ s ≤ 7 + Cp + Cl * (12 : ℝ) ^ s)
        (Real.rpow_nonneg hδ.le _))

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
