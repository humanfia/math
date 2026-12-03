import Mathlib
import Submission.Obl.k4_raw_critical_segment_forests.Widths
import Submission.Obl.k4_raw_localized_native_systems.Window.Witness

namespace Submission.Obl.k4_raw_localized_native_systems.C

open Submission.Obl.k4_finite_width_output_exclusion

/-- The paired binning scale enlarges the original strip width enough to
cancel its binning constant in the eventual counting bound. -/
theorem binned_width_lower {ρ KB H : ℝ} (hρ : 0 ≤ ρ) (hKB : 0 < KB) (hH : KB ≤ H) :
    ρ * KB ≤ ρ / KB * H ^ 2 := by
  calc
    ρ * KB = ρ / KB * KB ^ 2 := by field_simp
    _ ≤ ρ / KB * H ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hKB.le hH 2) (by positivity)

/-- Both reciprocal quantities in the full-time factory's format conditions
are controlled by the original positive strip radius. -/
theorem binning_reciprocal_bounds {ρ KB H κ : ℝ}
    (hρ : 0 < ρ) (hKB : 0 < KB) (hH : KB ≤ H) (hκ : 0 ≤ κ) :
    KB / (ρ / KB * H ^ 2) ≤ 1 / ρ ∧
      (2 * ρ + 2 * (ρ / KB * H ^ 2) * κ + 2 * (ρ / KB * H ^ 2))⁻¹ ≤ 1 / (2 * ρ) := by
  let G := ρ / KB * H ^ 2
  have hHpos : 0 < H := hKB.trans_le hH
  have hG : 0 < G := by dsimp [G]; positivity
  have hLower : ρ * KB ≤ G := binned_width_lower hρ.le hKB hH
  have hwidth : 2 * ρ ≤ 2 * ρ + 2 * G * κ + 2 * G := by
    have hGK : 0 ≤ G * κ := mul_nonneg hG.le hκ
    nlinarith only [hGK, hG]
  constructor
  · exact (div_le_div_iff₀ hG hρ).mpr (by nlinarith only [hLower])
  · rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hwidth

/-- A lower power bound on the original strip radius pays the inverse-frame
and bin-count format budgets with no additional slack loss. -/
theorem binning_reciprocal_power_bounds {N ρ KB H κ w₂ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hKB : 0 < KB) (hH : KB ≤ H) (hκ : 0 ≤ κ)
    (hρlower : 6 * N ^ (-w₂) ≤ ρ) :
    KB / (ρ / KB * H ^ 2) ≤ N ^ w₂ / 6 ∧
      (2 * ρ + 2 * (ρ / KB * H ^ 2) * κ + 2 * (ρ / KB * H ^ 2))⁻¹ ≤ N ^ w₂ / 12 := by
  have hrec := binning_reciprocal_bounds hρ hKB hH hκ
  have hbase : 1 / ρ ≤ N ^ w₂ / 6 := by
    calc
      _ ≤ 1 / (6 * N ^ (-w₂)) := div_le_div_of_nonneg_left zero_le_one (by positivity) hρlower
      _ = N ^ w₂ / 6 := by
        rw [Real.rpow_neg hN.le]
        field_simp
  have hhalf : 1 / (2 * ρ) ≤ N ^ w₂ / 12 := by
    calc
      _ = (1 / ρ) / 2 := by ring
      _ ≤ (N ^ w₂ / 6) / 2 := div_le_div_of_nonneg_right hbase (by norm_num)
      _ = _ := by ring
  exact ⟨hrec.1.trans hbase, hrec.2.trans hhalf⟩

/-- The original inverse-frame format bounds the logarithmic narrowness of
any genuine source chart. Thus its eventual output format can be fixed even
when the homogeneous width exponent varies with the source sample. -/
theorem source_narrowness_exponent_le {p : Data} {k M D : ℕ} {κ r w₂ : ℝ}
    {W : Atlas p k} {e : Fin W.C} (hN : 1 < p.N k)
    (hW : Window.WChart p k W M D κ r e)
    (hnarrow : |(W.Q e).det| * (4 : ℝ) ^ W.T ≤ p.N k ^ (-w₂)) :
    w₂ ≤ 2 * (M : ℝ) := by
  obtain ⟨ex, hchart⟩ := hW
  have hlo := k4_raw_critical_segment_forests.chart_width_lower
    (lt_trans zero_lt_one hN) hchart
  have hexp := (Real.rpow_le_rpow_left_iff hN).mp (hlo.trans hnarrow)
  linarith only [hexp]

end Submission.Obl.k4_raw_localized_native_systems.C
