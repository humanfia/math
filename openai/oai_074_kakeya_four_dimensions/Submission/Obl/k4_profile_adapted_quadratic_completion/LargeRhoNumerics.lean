import Submission.Obl.k4_profile_adapted_quadratic_completion.Model
import Submission.Obl.k4_profile_density_bounds.Common

namespace Submission.Obl.k4_profile_adapted_quadratic_completion
open Submission.Lib.K4XInterface

/-- The frozen native thickness decreases with depth. -/
theorem thickness_antitone {Nk r s : ℝ} (hNk : 1 ≤ Nk) (hrs : r ≤ s) :
    gδ Nk s ≤ gδ Nk r := by
  have hl : r * Real.log Nk / Real.log 2 ≤ s * Real.log Nk / Real.log 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrs (Real.log_nonneg hNk))
      (Real.log_nonneg (by norm_num))
  unfold gδ
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact neg_le_neg (Int.floor_mono hl)

/-- When rho is at least one half, the original chart test can be
rescaled to the finer requested depth. The cutoff is independent of the
old depth, the grid, and every chart and atlas datum. -/
theorem large_rho_scalar_budgets {Nk κ ρ gain L ε r d₁ : ℝ}
    (hNk : 1 < Nk) (hκ : 0 < κ) (hρ : 1 / 2 ≤ ρ)
    (hg : 0 ≤ gain) (hL : 0 ≤ L) (hε : 0 < ε) (hd : 0 ≤ d₁)
    (hslack : κ ≤ Nk ^ (ε / 4)) (hbig : 4 ≤ Nk ^ (ε / 4)) :
    κ ≤ Nk ^ (ρ * gain * L + ε) ∧
    gδ Nk (r + gain * L) ≤ gδ Nk r ∧
    κ ^ 2 * gδ Nk r ≤ (Nk ^ (ρ * gain * L + ε)) ^ 2 * gδ Nk (r + gain * L) ∧
    Nk ^ (-((d₁ * gain + ρ * gain) * L) - ε) ≤ κ⁻¹ / 2 / 2 := by
  have hNk0 : 0 < Nk := lt_trans one_pos hNk
  have hgL : 0 ≤ gain * L := mul_nonneg hg hL
  have hρ0 : 0 ≤ ρ := by linarith
  have hρgL : 0 ≤ ρ * gain * L := mul_nonneg (mul_nonneg hρ0 hg) hL
  have hρmargin : 0 ≤ (2 * ρ - 1) * gain * L :=
    mul_nonneg (mul_nonneg (by linarith) hg) hL
  have hpow2 (x : ℝ) : (Nk ^ x) ^ 2 = Nk ^ (2 * x) := by
    rw [pow_two, ← Real.rpow_add hNk0]
    congr 1
    ring
  have hκsquare : κ ^ 2 ≤ Nk ^ (ε / 2) := by
    calc
      _ ≤ (Nk ^ (ε / 4)) ^ 2 := pow_le_pow_left₀ hκ.le hslack 2
      _ = _ := by rw [hpow2]; congr 1; ring
  have htwok : 2 * κ ^ 2 ≤ Nk ^ (3 * ε / 4) := by
    calc
      _ ≤ Nk ^ (ε / 4) * Nk ^ (ε / 2) :=
        mul_le_mul (by linarith) hκsquare (sq_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hNk0]; congr 1; ring
  have hfourk : 4 * κ ≤ Nk ^ (ε / 2) := by
    calc
      _ ≤ Nk ^ (ε / 4) * Nk ^ (ε / 4) :=
        mul_le_mul hbig hslack hκ.le (by positivity)
      _ = _ := by rw [← Real.rpow_add hNk0]; congr 1; ring
  refine ⟨hslack.trans (Real.rpow_le_rpow_of_exponent_le hNk.le (by linarith)),
    thickness_antitone hNk.le (by linarith), ?_, ?_⟩
  · have hbound := Submission.Obl.k4_profile_density_bounds.width_bounds hNk0
    change κ ^ 2 * Submission.Obl.k4_profile_density_bounds.width Nk r ≤
      (Nk ^ (ρ * gain * L + ε)) ^ 2 *
        Submission.Obl.k4_profile_density_bounds.width Nk (r + gain * L)
    calc
      _ ≤ κ ^ 2 * (2 * Nk ^ (-r)) :=
        mul_le_mul_of_nonneg_left (hbound r).2 (sq_nonneg _)
      _ = (2 * κ ^ 2) * Nk ^ (-r) := by ring
      _ ≤ Nk ^ (3 * ε / 4) * Nk ^ (-r) :=
        mul_le_mul_of_nonneg_right htwok (by positivity)
      _ = Nk ^ (3 * ε / 4 - r) := by rw [sub_eq_add_neg, Real.rpow_add hNk0]
      _ ≤ Nk ^ (2 * (ρ * gain * L + ε) + -(r + gain * L)) :=
        Real.rpow_le_rpow_of_exponent_le hNk.le (by nlinarith)
      _ = (Nk ^ (ρ * gain * L + ε)) ^ 2 * Nk ^ (-(r + gain * L)) := by
        rw [hpow2, ← Real.rpow_add hNk0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound (r + gain * L)).1 (by positivity)
  · have hdg : 0 ≤ (d₁ * gain + ρ * gain) * L :=
      mul_nonneg (add_nonneg (mul_nonneg hd hg) (mul_nonneg hρ0 hg)) hL
    have hprod : 4 * κ * Nk ^ (-((d₁ * gain + ρ * gain) * L) - ε) ≤ 1 := by
      calc
        _ ≤ Nk ^ (ε / 2) * Nk ^ (-(ε / 2)) :=
          mul_le_mul hfourk
            (Real.rpow_le_rpow_of_exponent_le hNk.le (by linarith)) (by positivity) (by positivity)
        _ = 1 := by rw [← Real.rpow_add hNk0]; simp
    have hh : Nk ^ (-((d₁ * gain + ρ * gain) * L) - ε) ≤ 1 / (4 * κ) :=
      (le_div_iff₀ (by positivity : 0 < 4 * κ)).mpr (by nlinarith)
    convert hh using 1 <;> field_simp <;> ring

/-- The first original grid layer has room for the complete requested
gain. This uses only the literal grid inequalities. -/
theorem grid_first_level_room {κ₁ ρ gain δ₀ u0 L r0 : ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hgrid : Model.Grid κ₁ ρ m s gain δ₀ u0) (hL : 0 ≤ L)
    (hr0 : |r0 - s 0 * L| ≤ δ₀ * L) : r0 + 2 * gain * L ≤ L := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hgrid.2.2.2.2.2.2.1
  have hsform := hgrid.2.2.2.2.2.2.2.1 0
  have hs0 : s 0 ≤ 1 / 2 := by
    rw [hsform]
    norm_num only [Nat.cast_zero, zero_add]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
  have hg8 : gain ≤ 1 / 8 := hgrid.2.2.1
  have hδ : δ₀ ≤ gain / 100 := hgrid.2.2.2.2.2.2.2.2.2.1
  have hsmall : s 0 + δ₀ + 2 * gain ≤ 1 := by linarith
  calc
    r0 + 2 * gain * L ≤ (s 0 + δ₀ + 2 * gain) * L := by
      have hh := (abs_le.mp hr0).2
      nlinarith
    _ ≤ 1 * L := mul_le_mul_of_nonneg_right hsmall hL
    _ = L := one_mul _

end Submission.Obl.k4_profile_adapted_quadratic_completion
