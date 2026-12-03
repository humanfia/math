import Submission.Obl.br3_heavy_bits_actual_slope_cover.Interfaces
import Submission.Obl.br3_heavy_bits_actual_slope_cover.PhysicalHeavy
import Submission.Obl.br3_heavy_bits_actual_slope_cover.PhysicalDirection

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ABCEnergy
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- The exact dyadic scale turns its Frostman coefficient into a linear depth error. -/
theorem logb_dyadic_frostman (h : ℝ) (n : ℕ) :
    Real.logb 2 ((1/(2 : ℝ)^n)^(-(2*h))) = 2*h*n := by
  have hp : (0 : ℝ) < 1/(2 : ℝ)^n := by positivity
  rw [Real.logb, Real.log_rpow hp, Real.log_div (by norm_num) (by positivity),
    Real.log_one, Real.log_pow]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- The raw heavy profile has arbitrarily small normalized prefix loss, uniformly
in any fixed bound on the inverse root. -/
theorem heavyPrefixes : HeavyPrefixes := by
  intro b β e hb hb1 hβ he
  let h := e/16
  have hh : 0 < h := by dsimp only [h]; positivity
  refine ⟨h, hh, ?_⟩
  intro Q hQ r hr
  obtain ⟨N₁, hN₁⟩ := exists_depth_power_budget h hh Q
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8*((r : ℝ)+1)/e)
  let N := max N₁ N₂+1
  refine ⟨1/(2 : ℝ)^N, by positivity, ?_⟩
  intro δ hδ hsmall n hroot hQroot B hB hbox hNC
  have hn : N < n := inverse_depth_large hδ n N (hsmall.trans_le (min_le_left _ _)) hroot
  have hn₁ : N₁ ≤ n := by dsimp only [N] at hn; omega
  have hn₂ : (N₂ : ℝ) < n := by
    exact_mod_cast (by dsimp only [N] at hn; omega : N₂ < n)
  have hδ1 : δ < 1 := hsmall.trans_le (min_le_right _ _)
  let ρ : ℝ := 1/(2 : ℝ)^n
  let q : ℝ := δ*(2 : ℝ)^n
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hq : 1 ≤ q := hroot
  have hscale : δ = q*ρ := by dsimp only [q, ρ]; field_simp
  have hρδ : ρ ≤ δ := by rw [hscale]; nlinarith
  have hρpow : ρ^(-h) = (2 : ℝ)^(h*n) := by
    dsimp only [ρ]
    rw [Real.rpow_neg_eq_inv_rpow]
    simp only [one_div, inv_inv]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hbudget : q ≤ ρ^(-h) := by
    rw [hρpow]
    exact hQroot.trans (hN₁ n hn₁)
  have hF : 1 ≤ δ^(-h) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  have hfull := frostman_of_unit_bound B hδ hF hb.le hNC
  have hfiner := frostman_finer B hδ hρ
    (Real.rpow_pos_of_pos hδ (-h)).le hq hb.le hscale.le hfull
  have hcoef := frostman_coefficient_budget hρ hρδ hh.le hq hb1 hbudget
  have hnew := hfiner.weaken hρ hcoef
  obtain ⟨H, hH, hheavy, hpref⟩ := physical_heavy_profile B hB hbox
    (Real.rpow_pos_of_pos hρ (-(2*h))) hb1 hβ.le r n hr le_rfl hnew
  refine ⟨H, hH, hheavy, ?_⟩
  have hfixed : 2*(r : ℝ)+2 ≤ e/4*n := by
    have hbound := (div_lt_iff₀ he).mp (hN₂.trans hn₂)
    nlinarith
  intro k hk
  have hp := hpref k hk
  dsimp only [ρ] at hp
  rw [logb_dyadic_frostman] at hp
  dsimp only [h] at hp
  change (b-β)*k-e*n ≤ ((positivePrefix (blockBits r H) k).card : ℝ)
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

end Submission.Obl.br3_heavy_bits_actual_slope_cover
