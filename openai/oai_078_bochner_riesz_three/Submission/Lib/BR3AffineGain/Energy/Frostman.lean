import Submission.Lib.BR3AffineGain.Energy.Quantized

-- Adapted from same-workspace o005, x0114 655e482, Submission/Obl/br3_ren_wang/RoundedFrostman.lean.

namespace Submission.Lib.BR3AffineGain.Energy

open Finset
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- Contracting a separated Frostman set and then rounding to the original
mesh preserves its exponent, with a loss at most `8 / c²` in the constant. -/
theorem rounded_scaled_frostman {B : Finset ℝ} {δ c C b : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C)
    (_hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hB : RealFiniteFrostman δ C b B) :
    RealFiniteFrostman δ (8 * C / c ^ 2) b
      (B.image (fun x => δ * (realGridIndex δ (c * x) : ℝ))) := by
  classical
  let q : ℝ → ℤ := fun x => realGridIndex δ (c * x)
  let p : ℝ → ℝ := fun x => δ * (q x : ℝ)
  let Y := B.image p
  have hYcard : (B.image q).card = Y.card := by
    have hmap : Y = (B.image q).image (fun z : ℤ => δ * (z : ℝ)) := by
      exact (image_image (f := q) (g := fun z : ℤ => δ * (z : ℝ)) (s := B)).symm
    rw [hmap]
    symm
    apply card_image_iff.mpr
    intro x hx y hy hxy
    have h : (x : ℝ) = (y : ℝ) := (mul_left_cancel₀ hδ.ne') hxy
    exact_mod_cast h
  have hsize : c * (B.card : ℝ) ≤ 4 * (Y.card : ℝ) := by
    have h := scaled_grid_card_lower hδ hc hc1 B hBsep
    simpa only [image_image, Function.comp_def, hYcard, q] using h
  intro z r hr
  have hr0 : 0 < r := hδ.trans_le hr
  have hcut : δ ≤ 2 * r / c := (le_div_iff₀ hc).mpr (by nlinarith)
  have hsub : Y.filter (fun y => dist y z ≤ r) ⊆
      (B.filter (fun x => dist x (z / c) ≤ 2 * r / c)).image p := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    have he := realGridIndex_error hδ (c * x)
    have hp : |p x - z| ≤ r := by
      simpa only [Real.dist_eq] using (mem_filter.mp hy).2
    have hcx : |c * x - z| ≤ 2 * r := by
      obtain ⟨hl, hu⟩ := abs_le.mp hp
      change |δ * (realGridIndex δ (c * x) : ℝ) - z| ≤ r at hp
      change -r ≤ δ * (realGridIndex δ (c * x) : ℝ) - z at hl
      change δ * (realGridIndex δ (c * x) : ℝ) - z ≤ r at hu
      exact abs_le.mpr ⟨by linarith [he.1, he.2], by linarith [he.1, he.2]⟩
    have hdist : dist x (z / c) ≤ 2 * r / c := by
      rw [Real.dist_eq]
      apply (le_div_iff₀ hc).mpr
      calc
        |x - z / c| * c = |c * (x - z / c)| := by rw [abs_mul, abs_of_pos hc]; ring
        _ = |c * x - z| := by congr 1; field_simp
        _ ≤ _ := hcx
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hdist⟩, rfl⟩
  have hbase : 1 ≤ 2 / c := (le_div_iff₀ hc).mpr (by linarith)
  have hpow : (2 * r / c) ^ b ≤ (2 / c) * r ^ b := by
    have heq : 2 * r / c = (2 / c) * r := by ring
    rw [heq, Real.mul_rpow (div_nonneg (by norm_num) hc.le) hr0.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hb1)
      (Real.rpow_nonneg hr0.le b)
  have hsize' : (B.card : ℝ) ≤ (4 / c) * (Y.card : ℝ) := by
    rw [show (4 / c) * (Y.card : ℝ) = (4 * Y.card) / c by ring]
    apply (le_div_iff₀ hc).mpr
    nlinarith
  change ((Y.filter (fun y => dist y z ≤ r)).card : ℝ) ≤ _
  calc
    _ ≤ ((B.filter (fun x => dist x (z / c) ≤ 2 * r / c)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_image_le)
    _ ≤ C * (2 * r / c) ^ b * (B.card : ℝ) := hB (z / c) (2 * r / c) hcut
    _ ≤ C * ((2 / c) * r ^ b) * ((4 / c) * Y.card) := by gcongr
    _ = (8 * C / c ^ 2) * r ^ b * Y.card := by ring

end Submission.Lib.BR3AffineGain.Energy
