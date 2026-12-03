import Submission.Obl.k4_scalar_heavy_intercept_selection.FloorBaseCap
import Submission.Obl.k4_scalar_heavy_intercept_selection.CapScales
import Submission.Obl.k4_scalar_grid_parameter_preparation.Statement

/-! Applying the original compact-range caps at the moving physical exponent. -/

namespace Submission.Obl.k4_scalar_heavy_intercept_selection

open MeasureTheory Filter
open scoped ENNReal
open Submission.Obl.k4_scalar_grid_parameter_preparation

noncomputable section

/-- One eventual threshold works for every incoming normalized packet and
every submeasure in an intercept group. In particular it precedes the choice
of the packet index and its dyadic block. -/
theorem eventually_normalized_cell_cap
    (N K H : ℕ → ℝ) (d κ S Z c : ℝ) (W : ℕ → ℕ)
    (ρ : (k : ℕ) → Fin (W k) → Measure ((ℕ × (Fin 5 → ℝ)) × ℝ))
    (π : (k : ℕ) → Fin (W k) → Measure ℝ)
    (hN : ∀ k, 2 ≤ N k) (hK : ∀ k, 1 ≤ K k) (hH : Subpower N H)
    (hκ : κ ≤ 1) (hZ : 10 ≤ Z) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hcaps : FrozenCaps N K d S W ρ π) :
    ∀ᶠ k in atTop, ∀ (g : Fin (W k)) (h : ℝ)
      (μ : Measure ((ℕ × (Fin 5 → ℝ)) × ℝ)) (z₀ : Fin 2 → ℝ)
      (center : (Fin 2 → ℤ) → ℝ) (L : ℝ) (a : ℝ≥0∞),
      0 < h → h ≤ 1 → N k ^ (-κ) / H k ≤ h → 0 ≤ L → μ ≤ ρ k g →
      ENNReal.ofReal (N k ^ (-d) * h / H k) ≤ a →
      (∀ᵐ p ∂μ, |trajX p.1 p.2 -
        center (normalizedCell h (N k ^ (-Z)) z₀ ![p.2, trajY p.1 p.2])| ≤
          L * N k ^ (-1 - c)) →
      ∀ q : Fin 2 → ℤ,
        μ {p | normalizedCell h (N k ^ (-Z)) z₀ ![p.2, trajY p.1 p.2] = q} ≤
          ENNReal.ofReal (((36 * (4 * L + 2) * K k * H k) * h *
            N k ^ (-d * c)) * N k ^ (-2 * Z)) * a := by
  let R₀ : ℝ := max (Z + 3) 2
  have hRone : 1 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hRinv : R₀⁻¹ ≤ 1 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hRone.le
  have hRZ : Z + 2 ≤ R₀ := (by linarith : Z + 2 ≤ Z + 3).trans (le_max_left _ _)
  have hHsmall : ∀ᶠ k in atTop, H k ≤ N k := by
    simpa only [Real.rpow_one] using hH.2 1 (by norm_num)
  filter_upwards [hcaps R₀ hRone, hHsmall]
    with k hcapk hHk g h μ z₀ center L a hh hh₁ hhlower hL hμ hprior hfit q
  have hN₁ : 1 < N k := lt_of_lt_of_le (by norm_num) (hN k)
  have hN₀ : 0 < N k := zero_lt_one.trans hN₁
  have hH₀ : 0 < H k := zero_lt_one.trans_le (hH.1 k)
  have hr := physicalExponent_bounds (Z := Z) hN₁ hh hh₁ hκ hH₀ hHk hhlower
  have hscale := rpow_neg_physicalExponent (Z := Z) hN₁ hh
  have hpure := (hcapk g (physicalExponent (N k) Z h) (1 + c) 1
    (hRinv.trans (by linarith [hr.1])) (hr.2.trans hRZ)
    (hRinv.trans (by linarith)) ((by linarith : 1 + c ≤ 2).trans (le_max_right _ _))
    hRinv ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))).2.1
  have hcapactual : ∀ (q' : Fin 2 → ℤ) (a' : ℤ),
      ρ k g {p | physicalBaseCell (h * N k ^ (-Z)) ![p.2, trajY p.1 p.2] = q' ∧
        ⌊trajX p.1 p.2 / N k ^ (-1 - c)⌋ = a'} ≤
      ENNReal.ofReal (K k * N k ^ (-2 * physicalExponent (N k) Z h - d * (1 + c))) := by
    intro q' a'
    have hbase : baseTag (N k) (physicalExponent (N k) Z h) =
        (fun p => physicalBaseCell (h * N k ^ (-Z)) ![p.2, trajY p.1 p.2]) := by
      funext p e
      change ⌊(![p.2, trajY p.1 p.2] : Fin 2 → ℝ) e /
        N k ^ (-physicalExponent (N k) Z h)⌋ = _
      rw [hscale]
      rfl
    simpa only [hbase, show -(1 : ℝ) - c = -(1 + c) by ring] using hpure q' a'
  have hbound := normalized_cell_cap_of_rectangular_caps μ (ρ k g)
    (fun p => ![p.2, trajY p.1 p.2]) (fun p => trajX p.1 p.2)
    h (N k ^ (-Z)) (N k ^ (-1 - c)) L
    (K k * N k ^ (-2 * physicalExponent (N k) Z h - d * (1 + c))) z₀ center
    hh (Real.rpow_pos_of_pos hN₀ _) (Real.rpow_pos_of_pos hN₀ _) hL
    (mul_nonneg (zero_le_one.trans (hK k)) (Real.rpow_nonneg hN₀.le _))
    hμ hfit hcapactual q
  refine hbound.trans ?_
  have hconvert := rectangular_cap_to_heavy_base_units (Z := Z) (c := c)
    hN₁ hh hH₀ (zero_le_one.trans (hK k)) (by positivity : 0 ≤ 36 * (4 * L + 2)) hprior
  convert hconvert using 1 <;> congr 1 <;> ring

end

end Submission.Obl.k4_scalar_heavy_intercept_selection
