import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Pool
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.PoolContract
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.DeepMargins
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Parents

set_option maxHeartbeats 1000000

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- Uniform original atlas/history data at one deeper fixed depth produce
one pooled terminal list, with the original palette and full parent factor. -/
theorem pooling (h : Valid cfg) (hd : Diameter cfg)
    {r v m : ℝ} (hr : 0 < r) (hv : 0 < v) (hm : 100 * (r + v) < m)
    (hmU : 10 * m < cfg.U) : Pooling cfg r v m := by
  have hm0 : 0 < m := by linarith
  have hrU : r ≤ cfg.U := by linarith
  let s := r + 3 * m
  have hs : 0 < s := by dsimp [s]; positivity
  have hrs : r < s := by dsimp [s]; linarith
  have hsU : s ≤ cfg.U := by dsimp [s]; linarith
  let R := 2 + r + m + r⁻¹ + m⁻¹
  have hR : 1 < R := by dsimp [R]; linarith [inv_pos.mpr hr, inv_pos.mpr hm0]
  have hR0 : 0 < R := by linarith
  have hRr : R⁻¹ ≤ r := by
    apply (inv_le_comm₀ hR0 hr).mpr
    dsimp [R]
    linarith [inv_pos.mpr hm0]
  have hRm : R⁻¹ ≤ m := by
    apply (inv_le_comm₀ hR0 hm0).mpr
    dsimp [R]
    linarith [inv_pos.mpr hr]
  have hmR : m ≤ R := by dsimp [R]; linarith [inv_pos.mpr hr, inv_pos.mpr hm0]
  intro ε hε
  filter_upwards [h.atlas R hR, h.nested R hR, hd s hs hsU,
    h.eventually_deep_output_margins hr hv hm hmU, h.eventually_parent_geometry hr hrU]
    with k atlas nest diam margins parent
  intro f
  have ar := atlas r hRr hrU
  have ad := atlas s (hRr.trans hrs.le) hsU
  have hn := nest r s hRr hrs hsU
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hK : 1 ≤ cfg.K k := h.loss_lower k
  have hK0 : 0 < cfg.K k := by linarith
  have hνpar : cfg.ν k (cfg.A k r f.parent) ≠ 0 := by
    have hf := parent.prior_lower f.parent
    have hpositive : 0 < ENNReal.ofReal
        ((cfg.N k ^ (-r)) ^ cfg.d * (((2 : ℝ) ^ cfg.T k r)⁻¹) ^ 2 *
          cfg.N k ^ (-cfg.ℓ * r) / cfg.K k) := by
      apply ENNReal.ofReal_pos.mpr
      positivity
    exact (hpositive.trans_le hf).ne'
  let H := cfg.N k ^ (m / 10)
  let C := 48 * cfg.K k ^ 4
  let q := ((2 : ℝ) ^ cfg.T k s)⁻¹
  have hH : 1 ≤ H := Real.one_le_rpow hN1 (by positivity)
  have hH0 : 0 ≤ H := by linarith
  have hC : 1 ≤ C := by
    have hh := one_le_pow₀ hK (n := 4)
    dsimp [C]
    linarith
  have hC0 : 0 ≤ C := by linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hN2 : (C + H) * q * H ≤ cfg.N k ^ (-m) := by
    apply le_trans _ margins.base
    have h₁ : C ≤ C * H := le_mul_of_one_le_right hC0 hH
    have h₂ : H ≤ C * H := le_mul_of_one_le_left hH0 hC
    have hh := mul_le_mul_of_nonneg_right (show C + H ≤ 2 * C * H by linarith)
      (mul_nonneg hq hH0)
    change (C + H) * q * H ≤ 2 * (C * q) * H ^ 2
    nlinarith only [hh]
  have hN3 : C * q + 216 * H * (2 * cfg.K k) ^ 2 * (C * q) ≤
      cfg.N k ^ (-r - v) := by
    calc
      _ = (1 + 864 * cfg.K k ^ 2 * H) * (C * q) := by ring
      _ ≤ cfg.N k ^ (-(r + v)) := margins.signal
      _ = _ := by congr 1; ring
  obtain ⟨law, hle, hmass, terminal, hcard, hterminal⟩ := f.pooled_of_setup h
    ar.2.2.2.1 (fun i => (ar.2.2.1 i).2.2) hνpar ad.2.2.1 ad.2.2.2.1
    (by
      intro i a
      have hh := ad.2.2.2.2.2.2 i m a hRm hmR
      simpa only [zpow_neg, zpow_natCast] using hh)
    ad.2.2.2.2.2.1 hn diam hN2 hN3 margins.diameter_le_one
  refine ⟨law, hle, ?_, terminal, ?_, hterminal⟩
  · have hh := f.mass_lower.trans hmass
    have hsum : ENNReal.ofReal (cfg.N k ^ (-ε)) =
        ENNReal.ofReal (cfg.N k ^ (-ε) / 2) + ENNReal.ofReal (cfg.N k ^ (-ε) / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [hsum] at hh
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hh
  · apply hcard.trans
    apply le_of_eq
    have hp : cfg.N k ^ ε * cfg.N k ^ ε = cfg.N k ^ (2 * ε) := by
      rw [← Real.rpow_add hN]
      congr 1
      ring
    rw [← hp]
    ring

end Data

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
