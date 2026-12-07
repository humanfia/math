import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.PoolContract
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.ReadyFromBounds

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- Exact density and a single smaller incoming loss turn a pooled law into
Scalar readiness, with all final budgets fixed before the losses are requested. -/
theorem scalarReadiness_of_pooling (h : Valid cfg)
    {r v m : ℝ} (hr : 0 < r) (hv : 0 < v) (hm : 100 * (r + v) < m)
    (hmU : 10 * m < cfg.U)
    (frames : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, Nonempty (ListFrame cfg k r v m ε))
    (pooling : Pooling cfg r v m) : ScalarReadiness cfg := by
  have hm0 : 0 < m := by linarith
  have hrU : r ≤ cfg.U := by linarith
  have hrvU : r + v ≤ cfg.U := by linarith
  have hrvm : r + v < m := by linarith
  have hdr : 0 ≤ cfg.d * r := mul_nonneg h.dimension_nonneg hr.le
  refine ⟨r, v, m, cfg.d * r + 1, cfg.S, m / 2, max 1 (m / 10), hr, hv,
    hrvU, hrvm, (by linarith), h.palette_pos, (by positivity), (by linarith),
    le_max_left _ _, ?_⟩
  intro η hη
  let ε := η / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ η := by dsimp [ε]; linarith
  have hN1 : ∀ k, 1 ≤ cfg.N k := fun k => by linarith [h.scale k]
  have hcardCost := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 h.scale_limit h.loss_lower h.loss_subpower 1
    (show 2 * ε < η by dsimp [ε]; linarith) (show (0 : ℝ) ≤ 54 by norm_num)
  have hmassCost := Submission.Obl.k4_profile_density_bounds.eventually_const_mul_rpow_lt
    h.scale_limit (show -η < -ε by dsimp [ε]; linarith) (2 : ℝ)
  filter_upwards [frames ε hε, pooling ε hε, h.eventually_scalar_bounds hr hv hm hrU hη,
    hcardCost, hmassCost] with k hf hp caps hcardCost hmassCost
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  obtain ⟨f⟩ := hf
  obtain ⟨law, hle, hmass, terminal, hcard, hterminal⟩ := hp f
  apply f.ready_of_submeasure h hr hεη law hle ((caps ε f).mono hle) _ terminal _ hterminal
  · apply le_trans (ENNReal.ofReal_le_ofReal ?_) hmass
    linarith
  · have hcost : 54 * cfg.K k * cfg.N k ^ (2 * ε) ≤ cfg.N k ^ η := by
      simpa only [pow_one] using hcardCost.le
    exact hcard.trans (mul_le_mul_of_nonneg_right hcost (by positivity))

end Data

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
