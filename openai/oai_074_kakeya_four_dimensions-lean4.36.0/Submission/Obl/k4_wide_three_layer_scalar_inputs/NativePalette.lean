import Submission.Obl.k4_wide_three_layer_scalar_inputs.NativeEnvironment
import Submission.Obl.k4_wide_three_layer_scalar_inputs.Support.FieldCaps
import Submission.Obl.k4_fixed_budget_quadratic_recovery.Numerics

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs

open MeasureTheory Set Filter

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- The original palette has the common-field interval ceiling down to
every fixed fine mesh, using only the all-rate caps in this obligation. -/
theorem Valid.eventually_native_palette_intervals (hv : cfg.Valid) {m η : ℝ}
    (hm : 0 < m) (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ x r : ℝ, cfg.N k ^ (-m) ≤ r → r ≤ 1 →
      cfg.π k (Icc (x - r) (x + r)) ≤ ENNReal.ofReal (cfg.N k ^ η * r ^ cfg.S) := by
  let v₀ := min m (η / 2)
  have hv₀ : 0 < v₀ := lt_min hm (by positivity)
  have hvm : v₀ ≤ m := min_le_left _ _
  have hvη : v₀ * cfg.S ≤ η := by
    have hsmall : v₀ ≤ η / 2 := min_le_right _ _
    have hmul := mul_le_of_le_one_right hv₀.le hv.palette_le_one
    linarith
  obtain ⟨R, hR, -, -, -, -, -, hmR, hRv₀, -, -⟩ :=
    exists_native_cap_range (s := 1) (u := 0) (B := m) (by norm_num) le_rfl hm hv₀
  have hR₁ : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
  have hηhalf : η / 2 < η := by linarith
  filter_upwards [Support.capsAt_eventually hv.caps hR, hv.subpower.2 (η / 2) (by positivity),
    hv.scale_limit.eventually
      (Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 4 hηhalf)]
    with k hcap hKN hbudget
  let _ : IsProbabilityMeasure (cfg.π k) := (hv.basic k).2.2.1
  have hN : 1 < cfg.N k := by linarith [hv.scale k]
  have hK : 0 ≤ cfg.K k := zero_le_one.trans (hv.subpower.1 k)
  have hKη : 4 * cfg.K k ≤ cfg.N k ^ η :=
    (mul_le_mul_of_nonneg_left hKN (by norm_num)).trans hbudget
  exact Support.field_frostman_from_caps hcap hN hK hv.palette_pos hv₀ hvm hvη hKη
    hRv₀ hmR hR₁ hR.le

end Data

end

end Submission.Obl.k4_wide_three_layer_scalar_inputs
