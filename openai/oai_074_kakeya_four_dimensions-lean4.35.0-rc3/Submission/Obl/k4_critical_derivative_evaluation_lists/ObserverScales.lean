import Submission.Obl.k4_critical_derivative_evaluation_lists.OriginalMass
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open Filter

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

theorem Valid.fine_observer_scales (h : cfg.Valid) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    cfg.timeLength k s * cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-s) ∧
    cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-s) ∧
    cfg.timeLength k s * cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-4 * s) := by
  have hN : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hH : cfg.timeLength k s ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hξa : cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hξt : cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-4 * s) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hHξ : cfg.timeLength k s * cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-(200 * s)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hH
      (Real.rpow_nonneg (by linarith [h.scale k]) (-(200 * s)))
  exact ⟨hHξ.trans hξa, hξa, hHξ.trans hξt⟩

/-- The actual affine-entry and initial-group observer costs fit inside any
fixed positive loss, uniformly over the allowed dyadic slack factor. -/
theorem Valid.eventually_observer_budget (h : cfg.Valid) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ J : ℝ, 1 ≤ J → J ≤ cfg.K k ^ 2 →
      (32 * (4 * cfg.K k ^ 2) * (8 * cfg.K k ^ 4) * J + 6) ^ 5 *
        cfg.N k ^ (η / 2) ≤ cfg.N k ^ η := by
  have hevent := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    (fun k => (show (1 : ℝ) ≤ cfg.N k by linarith [h.scale k]))
    h.scale_limit h.subpower.1 h.subpower.2 40
    (a := 0) (b := η / 2) (by positivity) (A := (1030 : ℝ) ^ 5) (by positivity)
  filter_upwards [hevent] with k hk J hJ hJK
  simp only [Real.rpow_zero, mul_one] at hk
  have hK : 1 ≤ cfg.K k := h.subpower.1 k
  have hK0 : 0 ≤ cfg.K k := by linarith
  have hK8 : 1 ≤ cfg.K k ^ 8 := one_le_pow₀ hK
  have hbase : 32 * (4 * cfg.K k ^ 2) * (8 * cfg.K k ^ 4) * J + 6 ≤
      1030 * cfg.K k ^ 8 := by
    have hh := mul_le_mul_of_nonneg_left hJK (by positivity : 0 ≤ 1024 * cfg.K k ^ 6)
    nlinarith only [hh, hK8]
  have hcost : (32 * (4 * cfg.K k ^ 2) * (8 * cfg.K k ^ 4) * J + 6) ^ 5 ≤
      (1030 : ℝ) ^ 5 * cfg.K k ^ 40 := by
    calc
      _ ≤ (1030 * cfg.K k ^ 8) ^ 5 := pow_le_pow_left₀ (by positivity) hbase 5
      _ = _ := by ring
  have hNp : 0 < cfg.N k := by linarith [h.scale k]
  calc
    _ ≤ cfg.N k ^ (η / 2) * cfg.N k ^ (η / 2) :=
      mul_le_mul_of_nonneg_right (hcost.trans hk.le) (Real.rpow_nonneg hNp.le _)
    _ = _ := by rw [← Real.rpow_add hNp]; congr 1; ring

end Data
end Submission.Obl.k4_critical_derivative_evaluation_lists
