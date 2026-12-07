import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.DeepGeometry
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- Deep true cells resolve the two scalar base coordinates and the terminal
scalar residual bin, with all budgets fixed before incoming losses. -/
structure DeepOutputMargins (cfg : Data α) (k : ℕ) (r v m : ℝ) : Prop where
  diameter_le_one : 48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k (r + 3 * m))⁻¹ ≤ 1
  base : 2 * (48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k (r + 3 * m))⁻¹) *
    (cfg.N k ^ (m / 10)) ^ 2 ≤ cfg.N k ^ (-m)
  signal : (1 + 864 * cfg.K k ^ 2 * cfg.N k ^ (m / 10)) *
    (48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k (r + 3 * m))⁻¹) ≤
      cfg.N k ^ (-(r + v))

theorem Valid.eventually_deep_output_margins (h : Valid cfg)
    {r v m : ℝ} (hr : 0 < r) (hv : 0 < v) (hm : 100 * (r + v) < m)
    (hmU : 10 * m < cfg.U) :
    ∀ᶠ k in atTop, DeepOutputMargins cfg k r v m := by
  have hm0 : 0 < m := by linarith
  let t := r + 3 * m
  have ht : 0 < t := by dsimp [t]; positivity
  have htU : t ≤ cfg.U := by dsimp [t]; linarith
  have hκt : 3 * m / 2 < cfg.κ * t := by
    have hκr : 0 < cfg.κ * r := mul_pos h.rate_pos hr
    have hgap : 0 < (2 * cfg.κ - 1) * m :=
      mul_pos (by linarith [h.supercritical]) hm0
    dsimp [t]
    nlinarith
  have hN1 : ∀ k, 1 ≤ cfg.N k := fun k => by linarith [h.scale k]
  have hbase := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 h.scale_limit h.loss_lower h.loss_subpower 5
    (show -cfg.κ * t + m / 5 < -m by linarith)
    (show (0 : ℝ) ≤ 96 by norm_num)
  have hsignal := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 h.scale_limit h.loss_lower h.loss_subpower 7
    (show -cfg.κ * t + m / 10 < -(r + v) by linarith)
    (show (0 : ℝ) ≤ 41520 by norm_num)
  let R := 2 + t⁻¹
  have hR : 1 < R := by dsimp [R]; linarith [inv_pos.mpr ht]
  have hRt : R⁻¹ ≤ t := by
    apply (inv_le_comm₀ (by linarith : 0 < R) ht).mpr
    dsimp [R]
    linarith
  filter_upwards [h.atlas R hR, hbase, hsignal] with k hatlas hbase hsignal
  let H := cfg.N k ^ (m / 10)
  let q := ((2 : ℝ) ^ cfg.T k t)⁻¹
  let D := 48 * cfg.K k ^ 4 * q
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 1 ≤ cfg.K k := h.loss_lower k
  have hK0 : 0 < cfg.K k := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow (hN1 k) (by positivity)
  have hq : 0 < q := by dsimp [q]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hqbound : q ≤ cfg.K k * cfg.N k ^ (-cfg.κ * t) := by
    have hlo := (hatlas t hRt htU).1
    have hpow : 0 < cfg.N k ^ (cfg.κ * t) := Real.rpow_pos_of_pos hN _
    have hneg : cfg.N k ^ (-cfg.κ * t) = (cfg.N k ^ (cfg.κ * t))⁻¹ := by
      rw [show -cfg.κ * t = -(cfg.κ * t) by ring, Real.rpow_neg hN.le]
    calc
      q ≤ (cfg.N k ^ (cfg.κ * t) / cfg.K k)⁻¹ := inv_anti₀ (div_pos hpow hK0) hlo
      _ = _ := by rw [inv_div, hneg]; rfl
  have hHsq : H ^ 2 = cfg.N k ^ (m / 5) := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have hbase' : 2 * D * H ^ 2 ≤ cfg.N k ^ (-m) := by
    calc
      _ ≤ 2 * (48 * cfg.K k ^ 4 * (cfg.K k * cfg.N k ^ (-cfg.κ * t))) * H ^ 2 := by
        dsimp [D]
        gcongr
      _ = 96 * cfg.K k ^ 5 * cfg.N k ^ (-cfg.κ * t + m / 5) := by
        rw [Real.rpow_add hN, ← hHsq]
        ring
      _ ≤ _ := hbase.le
  have hD1 : D ≤ 1 := by
    have hH2 := one_le_pow₀ hH (n := 2)
    have hh := mul_le_mul_of_nonneg_left hH2 hD
    have hξ1 := Real.rpow_le_one_of_one_le_of_nonpos (hN1 k) (show -m ≤ 0 by linarith)
    nlinarith
  have hsignal' : (1 + 864 * cfg.K k ^ 2 * H) * D ≤ cfg.N k ^ (-(r + v)) := by
    have hKH : 1 ≤ cfg.K k ^ 2 * H := by
      have hK2 := one_le_pow₀ hK (n := 2)
      nlinarith
    have hcoeff : 1 + 864 * cfg.K k ^ 2 * H ≤ 865 * cfg.K k ^ 2 * H := by linarith
    calc
      _ ≤ (865 * cfg.K k ^ 2 * H) * D := mul_le_mul_of_nonneg_right hcoeff hD
      _ ≤ (865 * cfg.K k ^ 2 * H) *
          (48 * cfg.K k ^ 4 * (cfg.K k * cfg.N k ^ (-cfg.κ * t))) := by
        dsimp [D]
        gcongr
      _ = 41520 * cfg.K k ^ 7 * cfg.N k ^ (-cfg.κ * t + m / 10) := by
        rw [Real.rpow_add hN]
        dsimp [H]
        ring
      _ ≤ _ := hsignal.le
  exact ⟨hD1, hbase', hsignal'⟩

end Data

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
