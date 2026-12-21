import Submission.Obl.k4_raw_localized_native_systems.Packing.FramePowers

namespace Submission.Obl.k4_raw_localized_native_systems.Window

open Submission.Obl.k4_finite_width_output_exclusion
open Pairing Packing

/-- A later homogeneous width gap gives the actual fixed relative width gain
against each earlier frame. The earlier block and its full determinant remain
in the comparison. -/
theorem relative_width_of_homogeneous_gap {p : Data} (hp : Valid p) {k M D : ℕ}
    {W : Atlas p k} {e : Fin W.C} {κ r q nw band width later A h ε gC : ℝ}
    (hW : WChart p k W M D κ r e) (hκ : 0 < κ) (hκN : κ ≤ p.N k ^ ε)
    (hqtime : q = 1 / (2 : ℝ) ^ W.T) (hT : (2 : ℝ) ^ W.T ≤ p.N k ^ h)
    (hexact : p.N k ^ (-width) = |(W.Q e).det| * (4 : ℝ) ^ W.T)
    (hband : |width - nw| ≤ band) (hgC : 0 ≤ gC)
    (hcurrent : gC ≤ p.N k ^ (-later + A))
    (hgap : nw + band + 2 * h + ε + 4 + A ≤ later) :
    gC ≤ minorWidth (W.Q e) / ((2 : ℝ) ^ W.T * p.N k ^ (4 : ℕ)) := by
  have hN := hp.scale_ge_one k
  have hN0 := hp.scale_pos k
  have hq : 0 < q := by rw [hqtime]; positivity
  have hmajorPos : 0 < ‖longCol (W.Q e)‖ := longCol_norm_pos hW.det_ne
  have hmajor := chart_major_bound hW le_rfl hqtime
  have hdet := (determinant_band_bounds hN hqtime hexact hband).1
  have hminor : q * p.N k ^ (-nw - band) / κ ≤ minorWidth (W.Q e) := by
    calc
      _ = (q ^ 2 * p.N k ^ (-nw - band)) / (κ * q) := by field_simp
      _ ≤ |(W.Q e).det| / (κ * q) :=
        div_le_div_of_nonneg_right hdet (by positivity)
      _ ≤ |(W.Q e).det| / ‖longCol (W.Q e)‖ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hmajorPos hmajor
      _ = _ := rfl
  have hqpow : p.N k ^ (-h) ≤ q := by
    rw [Real.rpow_neg hN0.le, hqtime, one_div]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hN0 _) (by positivity)).mpr hT
  have hpower : gC * p.N k ^ (4 : ℕ) * κ ≤ q ^ 2 * p.N k ^ (-nw - band) := by
    calc
      _ ≤ p.N k ^ (-later + A) * p.N k ^ (4 : ℕ) * p.N k ^ ε := by gcongr
      _ = p.N k ^ (-later + A + 4 + ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        norm_num
      _ ≤ p.N k ^ (-nw - band - 2 * h) :=
        Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hgap])
      _ = (p.N k ^ (-h)) ^ 2 * p.N k ^ (-nw - band) := by
        rw [pow_two, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ q ^ 2 * p.N k ^ (-nw - band) := by gcongr
  have hrelative : gC ≤ minorWidth (W.Q e) * q / p.N k ^ (4 : ℕ) := by
    rw [le_div_iff₀ (by positivity : 0 < p.N k ^ (4 : ℕ))]
    calc
      _ ≤ (q ^ 2 * p.N k ^ (-nw - band)) / κ := (le_div_iff₀ hκ).mpr hpower
      _ = (q * p.N k ^ (-nw - band) / κ) * q := by ring
      _ ≤ minorWidth (W.Q e) * q := mul_le_mul_of_nonneg_right hminor hq.le
  convert hrelative using 1
  rw [hqtime]
  field_simp

end Submission.Obl.k4_raw_localized_native_systems.Window
