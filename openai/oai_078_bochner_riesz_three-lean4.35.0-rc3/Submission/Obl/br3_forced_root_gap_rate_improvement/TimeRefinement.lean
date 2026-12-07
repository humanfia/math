import Submission.Obl.br3_forced_root_gap_rate_improvement.Model
import Submission.Lib.BR3PacketAssembly.TimeBoxes

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3PacketAssembly

/-- Clipping the closed final dyadic box commutes exactly with coarsening,
including time one. The identity holds even outside the unit interval. -/
theorem timeBox_coarsen (n d : ℕ) (x : ℝ) :
    TimeBoxes.box (n + d) x / (2 : ℤ) ^ d = TimeBoxes.box n x := by
  have hd : (0 : ℤ) < 2 ^ d := by positivity
  have hm : Monotone (fun a : ℤ => a / (2 : ℤ) ^ d) :=
    fun _ _ h => Int.ediv_le_ediv hd h
  unfold TimeBoxes.box
  rw [hm.map_min]
  congr 1
  · rw [pow_add, ← mul_assoc]
    simpa only [Int.cast_pow, Int.cast_ofNat] using
      Int.mul_cast_floor_div_cancel_of_pos hd (x * (2 : ℝ) ^ n)
  · rw [pow_add]
    apply (Int.ediv_eq_iff_of_pos hd).mpr
    constructor <;> nlinarith

/-- The literal ceil depth is monotone, so each endpoint aperture time box
recovers exactly the earlier box used in the prepared coarse grid. -/
theorem timeExponent_mono {e r t : ℝ} (he : 0 < e) (he1 : e < 1) (hrt : r ≤ t) :
    TimeBoxes.exponent e r ≤ TimeBoxes.exponent e t := by
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right hrt
  unfold Real.logb
  exact div_nonneg (Real.log_nonneg (by exact (one_le_div he).mpr he1.le))
    (Real.log_pos (by norm_num)).le

theorem timeBox_at_earlier_depth {e r t : ℝ} (he : 0 < e) (he1 : e < 1)
    (hrt : r ≤ t) (x : ℝ) :
    TimeBoxes.box (TimeBoxes.exponent e r) x =
      TimeBoxes.box (TimeBoxes.exponent e t) x /
        (2 : ℤ) ^ (TimeBoxes.exponent e t - TimeBoxes.exponent e r) := by
  have hn := timeExponent_mono he he1 hrt
  have h := timeBox_coarsen (TimeBoxes.exponent e r)
    (TimeBoxes.exponent e t - TimeBoxes.exponent e r) x
  rw [Nat.add_sub_of_le hn] at h
  exact h.symm

/-- The number of endpoint boxes inside one earlier box costs exactly the
missing time depth, up to the fixed ceiling error. -/
theorem log_time_refinement_bound {e r t : ℝ} (he : 0 < e) (he1 : e < 1)
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    Real.log ((2 : ℝ) ^ (TimeBoxes.exponent e t - TimeBoxes.exponent e r)) ≤
      (t - r) * Real.log (1 / e) + Real.log 2 := by
  have hlog : 0 ≤ Real.logb 2 (1 / e) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg ((one_le_div he).mpr he1.le))
      (Real.log_pos (by norm_num)).le
  have hn := timeExponent_mono he he1 hrt
  have hupper := Nat.ceil_lt_add_one (mul_nonneg (hr.trans hrt) hlog)
  have hlower : r * Real.logb 2 (1 / e) ≤ (TimeBoxes.exponent e r : ℝ) := Nat.le_ceil _
  have hsub : ((TimeBoxes.exponent e t - TimeBoxes.exponent e r : ℕ) : ℝ) ≤
      (t - r) * Real.logb 2 (1 / e) + 1 := by
    rw [Nat.cast_sub hn]
    unfold TimeBoxes.exponent at *
    linarith
  rw [Real.log_pow]
  have h := mul_le_mul_of_nonneg_right hsub (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  unfold Real.logb at h
  have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hne] at h
  nlinarith

/-- Numerical form of the same relative time-box count. -/
theorem time_refinement_count_bound {e r t : ℝ} (he : 0 < e) (he1 : e < 1)
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    (2 : ℝ) ^ (TimeBoxes.exponent e t - TimeBoxes.exponent e r) ≤
      2 * e ^ (-(t - r)) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  have h := log_time_refinement_bound he he1 hr hrt
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos he _).ne',
    Real.log_rpow he]
  rw [one_div, Real.log_inv] at h
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
