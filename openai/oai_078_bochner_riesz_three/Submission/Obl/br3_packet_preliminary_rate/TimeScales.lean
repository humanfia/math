-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/TimeScales.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.TimeBoxes

namespace Submission.Obl.br3_packet_preliminary_rate.TimeScales

open Set

noncomputable def radius (lam ε t : ℝ) : ℝ := lam ^ (-(1 : ℝ) / 2) * ε ^ (-(t / 2))

theorem radius_pos {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (t : ℝ) :
    0 < radius lam ε t :=
  mul_pos (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos hε _)

theorem radius_sq {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (t : ℝ) :
    radius lam ε t ^ 2 = lam⁻¹ * ε ^ (-t) := by
  rw [radius, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]
  norm_num [Real.rpow_neg_one]

theorem uncertainty {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (t : ℝ) :
    lam * radius lam ε t ^ 2 * ε ^ t = 1 := by
  rw [radius_sq hlam hε, Real.rpow_neg hε.le]
  have hp : ε ^ t ≠ 0 := (Real.rpow_pos_of_pos hε t).ne'
  field_simp

theorem position_radius {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (t : ℝ) :
    (lam * radius lam ε t)⁻¹ = lam ^ (-(1 : ℝ) / 2) * ε ^ (t / 2) := by
  have hprod : (lam * radius lam ε t) *
      (lam ^ (-(1 : ℝ) / 2) * ε ^ (t / 2)) = 1 := by
    calc
      _ = lam * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) *
          (ε ^ (-(t / 2)) * ε ^ (t / 2)) := by dsimp [radius]; ring
      _ = lam * lam ^ (-(1 : ℝ)) * ε ^ (0 : ℝ) := by
        rw [← Real.rpow_add hlam, ← Real.rpow_add hε]
        norm_num
      _ = 1 := by rw [Real.rpow_neg_one, Real.rpow_zero, mul_one, mul_inv_cancel₀ hlam.ne']
  exact inv_eq_of_mul_eq_one_right hprod

theorem radius_le_one {lam ε t : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hε1 : ε < 1)
    (ht : t ≤ Real.log lam / Real.log (1 / ε)) : radius lam ε t ≤ 1 := by
  have hell : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
  have hmul := (le_div_iff₀ hell).mp ht
  have hr := radius_pos hlam hε t
  apply (Real.log_le_log_iff hr zero_lt_one).mp
  rw [Real.log_one, radius, Real.log_mul (Real.rpow_pos_of_pos hlam _).ne'
    (Real.rpow_pos_of_pos hε _).ne', Real.log_rpow hlam, Real.log_rpow hε]
  simp only [one_div, Real.log_inv] at hmul
  nlinarith

/-- The literal midpoint and ceil depth satisfy the nearby-time Bessel
condition, uniformly over both endpoints of the closed time interval. -/
theorem box_uncertainty {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (t : ℝ)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    |lam * radius lam ε t ^ 2 *
      (c - TimeBoxes.center ⌈t * Real.logb 2 (1 / ε)⌉₊
        (TimeBoxes.index ⌈t * Real.logb 2 (1 / ε)⌉₊ c))| ≤ 1 := by
  have hdist := (TimeBoxes.abs_sub_center_le ⌈t * Real.logb 2 (1 / ε)⌉₊ hc).trans
    (TimeBoxes.length_le_rpow (t := t) hε)
  rw [abs_mul, abs_of_nonneg (mul_nonneg hlam.le (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hdist (mul_nonneg hlam.le (sq_nonneg _))).trans_eq
    (uncertainty hlam hε t)

end Submission.Obl.br3_packet_preliminary_rate.TimeScales
