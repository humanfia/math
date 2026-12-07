import Mathlib

/-! Fixed exponent arithmetic for the initial chart-count bound. -/

namespace Submission.Obl.k4_scalar_initial_true_horizon

/-- A polynomial lower mass floor and polynomial world count give a single
polynomial bound on the number of selected charts. -/
theorem initial_count_power_bound {N W η count A C B : ℝ}
    (hN : 1 ≤ N) (hW0 : 0 ≤ W) (hW : W ≤ N ^ A) (hη : N ^ (-C) ≤ η)
    (hcount : count ≤ W / η) (hB : A + C ≤ B) : count ≤ N ^ B := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hη0 : 0 < N ^ (-C) := Real.rpow_pos_of_pos hN0 _
  calc
    count ≤ W / η := hcount
    _ ≤ W / N ^ (-C) := div_le_div_of_nonneg_left hW0 hη0 hη
    _ ≤ N ^ A / N ^ (-C) := div_le_div_of_nonneg_right hW hη0.le
    _ = N ^ (A + C) := by rw [← Real.rpow_sub hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hB

/-- Reciprocal-width and time-exponent bounds give a common true mass floor.
The requested loss enters only through `eps <= 1`, so its exponent is uniform. -/
theorem initial_true_floor_lower {N J D f b t ε : ℝ}
    (hN : 1 ≤ N) (hJ : 0 < J) (hD : 0 < D) (hε : ε ≤ 1)
    (hJinv : J⁻¹ ≤ N ^ b) (hDupper : D ≤ N ^ t) :
    N ^ (-(f + b + t + 1)) ≤ N ^ (-f) * J / (N ^ ε * D) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hJlower : N ^ (-b) ≤ J := by
    rw [Real.rpow_neg hN0.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hN0 _) hJ).mpr hJinv
  have hDlower : N ^ (-t) ≤ D⁻¹ := by
    have hh := one_div_le_one_div_of_le hD hDupper
    simpa only [one_div, Real.rpow_neg hN0.le] using hh
  have hElower : N ^ (-(1 : ℝ)) ≤ N ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc
    _ = (N ^ (-f) * N ^ (-b)) * (N ^ (-(1 : ℝ)) * N ^ (-t)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ (N ^ (-f) * J) * (N ^ (-ε) * D⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJlower (Real.rpow_nonneg hN0.le _))
        (mul_le_mul hElower hDlower (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hN0.le _))
        (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_neg hN0.le ε]; field_simp

end Submission.Obl.k4_scalar_initial_true_horizon
