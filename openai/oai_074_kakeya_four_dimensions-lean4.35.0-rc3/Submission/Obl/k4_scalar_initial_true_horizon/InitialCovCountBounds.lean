import Submission.Obl.k4_scalar_initial_true_horizon.InitialCountPowers
import Submission.Obl.k4_scalar_initial_true_horizon.InitialCellCharts

/-! The fixed exponent budget for counting maximal covered cells. -/

namespace Submission.Obl.k4_scalar_initial_true_horizon

/-- World, time and finest-level power bounds control the common-floor count. -/
theorem initial_cov_count_power_bound {N W f ε A b t B : ℝ} {T kmax : ℕ}
    (hN : 1 ≤ N) (hW0 : 0 ≤ W) (hW : W ≤ N ^ A) (hε : ε ≤ 1)
    (hlevel : (2 : ℝ) ^ kmax ≤ N ^ b) (htime : (2 : ℝ) ^ T ≤ N ^ t)
    (hB : A + f + b + 2 * t + 1 ≤ B) :
    W / ((N ^ (-f) * (1 / (2 : ℝ) ^ T) / N ^ ε) *
      cellJ (1 / (2 : ℝ) ^ T) kmax) ≤ N ^ B := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hJ : 0 < cellJ (1 / (2 : ℝ) ^ T) kmax := cellJ_pos (by positivity) _
  have hJinv : (cellJ (1 / (2 : ℝ) ^ T) kmax)⁻¹ ≤ N ^ (b + t) := by
    calc
      _ = (2 : ℝ) ^ kmax * (2 : ℝ) ^ T := by simp [cellJ, div_eq_mul_inv]
      _ ≤ N ^ b * N ^ t := mul_le_mul hlevel htime (by positivity)
        (Real.rpow_nonneg hN0.le _)
      _ = _ := (Real.rpow_add hN0 _ _).symm
  have hfloor := initial_true_floor_lower (f := f) hN hJ (by positivity : 0 < (2 : ℝ) ^ T)
    hε hJinv htime
  have hfloor' : N ^ (-(f + (b + t) + t + 1)) ≤
      (N ^ (-f) * (1 / (2 : ℝ) ^ T) / N ^ ε) * cellJ (1 / (2 : ℝ) ^ T) kmax := by
    convert hfloor using 1 <;> ring
  apply initial_count_power_bound hN hW0 hW hfloor' le_rfl
  linarith

end Submission.Obl.k4_scalar_initial_true_horizon
