import Submission.Obl.k4_contact_affine_residual_candidate_transfer.SlopeNumerics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

theorem native_base_ratio_power_bound {N K B : ℝ} (hN : 2 ≤ N)
    (hK : 1 ≤ K) (hKN : K ≤ N) :
    ((2 * K + 5) * K) / N ^ (-B) ≤ N ^ (B + 5) := by
  have hN₀ : 0 < N := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hcube : (8 : ℝ) ≤ N ^ (3 : ℕ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 3
    norm_num at hh
    exact hh
  have hβ : (2 * K + 5) * K ≤ N ^ (5 : ℕ) := by
    calc
      _ ≤ (7 * K) * K := mul_le_mul_of_nonneg_right (by linarith) hK₀
      _ = 7 * K ^ 2 := by ring
      _ ≤ 7 * N ^ (2 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀ hKN 2) (by norm_num)
      _ ≤ N ^ (3 : ℕ) * N ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith : (7 : ℝ) ≤ N ^ (3 : ℕ)) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = ((2 * K + 5) * K) * N ^ B := by rw [Real.rpow_neg hN₀.le, div_inv_eq_mul]
    _ ≤ N ^ (5 : ℕ) * N ^ B := mul_le_mul_of_nonneg_right hβ (Real.rpow_nonneg hN₀.le _)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hN₀]; congr 1; ring

theorem native_trace_value_power_bound {N K a : ℝ} (hN : 2 ≤ N)
    (hK : 0 ≤ K) (hKN : K ≤ N) (ha : a ≤ 1) : 3 * K * a ≤ N ^ (3 : ℕ) := by
  have hN₀ : 0 ≤ N := by linarith
  have hsquare : (3 : ℝ) ≤ N ^ (2 : ℕ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 2
    norm_num at hh
    linarith
  calc
    _ ≤ 3 * K := mul_le_of_le_one_right (by positivity) ha
    _ ≤ 3 * N := mul_le_mul_of_nonneg_left hKN (by norm_num)
    _ ≤ N ^ (2 : ℕ) * N := mul_le_mul_of_nonneg_right hsquare hN₀
    _ = _ := by ring

/-- A polynomial bound on the mesh calibration multiplier has a fixed
exponent, independent of the affine predictor's coefficients. -/
theorem mesh_multiplier_bound {N C K ratio B : ℝ} (hN : 2 ≤ N)
    (hC : 1 ≤ C) (hCN : C ≤ N) (hK : 0 ≤ K) (hratio : 0 ≤ ratio)
    (hB : 0 ≤ B) (hKN : K ≤ N ^ B) (hratioN : ratio ≤ N ^ B) :
    C * (1 + K) ^ C * (1 + ratio) ^ (6 : ℕ) ≤
      N ^ (1 + (B + 1) * C + (B + 1) * 6) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hpow : 1 ≤ N ^ B := Real.one_le_rpow hN1 hB
  have hplus {z : ℝ} (hz : z ≤ N ^ B) : 1 + z ≤ N ^ (B + 1) := by
    calc
      _ ≤ 2 * N ^ B := by linarith
      _ ≤ N ^ B * N := by nlinarith [Real.rpow_nonneg hN0.le B]
      _ = N ^ (B + 1) := by rw [Real.rpow_add hN0, Real.rpow_one]
  have hfirst : (1 + K) ^ C ≤ N ^ ((B + 1) * C) := by
    calc
      _ ≤ (N ^ (B + 1)) ^ C := Real.rpow_le_rpow (by linarith) (hplus hKN) (by linarith)
      _ = _ := (Real.rpow_mul hN0.le _ _).symm
  have hsecond : (1 + ratio) ^ (6 : ℕ) ≤ N ^ ((B + 1) * 6) := by
    calc
      _ ≤ (N ^ (B + 1)) ^ (6 : ℕ) := pow_le_pow_left₀ (by linarith) (hplus hratioN) _
      _ = _ := (Real.rpow_mul_natCast hN0.le _ _).symm
  calc
    _ ≤ N ^ (1 : ℝ) * N ^ ((B + 1) * C) * N ^ ((B + 1) * 6) := by
      gcongr
      simpa only [Real.rpow_one] using hCN
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]

/-- A sufficiently fine original power mesh meets the calibration absorption
condition, once the calibration multiplier has a fixed polynomial bound. -/
theorem calibration_absorption {N A δ r : ℝ} (hN : 2 ≤ N)
    (hδ : 0 ≤ δ) (hA : A ≤ N ^ r) (hfine : δ ≤ N ^ (-r - 1)) :
    A * δ ≤ (1 : ℝ) / 2 := by
  have hN0 : 0 < N := by linarith
  calc
    _ ≤ N ^ r * N ^ (-r - 1) :=
      mul_le_mul hA hfine hδ (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-1 : ℝ) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ = N⁻¹ := Real.rpow_neg_one _
    _ ≤ (1 : ℝ) / 2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hN

/-- An additive calibrated correction bound is within the homogeneous
coefficient envelope in the frozen candidate conclusion. -/
theorem correction_bound_to_homogeneous {N F P E r R q : ℝ}
    (hN : 1 ≤ N) (hF : 0 ≤ F) (hP : 0 ≤ P) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hR : 1 ≤ R) (hE : E ≤ N ^ r) (hq : |q| ≤ F + E) :
    |q| ≤ N ^ R * (1 + F + P) ^ R := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hNr : 1 ≤ N ^ r := Real.one_le_rpow hN hr
  have hbase : 1 ≤ 1 + F + P := by linarith
  have hbaseR : 1 + F + P ≤ (1 + F + P) ^ R := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hR
  calc
    _ ≤ F + E := hq
    _ ≤ N ^ r * (1 + F + P) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hNr) hF,
        mul_nonneg (Real.rpow_nonneg hN0.le r) hP]
    _ ≤ N ^ R * (1 + F + P) ^ R :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN hrR) hbaseR
        (by linarith) (Real.rpow_nonneg hN0.le R)

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
