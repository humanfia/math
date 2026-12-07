import Mathlib
set_option autoImplicit false
namespace Submission.Obl.k4_scalar_pair_atlas_assembly
lemma residual_budget {N L a e ε σ R : ℝ} (hN : 1 ≤ N)
    (ha : 1 ≤ a) (he : 0 < e) (hσ : 0 < σ) (hσε : σ ≤ ε / 8)
    (hR₀ : 0 ≤ R) (hR : R ≤ 2 * N ^ e) (hconst : 20000 ≤ N ^ (ε / 2)) :
    48 * R ^ 2 * N ^ σ * N ^ (-L) +
      144 * N ^ (-L + a * e) * (3 + 8 * N ^ (2 * σ)) ^ 2 ≤
      N ^ ε * N ^ (-(L - (a + 10) * e)) := by
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hX : 1 ≤ N ^ (2 * σ) := Real.one_le_rpow hN (by positivity)
  have hpoly : (3 + 8 * N ^ (2 * σ)) ^ 2 ≤ 121 * (N ^ (2 * σ)) ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ N ^ (2 * σ) - 1 by linarith)
      (show 0 ≤ 57 * N ^ (2 * σ) + 9 by positivity)
    nlinarith
  have hpowe : (N ^ e) ^ 2 = N ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
    congr 1
    norm_num
    ring
  have hpows : (N ^ (2 * σ)) ^ 2 = N ^ (4 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
    congr 1
    norm_num
    ring
  have hfirst : 48 * R ^ 2 * N ^ σ * N ^ (-L) ≤
      192 * N ^ (-L + 2 * e + σ) := by
    calc
      48 * R ^ 2 * N ^ σ * N ^ (-L) ≤
          48 * (2 * N ^ e) ^ 2 * N ^ σ * N ^ (-L) := by gcongr
      _ = 192 * N ^ (-L + 2 * e + σ) := by
        rw [mul_pow, hpowe]
        rw [show -L + 2 * e + σ = 2 * e + σ + -L by ring,
          Real.rpow_add hNp, Real.rpow_add hNp]
        ring
  have hsecond : 144 * N ^ (-L + a * e) * (3 + 8 * N ^ (2 * σ)) ^ 2 ≤
      17424 * N ^ (-L + a * e + 4 * σ) := by
    calc
      144 * N ^ (-L + a * e) * (3 + 8 * N ^ (2 * σ)) ^ 2 ≤
          144 * N ^ (-L + a * e) * (121 * (N ^ (2 * σ)) ^ 2) := by gcongr
      _ = 17424 * N ^ (-L + a * e + 4 * σ) := by
        rw [hpows, Real.rpow_add hNp (-L + a * e) (4 * σ)]
        ring
  have hae : e ≤ a * e := by nlinarith
  have hr1 : -L + 2 * e + σ ≤ -L + (a + 10) * e + ε / 2 := by nlinarith
  have hr2 : -L + a * e + 4 * σ ≤ -L + (a + 10) * e + ε / 2 := by nlinarith
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hN hr1
  have hpow2 := Real.rpow_le_rpow_of_exponent_le hN hr2
  have hx : 0 ≤ N ^ (-L + (a + 10) * e + ε / 2) := by positivity
  calc
    48 * R ^ 2 * N ^ σ * N ^ (-L) +
        144 * N ^ (-L + a * e) * (3 + 8 * N ^ (2 * σ)) ^ 2 ≤
        17616 * N ^ (-L + (a + 10) * e + ε / 2) := by nlinarith
    _ ≤ N ^ (ε / 2) * N ^ (-L + (a + 10) * e + ε / 2) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hx
    _ = N ^ ε * N ^ (-(L - (a + 10) * e)) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      congr 1
      ring
lemma compatibility_budget {N ε σ : ℝ} (hN : 1 ≤ N) (hσ : 0 < σ)
    (hσε : σ ≤ ε / 8) (hconst : 4000000 ≤ N ^ (ε / 4)) :
    2 * (8 * (7 * N ^ (2 * σ)) + 1) * (3 : ℝ) ^ 9 ≤ N ^ (ε / 2) := by
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hX : 1 ≤ N ^ (2 * σ) := Real.one_le_rpow hN (by positivity)
  have hpow : N ^ (2 * σ) ≤ N ^ (ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  calc
    2 * (8 * (7 * N ^ (2 * σ)) + 1) * (3 : ℝ) ^ 9 ≤
        2243862 * N ^ (2 * σ) := by norm_num; nlinarith
    _ ≤ N ^ (ε / 4) * N ^ (2 * σ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ N ^ (ε / 4) * N ^ (ε / 4) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = N ^ (ε / 2) := by
      rw [← Real.rpow_add hNp]
      congr 1
      ring
lemma frame_trace_budget {N ε σ : ℝ} (hN : 1 ≤ N) (hσ : 0 < σ)
    (hσε : σ ≤ ε / 8) (hconst : 4000000 ≤ N ^ (ε / 4)) :
    4 * N ^ (2 * σ) ≤ N ^ ε ∧ 2 * N ^ σ ≤ N ^ ε := by
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  constructor
  · calc
      4 * N ^ (2 * σ) ≤ N ^ (ε / 4) * N ^ (2 * σ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = N ^ (ε / 4 + 2 * σ) := (Real.rpow_add hNp _ _).symm
      _ ≤ N ^ ε := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · calc
      2 * N ^ σ ≤ N ^ (ε / 4) * N ^ σ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = N ^ (ε / 4 + σ) := (Real.rpow_add hNp _ _).symm
      _ ≤ N ^ ε := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

end Submission.Obl.k4_scalar_pair_atlas_assembly
