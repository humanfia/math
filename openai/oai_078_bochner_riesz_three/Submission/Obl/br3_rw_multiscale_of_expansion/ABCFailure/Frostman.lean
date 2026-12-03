import Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure.Counting

/-!
The two-scale construction was reported by LOT session x0108 on o019,
2026-10-20T12:33Z. The proofs in this module are written here from that
informal construction, using only the pinned Mathlib and this workspace.
-/

namespace Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure

open Finset

noncomputable def delta (M : ℕ) : ℝ := 1 / (M : ℝ) ^ 4

theorem delta_pos {M : ℕ} (hM : 0 < M) : 0 < delta M := by
  unfold delta
  positivity

theorem nat_le_cube {M : ℕ} (hM : 0 < M) : M ≤ M ^ 3 := by
  calc
    M = M * 1 := by simp
    _ ≤ M * M ^ 2 := Nat.mul_le_mul_left M (one_le_pow₀ hM)
    _ = M ^ 3 := by ring

/-- The block set has normalized 1/3-dimensional ball bounds at every
radius from the fine scale to one. -/
theorem blockSet_frostman {M : ℕ} (hM : 0 < M) (x r : ℝ)
    (hrlo : delta M ≤ r) (hrhi : r ≤ 1) :
    (((blockSet M (M ^ 3) (delta M)).filter (fun y => |y - x| ≤ r)).card : ℝ) ≤
      3 * r ^ (1 / 3 : ℝ) * (blockSet M (M ^ 3) (delta M)).card := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hr : 0 < r := (delta_pos hM).trans_le hrlo
  have hroot : 0 ≤ r ^ (1 / 3 : ℝ) := Real.rpow_nonneg hr.le _
  have hrootcube : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (n := 3) hr.le (by decide))
  rw [blockSet_card hM (nat_le_cube hM) (delta_pos hM), Nat.cast_pow]
  by_cases hsmall : r ≤ 1 / (M : ℝ) ^ 3
  · have hcount := blockSet_fine_count M (M ^ 3) (x := x) (delta_pos hM) hr.le
    have hratio : 1 ≤ r / delta M := (one_le_div (delta_pos hM)).mpr hrlo
    have hprod : r * (M : ℝ) ^ 3 ≤ 1 := by
      have hh := (le_div_iff₀ (pow_pos hm 3)).mp hsmall
      simpa only [one_mul] using hh
    have hsq : (r * (M : ℝ) ^ 3) ^ 2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ r * (M : ℝ) ^ 3) hprod 2
      simpa using hh
    have hcube : (r * (M : ℝ) ^ 2) ^ 3 ≤ (r ^ (1 / 3 : ℝ)) ^ 3 := by
      calc
        _ = r * (r * (M : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hsq hr.le
        _ = _ := by rw [hrootcube, mul_one]
    have hcompare : r * (M : ℝ) ^ 2 ≤ r ^ (1 / 3 : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) hroot (by decide : (3 : ℕ) ≠ 0)).mp hcube
    calc
      _ ≤ 2 * r / delta M + 1 := hcount
      _ ≤ 2 * r / delta M + r / delta M := add_le_add le_rfl hratio
      _ = 3 * r / delta M := by ring
      _ = 3 * (r * (M : ℝ) ^ 2) * (M : ℝ) ^ 2 := by unfold delta; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcompare (by norm_num)) (sq_nonneg _)
  · have hcount := blockSet_coarse_count M (M ^ 3) (x := x)
      (pow_pos hM 3) (delta_pos hM) hr.le
    have hrroot : r ≤ r ^ (1 / 3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hr hrhi (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hcube : (1 / (M : ℝ)) ^ 3 ≤ (r ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [hrootcube, div_pow, one_pow]
      exact (lt_of_not_ge hsmall).le
    have hinv : 1 / (M : ℝ) ≤ r ^ (1 / 3 : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) hroot (by decide : (3 : ℕ) ≠ 0)).mp hcube
    have hMroot : (M : ℝ) ≤ r ^ (1 / 3 : ℝ) * (M : ℝ) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg (M : ℝ))
      have heq : (1 / (M : ℝ)) * (M : ℝ) ^ 2 = M := by field_simp
      rwa [heq] at hh
    have heq : (M : ℝ) * (2 * r / (((M ^ 3 : ℕ) : ℝ) * delta M) + 1) =
        2 * r * (M : ℝ) ^ 2 + M := by
      unfold delta
      push_cast
      field_simp
    rw [heq] at hcount
    have hh := mul_le_mul_of_nonneg_right hrroot (sq_nonneg (M : ℝ))
    linarith

end Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure
