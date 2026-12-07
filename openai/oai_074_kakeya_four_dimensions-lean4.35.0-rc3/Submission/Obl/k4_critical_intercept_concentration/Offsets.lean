/- Adapted from this LOT tree, obligation o201, session x0697, commit 74bd9a876bac,
   Submission/Obl/k4_horizontal_critical_rate_candidates/Offsets.lean.
   Original source attributions below are preserved. -/
import Submission.Obl.k4_critical_intercept_concentration.Inherited.AffinePrimitive

namespace Submission.Obl.k4_critical_intercept_concentration

open Inherited

/-- A positive-mass midpoint bin has a bounded affine offset in the ORIGINAL
hidden units. This supplies the coefficient budget of the restored test. -/
theorem midpoint_bin_offset_bound (L : Fin 4 → ℝ) (b : Fin 6 → ℝ)
    (K M a t : ℝ) (j : ℤ) (hK : 1 ≤ K) (hM : 1 ≤ M) (ha : 0 < a) (ha1 : a ≤ 1)
    (hL₀ : L 0 = 0) (hL : ∀ e : Fin 3, |L e.succ| ≤ M) (ht : |t| ≤ 1)
    (hhidden : |b 2 + t * b 5| ≤ K) (hZ : |b 0 + t * b 3| ≤ 3 * K)
    (hY : |b 1 + t * b 4| ≤ 6 * K ^ 2)
    (hbin : ⌊(affineResidualIntercept L b + t * affineResidualSlope L b) / a⌋ = j) :
    |a * (j : ℝ)| ≤ 12 * K ^ 2 * M := by
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hval : |affineResidualIntercept L b + t * affineResidualSlope L b| ≤
      K + M + M * (3 * K) + M * (6 * K ^ 2) := by
    have heq : affineResidualIntercept L b + t * affineResidualSlope L b =
        (b 2 + t * b 5) - L 1 * t - L 2 * (b 0 + t * b 3) - L 3 * (b 1 + t * b 4) := by
      dsimp [affineResidualIntercept, affineResidualSlope]
      rw [hL₀]
      ring
    rw [heq]
    calc
      _ ≤ |b 2 + t * b 5| + |L 1 * t| + |L 2 * (b 0 + t * b 3)| +
          |L 3 * (b 1 + t * b 4)| :=
        (abs_sub _ _).trans
          (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ K + M + M * (3 * K) + M * (6 * K ^ 2) := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add hhidden
            rw [abs_mul]
            exact (mul_le_mul (hL 0) ht (abs_nonneg _) hM0).trans_eq (mul_one _)
          · rw [abs_mul]
            exact mul_le_mul (hL 1) hZ (abs_nonneg _) hM0
        · rw [abs_mul]
          exact mul_le_mul (hL 2) hY (abs_nonneg _) hM0
  have hround := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error ha
    (affineResidualIntercept L b + t * affineResidualSlope L b)
  rw [hbin] at hround
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hKsq1 : 1 ≤ K ^ 2 := by nlinarith
  have hMM : M ≤ K ^ 2 * M := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hKsq1 hM0
  have hKK : K ≤ K ^ 2 * M := by
    exact hKsq.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM (sq_nonneg K))
  have hKM : K * M ≤ K ^ 2 * M := mul_le_mul_of_nonneg_right hKsq hM0
  have haM : a ≤ K ^ 2 * M := ha1.trans (hM.trans hMM)
  calc
    |a * (j : ℝ)| ≤ |(affineResidualIntercept L b + t * affineResidualSlope L b) - a * (j : ℝ)| +
        |affineResidualIntercept L b + t * affineResidualSlope L b| := by
      simpa only [abs_sub_comm, sub_zero] using
        abs_sub_le (a * (j : ℝ)) (affineResidualIntercept L b + t * affineResidualSlope L b) 0
    _ ≤ a + (K + M + M * (3 * K) + M * (6 * K ^ 2)) := add_le_add hround hval
    _ ≤ _ := by nlinarith only [haM, hKK, hMM, hKM]

end Submission.Obl.k4_critical_intercept_concentration
