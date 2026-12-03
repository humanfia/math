import Submission.Lib.K4ModelReduction.GraphCoordinates
import Submission.Lib.K4ModelReduction.SlopeSmoothing

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-! The exact slope-density ceiling for the finite family in DK4. -/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory

/-- The cardinality and separation assumptions of DK4 give a normalized
smoothed slope prior with only a quadratic loss in the logarithmic scale. -/
theorem discrete_smoothed_slope_bound
    {n k : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 4)) {c : ℝ}
    (hc : 0 < c)
    (hcount : c * (2 : ℝ) ^ (3 * k) / ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ))
    (hhead : ∀ i, v i 0 = 1)
    (hsep : ∀ i j, i ≠ j → (2 : ℝ) ^ (-(k : ℤ)) ≤ ‖v i - v j‖) :
    IsProbabilityMeasure (smoothedSlopeLaw (fun i => spatialTail (v i))
      ((2 : ℝ) ^ (-(k : ℤ)))) ∧
    smoothedSlopeLaw (fun i => spatialTail (v i)) ((2 : ℝ) ^ (-(k : ℤ))) ≤
      ENNReal.ofReal (48 * ((k : ℝ) + 1) ^ 2 / (Real.pi * c)) • volume := by
  have hδ : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hnreal : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have hn : 0 < n := by exact_mod_cast hnreal
  have hscale : (2 : ℝ) ^ (3 * k) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 = 1 := by
    rw [show 3 * k = k * 3 by omega, pow_mul, zpow_neg, zpow_natCast, ← mul_pow,
      mul_inv_cancel₀ (by positivity)]
    norm_num
  have hmass : c / ((k : ℝ) + 1) ^ 2 ≤
      (n : ℝ) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 := by
    calc
      c / ((k : ℝ) + 1) ^ 2 =
          c / ((k : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (3 * k) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3) := by rw [hscale, mul_one]
      _ = (c * (2 : ℝ) ^ (3 * k) / ((k : ℝ) + 1) ^ 2) *
          ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 := by ring
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
  have hsep' : ∀ i j : Fin n, i ≠ j →
      (2 : ℝ) ^ (-(k : ℤ)) ≤ dist (spatialTail (v i)) (spatialTail (v j)) := by
    intro i j hij
    rw [dist_spatialTail_of_equal_head (v i) (v j) ((hhead i).trans (hhead j).symm)]
    exact hsep i j hij
  refine ⟨smoothedSlopeLaw_isProbabilityMeasure _ hn hδ, ?_⟩
  have hbound := smoothedSlopeLaw_le_volume (fun i => spatialTail (v i)) hδ
    (show 0 < c / ((k : ℝ) + 1) ^ 2 by positivity) hsep' hmass
  have heq : 48 / (Real.pi * (c / ((k : ℝ) + 1) ^ 2)) =
      48 * ((k : ℝ) + 1) ^ 2 / (Real.pi * c) := by
    field_simp
  rwa [heq] at hbound

end Submission.Lib.K4ModelReduction
