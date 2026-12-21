import Submission.Obl.k4_scalar_candidate_original_return.Defs

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

/-- The candidate witness floor divided by the pure cell cap supplies a
subpower fraction of the entire enlarged moving rectangle. -/
lemma visibility_grid_ratio_budget {N K Δ d r s center c σ : ℝ}
    (hN : 1 < N) (hK : 1 ≤ K) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hσ : 0 < σ)
    (hclose : |s - center| ≤ σ / 4)
    (hKsmall : K ≤ N ^ σ) (hconstant : 40 ≤ N ^ σ) :
    8 * K * Δ ^ 2 * N ^ (-8 * σ) ≤
      (N ^ (-d * (s + c) - σ) * Δ ^ 2 / K) * (N ^ (-r)) ^ 2 /
        (5 * K * N ^ (-2 * r - d * (center + c - σ))) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := hN.le
  have hK0 : 0 < K := by linarith only [hK]
  have h3 : (N ^ σ) ^ (3 : ℕ) = N ^ (3 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    ring
  have hcost : 40 * K ^ 3 ≤ N ^ (5 * σ) := by
    calc
      _ ≤ N ^ σ * (N ^ σ) ^ (3 : ℕ) := by gcongr
      _ = N ^ (4 * σ) := by rw [h3, ← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hσ])
  have hexp : -3 * σ ≤ d * (center - s - σ) - σ := by
    have hcs : -σ / 4 ≤ center - s := by linarith only [(abs_le.mp hclose).2]
    have hprod := mul_le_mul_of_nonneg_left hcs hd
    have hdσ := mul_le_mul_of_nonneg_right hd1 hσ.le
    nlinarith only [hprod, hdσ, hσ]
  have hratio : Δ ^ 2 / (5 * K ^ 2) * N ^ (-3 * σ) ≤
      (N ^ (-d * (s + c) - σ) * Δ ^ 2 / K) * (N ^ (-r)) ^ 2 /
        (5 * K * N ^ (-2 * r - d * (center + c - σ))) := by
    have hsq : (N ^ (-r)) ^ (2 : ℕ) = N ^ (-2 * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    have hpow : N ^ (-d * (s + c) - σ) * N ^ (-2 * r) /
        N ^ (-2 * r - d * (center + c - σ)) = N ^ (d * (center - s - σ) - σ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_sub hN0]
      congr 1
      ring
    calc
      _ ≤ Δ ^ 2 / (5 * K ^ 2) * N ^ (d * (center - s - σ) - σ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by positivity)
      _ = _ := by
        rw [← hpow, hsq]
        field_simp
  apply le_trans _ hratio
  have hp : N ^ (-3 * σ) = N ^ (5 * σ) * N ^ (-8 * σ) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  rw [hp]
  calc
    _ = (Δ ^ 2 / (5 * K ^ 2)) * (40 * K ^ 3) * N ^ (-8 * σ) := by
      field_simp; ring
    _ ≤ (Δ ^ 2 / (5 * K ^ 2)) * N ^ (5 * σ) * N ^ (-8 * σ) := by gcongr
    _ = _ := by ring

end Submission.Obl.k4_scalar_candidate_original_return
