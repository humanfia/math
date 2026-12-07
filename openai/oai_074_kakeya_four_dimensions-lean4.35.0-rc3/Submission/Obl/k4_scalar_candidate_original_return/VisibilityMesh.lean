import Submission.Obl.k4_scalar_candidate_original_return.Core.Cells

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MvPolynomial

/-- A fixed gap in the original base-mesh exponent controls every quadratic
with a given coefficient budget, uniformly on a bounded original base box. -/
lemma quadratic_mesh_variation {N K B r S : ℝ} (hN : 2 ≤ N)
    (hK : 1 ≤ K) (hKN : K ≤ N) (hgap : B + 1 + S + 7 ≤ r)
    (P : Poly) (hP : P.totalDegree ≤ 2) (hcoeff : ∀ d, |P.coeff d| ≤ N ^ B)
    (z z' : Fin 2 → ℝ) (hz : ∀ i, |z i| ≤ 3 * K) (hz' : ∀ i, |z' i| ≤ 3 * K)
    (hdist : ∀ i, |z i - z' i| ≤ N ^ (-r)) :
    |eval z P - eval z' P| ≤ N ^ (-S) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  have hK0 : 0 < K := by linarith only [hK]
  have hC : (80 : ℝ) ≤ N ^ (7 : ℕ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 7
    norm_num at hh
    linarith only [hh]
  have hsmall : 80 * N ^ (-7 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hN0.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    exact (div_le_one (pow_pos hN0 7)).mpr hC
  have hpow : N ^ B * N * N ^ (-r) = N ^ (B + 1 - r) := by
    calc
      _ = N ^ B * N ^ (1 : ℝ) * N ^ (-r) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1
  calc
    _ ≤ 10 * N ^ B * (1 + 3 * K) * (|z 0 - z' 0| + |z 1 - z' 1|) :=
      Cells.quad_lipschitz P hP hcoeff z z' hz hz'
    _ ≤ 10 * N ^ B * (4 * N) * (2 * N ^ (-r)) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hKN, hN]
      · linarith only [hdist 0, hdist 1]
      · positivity
      · positivity
    _ = 80 * N ^ (B + 1 - r) := by
      calc
        _ = 80 * (N ^ B * N * N ^ (-r)) := by ring
        _ = _ := by rw [hpow]
    _ ≤ 80 * N ^ (-S + (-7)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hgap])) (by norm_num)
    _ = N ^ (-S) * (80 * N ^ (-7 : ℝ)) := by rw [Real.rpow_add hN0]; ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall
        (Real.rpow_pos_of_pos hN0 (-S)).le


lemma mesh_le_half_block {N R Δ r : ℝ} (hN : 2 ≤ N) (hΔ : 0 < Δ)
    (hΔfine : Δ⁻¹ ≤ N ^ (R + 1)) (hgap : R + 2 ≤ r) :
    N ^ (-r) ≤ Δ / 2 := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  have hlower : (N ^ (R + 1))⁻¹ ≤ Δ := by
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr hΔ) hΔfine
  have hmesh : 2 * N ^ (-r) ≤ Δ := by
    calc
      _ ≤ N * N ^ (-r) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = N ^ (1 - r) := by
        calc
          _ = N ^ (1 : ℝ) * N ^ (-r) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN0]; congr 1
      _ ≤ N ^ (-(R + 1)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hgap])
      _ = (N ^ (R + 1))⁻¹ := Real.rpow_neg hN0.le _
      _ ≤ Δ := hlower
  linarith only [hmesh]

end Submission.Obl.k4_scalar_candidate_original_return
