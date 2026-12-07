import Submission.Obl.k4_scalar_candidate_original_return.Defs

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MvPolynomial

/-- The old-graph rectangle bound and a candidate's fixed coefficient range
supply a fixed original coefficient budget for their scaled difference. -/
lemma residual_original_coefficient_budget {N K Δ C R s : ℝ} (hN : 2 ≤ N)
    (hK : 1 ≤ K) (hKN : K ≤ N) (hΔ : 0 < Δ)
    (hΔfine : Δ⁻¹ ≤ N ^ (R + 1)) (hC : 0 ≤ C) (hCN : C ≤ N)
    (hR : 1 < R) (hs : s ≤ R) (P F : Poly)
    (hP : ∀ d, |P.coeff d| ≤ N ^ R)
    (hF : ∀ d, |F.coeff d| ≤ C * K ^ 3 / Δ ^ 2) :
    ∀ d, |(MvPolynomial.C (N ^ s) * (P - F)).coeff d| ≤ N ^ (3 * R + 7) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  have hK0 : 0 < K := by linarith only [hK]
  have hsq : (N ^ (R + 1)) ^ (2 : ℕ) = N ^ (2 * R + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    ring
  have hF' (d : Fin 2 →₀ ℕ) : |F.coeff d| ≤ N ^ (2 * R + 6) := by
    calc
      _ ≤ C * K ^ 3 / Δ ^ 2 := hF d
      _ = C * K ^ 3 * (Δ⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ N * N ^ (3 : ℕ) * (N ^ (R + 1)) ^ (2 : ℕ) := by gcongr
      _ = N ^ (1 : ℝ) * N ^ ((3 : ℕ) : ℝ) * N ^ (2 * R + 2) := by rw [hsq, Real.rpow_one, Real.rpow_natCast]
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have hsum (d : Fin 2 →₀ ℕ) : |P.coeff d| + |F.coeff d| ≤ N ^ (2 * R + 7) := by
    have hpow : N ^ R ≤ N ^ (2 * R + 6) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hR])
    calc
      _ ≤ 2 * N ^ (2 * R + 6) := by linarith only [hP d, hF' d, hpow]
      _ ≤ N * N ^ (2 * R + 6) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by
        calc
          _ = N ^ (1 : ℝ) * N ^ (2 * R + 6) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  intro d
  rw [coeff_C_mul, coeff_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN0 s)]
  calc
    _ ≤ N ^ s * (|P.coeff d| + |F.coeff d|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ N ^ R * N ^ (2 * R + 7) := mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hN1 hs) (hsum d) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end Submission.Obl.k4_scalar_candidate_original_return
