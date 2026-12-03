import Submission.Obl.k4_contact_regular_quadratic_reconstruction.HomogeneousCalibration

namespace Submission.Obl.k4_contact_regular_quadratic_reconstruction

open MvPolynomial
open Submission.Lib.K4ContactNormalization

noncomputable section

/-- Taylor expansion around an arbitrary affine hidden sheet. The affine
coefficients disappear from the native remainder formula. -/
theorem eval_affine_residual_expansion
    (L : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) :
    eval x P = eval (x ∘ Fin.castSucc) (affineSheetRestriction L P) +
      (x 3 - eval x (affineBase L)) *
        eval (x ∘ Fin.castSucc) (affineSheetRestriction L (pderiv (3 : Fin 4) P)) +
      (x 3 - eval x (affineBase L)) ^ (2 : ℕ) / 2 *
        eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) := by
  rw [eval_affineSheetRestriction, eval_affineSheetRestriction]
  have ht0 := Submission.Lib.K4HiddenQuadratic.eval_update_add P hP x (3 : Fin 4)
    (eval x (affineBase L) - x 3)
  have ht1 := Submission.Lib.K4HiddenQuadratic.eval_update_add_pderiv P hP x (3 : Fin 4)
    (eval x (affineBase L) - x 3)
  rw [show x 3 + (eval x (affineBase L) - x 3) = eval x (affineBase L) by ring] at ht0 ht1
  rw [ht0, ht1]
  ring

/-- Once the two native base jets have been calibrated, their oscillation
controls the original native signal on residual cells. No coefficient of the
affine hidden predictor is present in the bound. -/
theorem native_signal_oscillation_of_affine_residual
    (L : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x y : Fin 4 → ℝ) {H J c E₀ E₁ : ℝ}
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hc : 0 ≤ c)
    (hx : |x 3 - eval x (affineBase L)| ≤ 1)
    (hy : |y 3 - eval y (affineBase L)| ≤ 1)
    (hxy : |(x 3 - eval x (affineBase L)) - (y 3 - eval y (affineBase L))| ≤ c)
    (hd : |eval y (pderiv (3 : Fin 4) P)| ≤ H)
    (hdd : |eval y (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ J)
    (hbase0 : |eval (x ∘ Fin.castSucc) (affineSheetRestriction L P) -
      eval (y ∘ Fin.castSucc) (affineSheetRestriction L P)| ≤ E₀)
    (hbase1 : |eval (x ∘ Fin.castSucc) (affineSheetRestriction L (pderiv (3 : Fin 4) P)) -
      eval (y ∘ Fin.castSucc) (affineSheetRestriction L (pderiv (3 : Fin 4) P))| ≤ E₁) :
    |eval x P - eval y P| ≤ E₀ + E₁ + (H + 2 * J) * c := by
  let u := x 3 - eval x (affineBase L)
  let v := y 3 - eval y (affineBase L)
  let a₀ := eval (x ∘ Fin.castSucc) (affineSheetRestriction L P)
  let b₀ := eval (y ∘ Fin.castSucc) (affineSheetRestriction L P)
  let a₁ := eval (x ∘ Fin.castSucc) (affineSheetRestriction L (pderiv (3 : Fin 4) P))
  let b₁ := eval (y ∘ Fin.castSucc) (affineSheetRestriction L (pderiv (3 : Fin 4) P))
  let d := eval y (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))
  have hjet : |b₁| ≤ H + J := by
    have hh := affineSheetRestriction_derivative_bound L P hP y
      (by norm_num : (0 : ℝ) ≤ 1) (by simpa only [abs_sub_comm] using hy) hd hdd
    simpa only [one_mul] using hh
  change |u| ≤ 1 at hx
  change |v| ≤ 1 at hy
  change |u - v| ≤ c at hxy
  change |d| ≤ J at hdd
  change |a₀ - b₀| ≤ E₀ at hbase0
  change |a₁ - b₁| ≤ E₁ at hbase1
  have hcurv := Submission.Lib.K4HiddenQuadratic.eval_pderiv_pderiv_eq P hP (3 : Fin 4) x y
  have hgap : eval x P - eval y P =
      (a₀ - b₀) + u * (a₁ - b₁) + (u - v) * b₁ + (u ^ 2 - v ^ 2) / 2 * d := by
    rw [eval_affine_residual_expansion L P hP x, eval_affine_residual_expansion L P hP y, hcurv]
    dsimp [u, v, a₀, b₀, a₁, b₁, d]
    ring
  have hsum : |u + v| ≤ 2 := (abs_add_le u v).trans (by linarith only [hx, hy])
  have hsq : |u ^ (2 : ℕ) - v ^ (2 : ℕ)| ≤ 2 * c := by
    rw [show u ^ (2 : ℕ) - v ^ (2 : ℕ) = (u - v) * (u + v) by ring, abs_mul]
    exact (mul_le_mul hxy hsum (abs_nonneg _) hc).trans_eq (by ring)
  have hterm1 : |u| * |a₁ - b₁| ≤ E₁ := by
    exact (mul_le_mul hx hbase1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm2 : |u - v| * |b₁| ≤ c * (H + J) :=
    mul_le_mul hxy hjet (abs_nonneg _) hc
  have hterm3 : |u ^ 2 - v ^ 2| / 2 * |d| ≤ c * J := by
    have hh := mul_le_mul (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2))
      hdd (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * c / 2)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
  rw [hgap]
  calc
    _ ≤ |a₀ - b₀| + |u| * |a₁ - b₁| + |u - v| * |b₁| +
        |u ^ 2 - v ^ 2| / 2 * |d| := by
      calc
        _ ≤ |(a₀ - b₀) + u * (a₁ - b₁) + (u - v) * b₁| +
            |(u ^ 2 - v ^ 2) / 2 * d| := abs_add_le _ _
        _ ≤ (|(a₀ - b₀) + u * (a₁ - b₁)| + |(u - v) * b₁|) +
            |(u ^ 2 - v ^ 2) / 2 * d| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by
          have hh := abs_add_le (a₀ - b₀) (u * (a₁ - b₁))
          simp only [abs_mul, abs_div, abs_two] at hh ⊢
          linarith only [hh]
    _ ≤ E₀ + E₁ + (H + 2 * J) * c := by
      linarith only [hbase0, hterm1, hterm2, hterm3]

end

end Submission.Obl.k4_contact_regular_quadratic_reconstruction
