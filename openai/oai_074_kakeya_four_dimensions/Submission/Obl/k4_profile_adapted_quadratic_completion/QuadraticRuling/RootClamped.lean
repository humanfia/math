import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RealRoots
import Submission.Obl.k4_paired_test_normalization.SimpleSheets

/-!
# Signed quadratic roots with no curvature restriction

Outside the real-root domain the fixed formula uses the real square root's value zero,
so it is the quadratic vertex. The residual-over-hidden-derivative bound remains valid
there. This allows a common class window to contain entire original reference cores,
even when the class has no real root at some of their other base points.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MvPolynomial
open Submission.Lib.K4QuadraticSheets

noncomputable section

/-- The accepted real-root error extends to negative discriminant, where the formula is
exactly the vertex. Neither small residual nor small curvature is required. -/
theorem quadratic_clamped_root_error {a b c σ w : ℝ} (hc : c ≠ 0)
    (hσ : σ ^ 2 = 1) (hw : b + 2 * c * w ≠ 0)
    (hsign : σ * (b + 2 * c * w) = |b + 2 * c * w|) :
    |w - (-b + σ * Real.sqrt (b ^ 2 - 4 * c * a)) / (2 * c)| ≤
      2 * |a + b * w + c * w ^ 2| / |b + 2 * c * w| := by
  by_cases hd : 0 ≤ b ^ 2 - 4 * c * a
  · exact Submission.Obl.k4_paired_test_normalization.quadraticBranch_error hc hσ hd hw hsign
  · have hsqrt : Real.sqrt (b ^ 2 - 4 * c * a) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hd)
    rw [hsqrt, mul_zero, add_zero]
    have heq : w - -b / (2 * c) = (b + 2 * c * w) / (2 * c) := by
      field_simp
      <;> ring
    rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hprod : c * (a + b * w + c * w ^ 2) ≤
        |c| * |a + b * w + c * w ^ 2| := by
      calc
        _ ≤ |c * (a + b * w + c * w ^ 2)| := le_abs_self _
        _ = _ := abs_mul _ _
    apply (div_le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr hc)) (abs_pos.mpr hw)).mpr
    nlinarith only [le_of_not_ge hd, hprod, sq_abs (b + 2 * c * w)]

/-- Every regular point lies near the fixed sign-root/vertex graph. This statement holds
on the WHOLE real base, without assuming the discriminant is nonnegative. -/
theorem realRootGraph_error_unconditional (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (z : Fin 3 → ℝ) (w : ℝ)
    (hder : eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) ≠ 0) :
    |w - realRootGraph P (decide (0 ≤ eval (Fin.snoc z w) (pderiv (3 : Fin 4) P))) z| ≤
      2 * |eval (Fin.snoc z w) P| / |eval (Fin.snoc z w) (pderiv (3 : Fin 4) P)| := by
  have hd := eval_snoc_pderiv P hP z w
  have hv := eval_snoc_quadratic P hP z w
  change eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) = qb P z + qc P * w at hd
  rw [hd] at hder ⊢
  by_cases hc : qc P = 0
  · rw [realRootGraph, if_pos hc]
    rw [hc, zero_mul, add_zero] at hder ⊢
    have heq : w - -qg P z / qb P z = (qg P z + qb P z * w) / qb P z := by
      field_simp
      <;> ring
    rw [heq, abs_div, hv, hc]
    simp only [zero_mul, zero_div, add_zero]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (qg P z + qb P z * w)])
      (abs_nonneg _)
  · let σ : ℝ := if decide (0 ≤ qb P z + qc P * w) then 1 else -1
    have hσ : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    have hsign : σ * (qb P z + qc P * w) = |qb P z + qc P * w| := by
      dsimp only [σ]
      by_cases hp : 0 ≤ qb P z + qc P * w
      · simp [hp, abs_of_nonneg hp]
      · simp [hp, abs_of_neg (not_le.mp hp)]
    have h2 : 2 * (qc P / 2) = qc P := by ring
    have hdisc : (qb P z) ^ 2 - 4 * (qc P / 2) * qg P z = qdisc P z := by
      unfold qdisc
      ring
    have h := quadratic_clamped_root_error (a := qg P z) (b := qb P z) (c := qc P / 2)
      (σ := σ) (w := w) (div_ne_zero hc (by norm_num)) hσ
      (by simpa only [h2] using hder) (by simpa only [h2] using hsign)
    rw [h2, hdisc] at h
    rw [realRootGraph, if_neg hc, hv]
    convert h using 1

/-- A true hidden derivative floor gives a uniform common-window radius, without any
curvature/value budget. The signed graph is still the same globally fixed formula. -/
theorem realRootGraph_error_of_floor (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (z : Fin 3 → ℝ) (w : ℝ) {b E : ℝ}
    (hb : 0 < b) (hfit : |eval (Fin.snoc z w) P| ≤ E)
    (hfloor : b ≤ |eval (Fin.snoc z w) (pderiv (3 : Fin 4) P)|) :
    |w - realRootGraph P (decide (0 ≤ eval (Fin.snoc z w) (pderiv (3 : Fin 4) P))) z| ≤
      2 * E / b := by
  have hder := abs_pos.mp (hb.trans_le hfloor)
  have hE : 0 ≤ E := (abs_nonneg _).trans hfit
  exact (realRootGraph_error_unconditional P hP z w hder).trans
    (div_le_div₀ (by positivity : 0 ≤ 2 * E) (by linarith) hb hfloor)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
