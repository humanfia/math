import Submission.Lib.CliffordJetWindow.Chart

/-! # Derivatives of the window polynomial before radial rescaling -/

open Set Finset
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindow (Window)
open Submission.Lib.CliffordWindowBounds (coord coord_mem)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordJetWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTipGradient

open Submission.Lib.CliffordJetWindow (outer)

private def tab (n : ℕ) (f : Fin n → ℤ) : ℤ :=
  accumulate (· + ·) 0 (fun k => if h : k < n then f ⟨k,h⟩ else 0) n

private theorem sum_tab {n : ℕ} (f : Fin n → ℤ) : ∑ i, f i = tab n f := by
  have e (g : ℕ → ℤ) (m : ℕ) :
      ∑ i ∈ range m, g i = accumulate (· + ·) 0 g m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sum_range_succ,ih,accum_succ]
  rw [sum_fin_eq_sum_range, e]
  rfl

def rateBound (i : Fin 16) : ℝ :=
  ∑ j, ((j.val : ℝ)^2 * 2) * |(outer i j : ℝ)|

def originBound (i : Fin 16) : ℝ :=
  |∑ j, (-1:ℝ)^j.val * outer i j|

set_option maxHeartbeats 1000000 in
theorem moments :
    ∑ i, rateBound i = 6330834776 ∧
    ∑ i, rateBound i * (i.val:ℝ)^2 * 4 = 3878424576 ∧
    ∑ i, originBound i * (i.val:ℝ)^2 * 4 = 5928 := by
  have ht :
      ∑ i, ∑ j, ((j.val : ℤ)^2 * 2) * |outer i j| = 6330834776 ∧
      ∑ i, (∑ j, ((j.val : ℤ)^2 * 2) * |outer i j|) * (i.val:ℤ)^2 * 4 = 3878424576 ∧
      ∑ i, |∑ j, (-1:ℤ)^j.val * outer i j| * (i.val:ℤ)^2 * 4 = 5928 := by
    simp only [sum_tab]
    decide +kernel
  delta rateBound originBound
  exact_mod_cast ht

variable {x y z : ℝ}

theorem row_d (i : Fin 16) (hy : y ∈ Icc (0:ℝ) 1) :
    |deriv (reference i) y| ≤ rateBound i / 1000000000 := by
  have hd : HasDerivAt (reference i)
      (∑ j, deriv (wave j.val) y * ((outer i j:ℝ)/1000000000)) y := by
    delta reference series
    push_cast
    exact HasDerivAt.fun_sum fun j _ => (wave_diff j.val y).hasDerivAt.mul_const _
  rw [hd.deriv,rateBound,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000000000),mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (wave_d _ hy) (by positivity)

theorem row_zero (i : Fin 16) : |reference i 0| = originBound i / 1000000000 := by
  have hw (n : ℕ) : wave n 0 = (-1:ℝ)^n := by
    simp only [wave,Submission.Lib.CliffordAngular.Spectral.cheb,mul_zero,zero_sub,
      Polynomial.Chebyshev.T_eval_neg_one,Int.cast_negOnePow_natCast]
  delta reference series originBound
  simp only [hw, ← mul_div_assoc, ← sum_div,Nat.cast_ofNat,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 1000000000)]

theorem row (i : Fin 16) (hy : y ∈ Icc (0:ℝ) 1) :
    |reference i y| ≤ (originBound i + rateBound i * y) / 1000000000 := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := reference i) (fun t _ => series_diff _ t)
    (fun t ht => by rw [Real.norm_eq_abs]; exact row_d _ ht)
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) hy
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hy.1] at h
  linarith only [h,abs_sub_abs_le_abs_sub (reference i y) (reference i 0),row_zero i]

theorem radial (hy : y ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    |polyR reference y (z^2)| ≤ 6.34 := by
  refine (modes (fun i => deriv (reference i) y) (square hz)).trans
    ((sum_le_sum fun i _ => row_d i hy).trans ?_)
  rw [← sum_div,moments.1]
  norm_num

theorem angular (hy : y ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    |polyX reference y (z^2) * (2*z)| ≤ (0.000006 + 3.88*y) * |z| := by
  rw [← mul_assoc,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ ∑ i, (originBound i * (i.val:ℝ)^2 * 4 +
              rateBound i * (i.val:ℝ)^2 * 4 * y) / 1000000000 := by
      rw [polyX,sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (row i hy) (wave_d _ (square hz))
        (abs_nonneg _) ((abs_nonneg _).trans (row i hy))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,moments.2.2,← sum_mul,moments.2.1]
      linarith [hy.1]

end Submission.Lib.CliffordTipGradient
