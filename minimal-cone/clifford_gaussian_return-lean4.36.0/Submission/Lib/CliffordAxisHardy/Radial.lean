import Submission.Lib.CliffordRanges
import Submission.Lib.CliffordScaleEnergy

/-! # The scaled radial entry of the window

Differentiating after the cosine substitution avoids paying the square
of the Chebyshev degree for this entry.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordEnergy (Point Space base amp vel weight hess strip_measurable strip_subset)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordScaleEnergy
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordWindow (Window strip energy variation center coeff)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordAxisHardy


open Submission.Lib.CliffordAngular.Spectral
open Submission.Lib.CliffordRanges (arg row radial_formula)
open Submission.Lib.CliffordWindowBounds (coord_mem coord)

private theorem factor {x y : ℝ} (h : x^2+y^2 = 1) : |x*y^2| ≤ 0.4 := by
  have hs : (x*y^2)^2 ≤ 0.4^2 := by
    rw [mul_pow,show y^2 = 1-x^2 by linarith]
    linarith only [mul_nonneg (by linarith [sq_nonneg y] : 0 ≤ 4-3*x^2) (sq_nonneg (3*x^2-1))]
  nlinarith [sq_abs (x*y^2)]

private theorem weighted (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |t*(1-t^2)*(cheb n t + t*deriv (cheb n) t)| ≤ 0.4*(1+(n:ℝ)) := by
  let θ := Real.arccos t
  have hθ : Real.cos θ = t := Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
  have he : (fun x => cheb n (Real.cos x)) = (fun x => Real.cos (n*x)) := by
    funext x
    simp [cheb]
  have hd := (((cheb_smooth n).differentiable (by simp) _).hasDerivAt).scomp θ
    (Real.hasDerivAt_cos θ)
  change HasDerivAt (fun x => cheb n (Real.cos x)) _ θ at hd
  rw [he] at hd
  have hh := hd.unique (((hasDerivAt_id' θ).const_mul (n:ℝ)).cos)
  simp only [smul_eq_mul,hθ,mul_one] at hh
  have hi : Real.sin θ ^ 2 + t ^ 2 = 1 := by rw [← hθ,Real.sin_sq_add_cos_sq]
  have hj : |cheb n t| ≤ 1 := Polynomial.Chebyshev.abs_eval_T_real_le_one _ ht
  have h₁ : |t*(1-t^2)*cheb n t| ≤ 0.4 := by
    rw [abs_mul,show 1-t^2 = Real.sin θ^2 by linarith]
    exact (mul_le_of_le_one_right (abs_nonneg _) hj).trans (factor (by linarith))
  have h₂ : |t*(1-t^2)*(t*deriv (cheb n) t)| ≤ 0.4*(n:ℝ) := by
    rw [show t*(1-t^2)*(t*deriv (cheb n) t) =
      Real.sin θ*t^2*(Real.sin (n*θ)*n) by
        rw [show 1-t^2 = Real.sin θ^2 by linarith]
        linear_combination -Real.sin θ*t^2 * hh]
    rw [abs_mul,abs_mul _ (n:ℝ),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact mul_le_mul (factor hi) (mul_le_of_le_one_left (by positivity)
      (Real.abs_sin_le_one _)) (by positivity) (by norm_num)
  rw [mul_add]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem moment : ∑ i : Fin 12, ∑ j : Fin 20,
    |(coeff i j : ℝ)| * (1+(j.val:ℝ)*2) = 5373965283 := by
  have h : ∑ i : Fin 12, ∑ j : Fin 20,
      |coeff i j| * (1+(j.val:ℤ)*2) = 5373965283 := by
    decide +kernel
  exact_mod_cast h

private theorem row_bound (i : Fin 12) {t z : ℝ} (ht : |t| ≤ 1) (hz : |z| ≤ 1) :
    |t*(1-t^2)*(deriv (row i) t * cheb (i.val*2) z)| ≤
    0.4*(∑ j : Fin 20, |(coeff i j : ℝ)| * (1+(j.val:ℝ)*2)) := by
  rw [← mul_assoc,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (show |cheb (i.val*2) z| ≤ 1 from
    Polynomial.Chebyshev.abs_eval_T_real_le_one _ hz)).trans
  have he : row i = fun t => ∑ j : Fin 20, (t * cheb (j.val*2) t)*(coeff i j:ℝ) := by
    ext t
    simp only [row,Finset.mul_sum,mul_assoc]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((hasDerivAt_id' t).fun_mul (((cheb_smooth (j.val*2)).differentiable
      (by simp) t).hasDerivAt)).mul_const (coeff i j:ℝ))
  rw [he,hd.deriv,Finset.mul_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [one_mul,← mul_assoc,abs_mul _ (coeff i j:ℝ)]
  have H := weighted (j.val*2) ht
  push_cast at H
  exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_eq (by ring)

theorem radial_bound {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    |2*r*(1-r)*dr center (r,z)| ≤ 2.15 := by
  have ht : |arg r| ≤ 1 := by
    delta arg
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (coord_mem ⟨hr.le,hr'⟩).2
  rw [radial_formula hr,← mul_div_assoc,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000000000),
    div_le_iff₀ (by norm_num : (0:ℝ)<1000000000),Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => row_bound i ht hz)).trans ?_)
  rw [← Finset.mul_sum,moment]
  norm_num

end Submission.Lib.CliffordAxisHardy

