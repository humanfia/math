import Submission.Obl.Root.LipschitzGaussianIBP

/-! Sharp Gaussian Poincare and first-chaos bounds with only a Lipschitz
hypothesis on the observable. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LipschitzGaussianPoincare

open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational
open Submission.Obl.Entropy__gaussian_first_chaos_h1_projection
open LipschitzGaussianIBP

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- Gaussian integration by parts for a Lipschitz observable. -/
theorem integral_coordinate_derivative {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hf2 : MemLp f 2 γ) (r : Fin m) :
    (∫ x, fderiv ℝ f x (PiLp.single 2 r (1:ℝ)) ∂γ) = ∫ x, x r*f x ∂γ := by
  have hh := integral_coordinate_derivative_hermite hf hf2 r 0
  simpa only [Pi.zero_apply,Nat.cast_zero,zero_add,Real.sqrt_one,one_mul,
    hermiteEuclidean_zero,mul_one,hermiteEuclidean_raise_zero,mul_comm] using hh

/-- The first-chaos coefficients, identified with mean weak derivatives, are
controlled by variance. -/
theorem mean_derivative_sq_le_variance {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hf2 : MemLp f 2 γ) :
    (∑ r, (∫ x, fderiv ℝ f x (PiLp.single 2 r (1:ℝ)) ∂γ)^2) ≤
      ∫ x, (f x-∫ y, f y ∂γ)^2 ∂γ := by
  let g : E → ℝ := fun x => f x-∫ y, f y ∂γ
  have hg : MemLp g 2 γ := hf2.sub (memLp_const _)
  have hc (r : Fin m) : firstCoeff g r =
      ∫ x, fderiv ℝ f x (PiLp.single 2 r (1:ℝ)) ∂γ := by
    rw [integral_coordinate_derivative hf hf2]
    simp only [firstCoeff,g,mul_sub]
    erw [integral_sub ((coord_memLp r).integrable_mul hf2)
      ((coord_memLp r).integrable (by norm_num) |>.mul_const _)]
    rw [integral_mul_const,integral_coord,zero_mul,sub_zero]
    rfl
  have hh : 0 ≤ ∫ x, (scalarRemainder g x)^2 ∂γ := integral_nonneg fun _ => sq_nonneg _
  rw [integral_remainder_sq hg] at hh
  simpa only [hc,sub_nonneg,g] using hh

/-- Sharp Poincare for centered Lipschitz functions. -/
theorem centered_poincare {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hf2 : MemLp f 2 γ) (hmean : (∫ x, f x ∂γ)=0) :
    (∫ x, (f x)^2 ∂γ) ≤ ∑ r, ∫ x, (fderiv ℝ f x (PiLp.single 2 r (1:ℝ)))^2 ∂γ := by
  let F := hf2.toLp f
  let D : Fin m → GaussianL2 m := fun r => (memLp_coordinate_derivative hf r).toLp _
  have hF0 : gaussianCoeff F 0=0 := by
    simpa only [F,gaussianCoeff_toLp,hermiteEuclidean_zero,mul_one] using hmean
  have hD (r a) : gaussianCoeff (D r) a =
      Real.sqrt (a r+1 : ℝ)*gaussianCoeff F (raiseIndex a r) := by
    simp only [D,F,gaussianCoeff_toLp]
    exact integral_coordinate_derivative_hermite hf hf2 r a
  have hres := sum_resolvent_inner_eq F F D D hF0 hD hD
  rw [real_inner_self_eq_norm_sq] at hres
  have hbound (r : Fin m) : inner ℝ (resolventComponent (D r)) (D r) ≤ ‖D r‖^2 := by
    have hh := resolvent_dual_bound (D r) (D r) (fun _ => 0) (by intro a; simp [gaussianCoeff])
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),Finset.sum_const_zero,add_zero] using hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hbound r)
  rw [hres] at hh
  simpa only [F,D,norm_toLp_sq] using hh

/-- Sharp Gaussian variance bound for arbitrary Lipschitz functions. -/
theorem variance_le_derivative_energy {f : E → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hf2 : MemLp f 2 γ) :
    (∫ x, (f x-∫ y, f y ∂γ)^2 ∂γ) ≤
      ∑ r, ∫ x, (fderiv ℝ f x (PiLp.single 2 r (1:ℝ)))^2 ∂γ := by
  let c := ∫ y, f y ∂γ
  have hmean : (∫ x, f x-c ∂γ)=0 := by
    rw [integral_sub (hf2.integrable (by norm_num)) (integrable_const c)]
    simp [c]
  have hg : LipschitzWith K (fun x => f x-c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using hf.dist_le_mul x y
  simpa only [fderiv_sub_const] using centered_poincare hg
    (hf2.sub (memLp_const c)) hmean

end Submission.Obl.Root.LipschitzGaussianPoincare
