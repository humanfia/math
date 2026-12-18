import Submission.Lib.CliffordSliceDual

/-! # Simplified dual bound on the strip Hessian

A partial Legendre transform in the two derivative variables leads to
a particularly short formula for their elimination. This form uses one
square root R and divisors k, h, R, R+1. We verify the result by an
identity with three squares.
-/

open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSliceHessian (rad first quad cleared)
open Submission.Lib.CliffordSliceDual (h e k f boundary margins lag_sq)
open Submission.Lib.CliffordTriangle

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordSliceSchur

def ratio (z b a c : ℝ) := √((k z b + e z*f z b c^2)/h b + (z*a)^2)
def Y (z b a c R : ℝ) :=
  (4*e z*c*(b+z*c)/h b + z*(a^2-b^2))/(R+1)
def J (z b a c R : ℝ) := z*b*(1+(2*b^2+a^2)/R) + b*Y z b a c R - 2*e z*c

def dual (z b a c R x U W : ℝ) :=
  (4+R+(a^2-6*b^2)/R)*x^2 - 2*e z*Y z b a c R*x*W -
    R*((U-2*b*a/R*x)^2/h b + e z*W^2 + (J z b a c R*x-z*a*U-e z*f z b c*W)^2/k z b)

/- Let Z=z², E=1−Z, A=za, v=zn, m=2zp, u=zU, t=zW. -/
private def quadratic (H E Z K F b A x v m : ℝ) :=
  x^2*(K+E*F^2) + 4*b*x*(E*F*(x+m)-2*Z*b^3*x) +
    H*(E*(x+m)^2-6*Z*b^2*x^2) + (2*b*x*A+H*v)^2 + 2*H*A*(x^2*A+2*b*x*v)

private def proj (H E Z F b A R x v m : ℝ) :=
  (E*F-b*R^2+b*(A^2-2*Z*b^2))*x+H*A*v+E*F*m

private def loss (H E Z K F b A R x u t : ℝ) :=
  let D := (b*(R^2+2*Z*b^2+A^2)-E*F*R)*x-A*R*u-E*F*R*t
  H*((4*R+R^2-6*b^2)*Z+A^2)*x^2 - 2*H*R*E*(R-1)*x*t -
    ((R*u-2*b*A*x)^2 + H*E*(R*t)^2 + H*D^2/K)

private theorem algebra {H E Z K F b A R x v m β : ℝ}
    (hh : 0 < H) (he : 0 ≤ E) (hk : 0 < K)
    (hr : K + E*F^2 = H*(R^2-A^2)) (hz : E = 1-Z)
    (hj : proj H E Z F b A R x v m = H*R^2*β)
    (u t : ℝ) :
    H*R*(2*(1-3*Z)*x^2 + 2*E*x*m + 2*v*u + 2*E*m*t) +
      loss H E Z K F b A R x u t ≤
      quadratic H E Z K F b A x v m - R^2*(H*β+2*b*x)^2 := by
  let D := (b*(R^2+2*Z*b^2+A^2)-E*F*R)*x-A*R*u-E*F*R*t
  have hs : 0 ≤ (H*(v-A*β)-(R*u-2*b*A*x))^2 +
      H*E*(m-F*β-R*t-(R-1)*x)^2 + H*K*(β+D/K)^2 := by positivity
  apply sub_nonneg.mp
  refine hs.trans_eq ?_
  delta quadratic loss
  dsimp only [D]
  delta proj at hj
  linear_combination (norm := (field_simp; ring_nf)) -(2*H*β+4*b*x)*hj + (H*β^2-x^2)*hr + H*R*x^2*(R-2)*hz

variable {z b a c R s : ℝ}

theorem zY (hR : 0 < R)
    (hr : k z b + e z*f z b c^2 = h b*(R^2-(z*a)^2)) :
    z*Y z b a c R = R-1 := by
  have hh : 0 < h b := by delta h; positivity
  delta Y
  field_simp
  delta k e f h at hr
  delta e h
  linear_combination hr

theorem zJ (hR : 0 < R)
    (hr : k z b + e z*f z b c^2 = h b*(R^2-(z*a)^2)) :
    z*J z b a c R*R = b*(R^2+2*z^2*b^2+(z*a)^2)-e z*f z b c*R := by
  have ht := zY hR hr
  delta J e f
  field_simp
  linear_combination b*R*ht

private theorem loss_eq (hk : 0 < k z b) (hR : 0 < R)
    (hr : k z b + e z*f z b c^2 = h b*(R^2-(z*a)^2)) (x U W : ℝ) :
    loss (h b) (e z) (z^2) (k z b) (f z b c) b (z*a) R x (z*U) (z*W) =
      h b * R * z^2 * dual z b a c R x U W := by
  have hh : 0 < h b := by delta h; positivity
  delta loss dual
  rw [← zJ hR hr,← zY hR hr]
  field_simp
  ring

private theorem quad_eq (hs : s^2 = 1-z^2) (b a c x v m : ℝ) :
    quad z b (z*a) (s*f z b c) x v (s*x+s*m) =
      quadratic (h b) (e z) (z^2) (k z b) (f z b c) b (z*a) x v m := by
  delta quad quadratic k h e
  ring_nf
  simp only [hs]
  ring

private theorem first_eq (hs : s^2 = 1-z^2)
    (hr : k z b + e z*f z b c^2 = h b*(R^2-(z*a)^2))
    (x v m : ℝ) :
    first z b (z*a) (s*f z b c) x v (s*x+s*m) =
      h b * (proj (h b) (e z) (z^2) (f z b c) b (z*a) R x v m + 2*b*R^2*x) := by
  delta first proj
  delta k h e at hr
  delta h e
  ring_nf
  simp only [hs]
  linear_combination b*x*hr

theorem bound (hz : 0 ≤ e z) (hk : 0 < k z b) (hR : 0 < R)
    (hr : k z b + e z*f z b c^2 = h b*(R^2-(z*a)^2)) (x n p U W : ℝ) :
    boundary z x p + z^2 * (dual z b a c R x U W + 2*n*U + 4*e z*p*W) ≤
      hess (z,b,a,c) (0,x,n,p) (0,x,n,p) := by
  let β := proj (h b) (e z) (z^2) (f z b c) b (z*a) R x (z*n) (2*z*p) / (h b*R^2)
  have hh : 0 < h b := by delta h; positivity
  have hp : proj (h b) (e z) (z^2) (f z b c) b (z*a) R x (z*n) (2*z*p) = h b*R^2*β :=
    (mul_div_cancel₀ _ (by positivity)).symm
  have he := algebra hh hz hk hr rfl hp (z*U) (z*W)
  rw [loss_eq hk hR hr] at he
  have hL := mul_pos hh hR
  have hm : mass (z,b,a,c) = (h b*R)^2 := by
    rw [lag_sq,hr]
    ring
  have hm' : 0 < mass (z,b,a,c) := hm.symm ▸ pow_pos hL 2
  have hl : lag (z,b,a,c) = h b*R := by
    delta lag
    rw [hm,Real.sqrt_sq hL.le]
  let s := Real.sqrt (e z)
  have hs : s^2 = 1-z^2 := Real.sq_sqrt hz
  have hd := cleared hs hm' x n p
  have hu : rad z b (z*a) (s*f z b c) = (h b*R)^2 :=
    (Submission.Lib.CliffordSliceHessian.mass_eq hs b a c).symm.trans hm
  change hess _ _ _ * _^3 = rad _ _ _ (s*f z b c) *
    quad _ _ _ (s*f z b c) _ _ _ - first _ _ _ (s*f z b c) _ _ _ ^ 2 at hd
  rw [hl,hu,show 2*(s*z*p)=s*(2*z*p) by ring,quad_eq hs,first_eq hs hr,hp] at hd
  apply le_of_mul_le_mul_left _ (pow_pos hL 3)
  delta boundary
  clear_value β
  linear_combination (h b*R)^2*he - hd


theorem ratio_spec (hz : 0 ≤ e z) (hk : 0 < k z b) (a c : ℝ) :
    0 < ratio z b a c ∧
      k z b + e z*f z b c^2 = h b*(ratio z b a c^2 - (z*a)^2) := by
  have hh : 0 < h b := by delta h; positivity
  delta ratio
  refine ⟨by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),add_sub_cancel_right,mul_div_cancel₀ _ hh.ne']

open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordWindow (Window)

/-- The derivative coefficient W is scaled so that it is multiplied
by 4(1-z²)p. The boundary term is the derivative of 2z(1-z²)x². -/
theorem window {A : Function2} (ha : Triangle.Data A) (hw : Window A)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) (x n p U W : ℝ) :
    let b := Triangle.shape A (r,z)
    let a := 2*r*(1-r)*dr (Triangle.shape A) (r,z)
    let c := dt (Triangle.shape A) (r,z)
    let R := ratio z b a c
    boundary z x p + z^2*(dual z b a c R x U W + 2*n*U + 4*e z*p*W) ≤
      hess (base A (r,z)) (0,x,n,p) (0,x,n,p) := by
  have hu : base A (r,z) = (z,Triangle.shape A (r,z),
      2*r*(1-r)*dr (Triangle.shape A) (r,z),dt (Triangle.shape A) (r,z)) := by
    delta base
    rw [vel_eq (amp_smooth ha) (p := (r,z)) hr]
    rfl
  rw [hu]
  have hk := (margins hr hr' hz (hw _ _ hr hr' hz).1 (hw _ _ hr hr' hz).2.2).1
  have he : 0 ≤ e z := by delta e; nlinarith [abs_le.mp hz]
  exact bound he hk (ratio_spec he hk _ _).1 (ratio_spec he hk _ _).2 x n p U W

end Submission.Lib.CliffordSliceSchur
