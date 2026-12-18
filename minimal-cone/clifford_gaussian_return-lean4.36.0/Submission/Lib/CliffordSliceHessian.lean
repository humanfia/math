import Submission.Lib.CliffordEnergy

/-! # The strip Hessian on scaled variations

At height z write s² = 1−z². Scaling the two derivative components
by z and by sz gives a quadratic numerator with polynomial coefficients.
This formula never divides by either of the angular factors.
-/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow

set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSliceHessian

/-- The area radicand in coordinates b, u = za, w = s(b+2zc). -/
def rad (z b u w : ℝ) : ℝ :=
  (1+b^2)*(1-z^2*b^4+w^2) + ((1+b^2)*u)^2

/-- Half of the first variation of rad in direction (x,n,p). -/
def first (z b u w x n p : ℝ) : ℝ :=
  b*x*(1-z^2*b^4+w^2) + (1+b^2)*(w*p-2*z^2*b^3*x) +
    ((1+b^2)*u)*(2*b*x*u + (1+b^2)*n)

/-- Half of the second variation of rad in direction (x,n,p). -/
def quad (z b u w x n p : ℝ) : ℝ :=
  x^2*(1-z^2*b^4+w^2) + 4*b*x*(w*p-2*z^2*b^3*x) +
    (1+b^2)*(p^2-6*z^2*b^2*x^2) + (2*b*x*u + (1+b^2)*n)^2 +
    2*((1+b^2)*u)*(x^2*u+2*b*x*n)

/-- Hessian numerator on scaled inputs x, N = z n, P = sz p. -/
def num (z s b a c x N P : ℝ) : ℝ :=
  let u := z*a
  let w := s*(b+2*z*c)
  let p := s*x+2*P
  rad z b u w * quad z b u w x N p - (first z b u w x N p)^2

private theorem line (b v t : ℝ) : HasDerivAt (fun r : ℝ => b+r*v) v t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const v).const_add b

private theorem rad_deriv (z b u w x n p t : ℝ) :
    HasDerivAt (fun r => rad z (b+r*x) (u+r*n) (w+r*p))
      (2*first z (b+t*x) (u+t*n) (w+t*p) x n p) t := by
  have hb := line b x t
  have hu := line u n t
  have hw := line w p t
  have hh := (hb.fun_pow 2).const_add 1
  have hq := ((hasDerivAt_const t (1:ℝ)).fun_sub
    ((hb.fun_pow 4).const_mul (z^2))).fun_add (hw.fun_pow 2)
  apply ((hh.fun_mul hq).fun_add ((hh.fun_mul hu).fun_pow 2)).congr_deriv
  delta first
  ring

private theorem first_deriv (z b u w x n p : ℝ) :
    HasDerivAt (fun r => first z (b+r*x) (u+r*n) (w+r*p) x n p)
      (quad z b u w x n p) 0 := by
  have hb := line b x 0
  have hu := line u n 0
  have hw := line w p 0
  have hh := (hb.fun_pow 2).const_add 1
  have hq := ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub
    ((hb.fun_pow 4).const_mul (z^2))).fun_add (hw.fun_pow 2)
  have hq' := (hw.mul_const p).fun_sub (((hb.fun_pow 3).const_mul (2*z^2)).mul_const x)
  have ht := (((hb.const_mul 2).mul_const x).fun_mul hu).fun_add (hh.mul_const n)
  apply ((((hb.mul_const x).fun_mul hq).fun_add (hh.fun_mul hq')).fun_add
    ((hh.fun_mul hu).fun_mul ht)).congr_deriv
  simp only [zero_mul,add_zero]
  delta quad
  ring

private theorem chain (z b u w x n p : ℝ) (h : 0 < rad z b u w) :
    deriv (deriv (fun t => Real.sqrt (rad z (b+t*x) (u+t*n) (w+t*p)))) 0 *
      (rad z b u w * Real.sqrt (rad z b u w)) =
      rad z b u w * quad z b u w x n p - (first z b u w x n p)^2 := by
  let f := fun t => rad z (b+t*x) (u+t*n) (w+t*p)
  let g := fun t => first z (b+t*x) (u+t*n) (w+t*p) x n p
  have e0 : f 0 = rad z b u w := by simp [f]
  have e1 : g 0 = first z b u w x n p := by simp [g]
  have pos : 0 < f 0 := e0.symm ▸ h
  have hf (t : ℝ) : HasDerivAt f (2*g t) t := rad_deriv z b u w x n p t
  have hg : HasDerivAt g (quad z b u w x n p) 0 := first_deriv z b u w x n p
  have hs : 0 < Real.sqrt (f 0) := Real.sqrt_pos.mpr pos
  have ef : deriv (fun t => Real.sqrt (f t)) =ᶠ[𝓝 (0:ℝ)] fun t => g t / Real.sqrt (f t) := by
    filter_upwards [((hf 0).continuousAt.eventually (lt_mem_nhds pos))] with t ht
    rw [((hf t).sqrt ht.ne').deriv]
    ring
  rw [ef.deriv_eq, (hg.fun_div ((hf 0).sqrt pos.ne') hs.ne').deriv]
  rw [← e0, ← e1]
  field_simp
  nlinarith only [Real.sq_sqrt pos.le]

theorem mass_eq {z s : ℝ} (hs : s^2 = 1-z^2) (b a c : ℝ) :
    mass (z,b,a,c) = rad z b (z*a) (s*(b+2*z*c)) := by
  delta mass Cylinder.area rad
  dsimp only
  rw [mul_pow s,hs]
  ring

/-- Clear the positive denominator using the cube of the area density.
Both sides are defined also at z=0 and z=1. -/
theorem cleared {z s b a c : ℝ} (hs : s^2 = 1-z^2) (hm : 0 < mass (z,b,a,c))
    (x n p : ℝ) :
    hess (z,b,a,c) (0,x,n,p) (0,x,n,p) * lag (z,b,a,c)^3 =
      num z s b a c x (z*n) (s*z*p) := by
  have ht : (fun t : ℝ => lag ((z,b,a,c) + t • ((0,x,n,p) : Space))) =
      fun t => Real.sqrt
        (rad z (b+t*x) (z*a+t*(z*n)) (s*(b+2*z*c)+t*(s*x+2*(s*z*p)))) := by
    funext t
    delta lag
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_zero,add_zero]
    rw [mass_eq hs]
    congr 2 <;> ring
  rw [← second_line _ _ hm, ht]
  have eq : lag (z,b,a,c)^3 = mass (z,b,a,c) * Real.sqrt (mass (z,b,a,c)) := by
    delta lag
    rw [pow_succ,Real.sq_sqrt hm.le]
  rw [eq,mass_eq hs]
  exact chain _ _ _ _ _ _ _ ((mass_eq hs b a c) ▸ hm)

/-- At a point of the window the Hessian test can use only scalar
arguments in the three prescribed intervals. The same positive
denominator works for all directions at that point. -/
theorem window {A : Function2} (ha : Triangle.Data A) (hw : Window A)
    {r z s : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) (hs : s^2 = 1-z^2) :
    ∃ b a c L : ℝ,
      |b - center (r,z)| ≤ 1/100000 ∧
      |a - 2*r*(1-r)*dr center (r,z)| ≤ 1/10000 ∧
      |c - dt center (r,z)| ≤ 1/10000 ∧
      0 < L ∧ L^2 = rad z b (z*a) (s*(b+2*z*c)) ∧
      ∀ x n p : ℝ,
        hess (base A (r,z)) (0,x,n,p) (0,x,n,p) * L^3 =
          num z s b a c x (z*n) (s*z*p) := by
  have eb : base A (r,z) = (z, Triangle.shape A (r,z), 2*r*(1-r)*dr (Triangle.shape A) (r,z),
      dt (Triangle.shape A) (r,z)) := by
    delta base
    rw [vel_eq (amp_smooth ha) (p := (r,z)) hr]
    rfl
  have hm : 0 < mass (base A (r,z)) := mass_pos ha ⟨⟨hr.le,hr'⟩,abs_le.mp hz⟩
  obtain ⟨hb,hu,hc⟩ := hw r z hr hr' hz
  refine ⟨_,2*r*(1-r)*dr (Triangle.shape A) (r,z),_,lag (base A (r,z)),hb,?_,hc,Real.sqrt_pos.mpr hm,?_,?_⟩
  · rw [mul_sub] at hu
    exact hu
  · delta lag
    rw [Real.sq_sqrt hm.le, eb]
    exact mass_eq hs _ _ _
  · rw [eb] at hm ⊢
    exact cleared hs hm

end Submission.Lib.CliffordSliceHessian
