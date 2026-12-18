import Submission.Lib.CliffordSliceHessian
import Submission.Lib.CliffordWindowBounds

/-! # Elimination of both derivatives in a strip Hessian inequality

At fixed z, subtract the derivative of 2z(1-z²)x², where x is the value
and p the z derivative. The remainder is divisible by z². We compute
the three coefficients involving x by rationalizing the area, then
complete squares simultaneously in the two derivatives n and p.
The dual quadratic form can be checked without dividing by z or 1-z².

The cancellation using L²-l² is from x0063's 21:36Z post on o042.
-/

open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSliceHessian (rad quad first num cleared)
open Submission.Lib.CliffordTriangle
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSliceDual

def h (b : ℝ) := 1 + b^2
def e (z : ℝ) := 1 - z^2
def k (z b : ℝ) := 1 - z^2*b^4
def f (z b c : ℝ) := b+2*z*c
def l (z b c : ℝ) := h b + 2*z*e z*b*c
def σ (z b c : ℝ) := 2*b + 2*z*e z*c

def N (z b a c : ℝ) := h b^2*(a^2-b^2) + 4*e z*(1+z^2*b^2)*c^2
def u (z b a c : ℝ) := 2*b*h b*(a^2-b^2) - b*h b^2 + 4*e z*z^2*b*c^2
def w (z b a c : ℝ) :=
  (2+6*b^2)*(a^2-b^2) - 8*b^2*h b - h b^2 + 4*e z*z^2*c^2

def T (z b a c L : ℝ) := N z b a c / (L+l z b c)
def d (z b a c L : ℝ) := (u z b a c - σ z b c*T z b a c L)/L
def S (z b a c L : ℝ) := σ z b c + z^2*d z b a c L

/-- The coefficients of x², 2xn and 4(1-z²)xp after multiplication by L. -/
def V (z b a c L : ℝ) :=
  6*L + w z b a c - 2*T z b a c L - (S z b a c L + σ z b c)*d z b a c L
def B (z b a c L : ℝ) :=
  4*b*h b*a - S z b a c L*h b^2*a/L
def C (z b a c L : ℝ) :=
  4*z^2*b*c - z*T z b a c L - z*b*d z b a c L -
    S z b a c L*(2*(1+z^2*b^2)*c - z*b*T z b a c L)/L

def boundary (z x p : ℝ) := 2*(1-3*z^2)*x^2 + 4*z*e z*x*p

def cost (h e k t f P Q : ℝ) :=
  (P^2/h + e*Q^2 + (t*P + e*f*Q)^2/k)/h

/-- Largest admissible constant after subtracting 2nU + 4(1-z²)pW. -/
def dual (z b a c L x U W : ℝ) :=
  (V z b a c L*x^2 -
    cost (h b) (e z) (k z b) (z*a) (f z b c)
      (L*U - B z b a c L*x) (L*W - C z b a c L*x))/L

variable {z b a c s L : ℝ}

theorem lag_sq (z b a c : ℝ) :
    mass (z,b,a,c) = h b * (k z b + e z*f z b c^2 + h b*(z*a)^2) := by
  delta mass Cylinder.area h k f e
  dsimp only
  ring

private theorem T_eq (hl : L^2 = mass (z,b,a,c)) (hn : 0 < L + l z b c) :
    L = l z b c + z^2*T z b a c L := by
  have he : mass (z,b,a,c) = l z b c^2 + z^2*N z b a c := by
    rw [lag_sq]
    delta l h k f e N
    ring
  delta T
  rw [← sub_eq_iff_eq_add',← mul_div_assoc,eq_div_iff hn.ne']
  linear_combination hl + he

private theorem first_eq (hs : s^2 = 1-z^2) (hl : 0 < L)
    (ht : L = l z b c + z^2*T z b a c L) (x n p : ℝ) :
    first z b (z*a) (s*f z b c) x (z*n) (s*x+2*(s*z*p)) =
      L*(S z b a c L*x + z*h b*(h b*(z*a)*n + e z*f z b c*(2*p))/L) := by
  have h1 : first z b (z*a) (s*f z b c) x (z*n) (s*x+2*(s*z*p)) =
      (σ z b c*l z b c + z^2*u z b a c)*x +
      z*h b*(h b*(z*a)*n + e z*f z b c*(2*p)) := by
    delta first f σ l u h e
    ring_nf
    simp only [hs]
    ring
  rw [h1]
  delta S d
  field_simp
  linear_combination -σ z b c*x*ht

private theorem quad_eq (hs : s^2 = 1-z^2) (x n p : ℝ) (b a c : ℝ) :
    quad z b (z*a) (s*f z b c) x (z*n) (s*x+2*(s*z*p)) =
      (σ z b c^2 + 2*l z b c + z^2*w z b a c)*x^2 +
      2*z^2*(4*b*h b*a)*x*n + 4*z*e z*(2*b*f z b c+h b)*x*p +
      z^2*h b*(h b*n^2 + e z*(2*p)^2) := by
  delta quad f σ l w h e
  ring_nf
  simp only [hs]
  ring

private theorem C_eq (hl : 0 < L)
    (ht : L = l z b c + z^2*T z b a c L) :
    2*b*f z b c+h b - L - S z b a c L*h b*f z b c/L = z*C z b a c L := by
  have h1 : h b*f z b c = b*L + z*(2*(1+z^2*b^2)*c - z*b*T z b a c L) := by
    delta l e h at ht
    delta f h
    linear_combination -b*ht
  delta C
  rw [mul_assoc (S z b a c L),h1]
  field_simp
  delta S f σ e
  delta l e at ht
  linear_combination -L*ht

private theorem V_eq (ht : L = l z b c + z^2*T z b a c L) :
    σ z b c^2 + 2*l z b c + z^2*w z b a c - S z b a c L^2 -
      2*L*(1-3*z^2) = z^2*V z b a c L := by
  delta V S
  linear_combination -2*ht


def primal (h e t f L n m : ℝ) :=
  h*(h*n^2 + e*m^2) - (h*(h*t*n + e*f*m)/L)^2

theorem normalize (hz : 0 ≤ e z) (hl : 0 < L) (he : L^2 = mass (z,b,a,c))
    (hn : 0 < L+l z b c) (x n p : ℝ) :
    L * (hess (z,b,a,c) (0,x,n,p) (0,x,n,p) - boundary z x p) =
      z^2 * (V z b a c L*x^2 + 2*B z b a c L*x*n + 4*e z*C z b a c L*x*p +
        primal (h b) (e z) (z*a) (f z b c) L n (2*p)) := by
  let s := Real.sqrt (e z)
  have hs : s^2 = 1-z^2 := Real.sq_sqrt hz
  have hm : 0 < mass (z,b,a,c) := he ▸ pow_pos hl 2
  have hL : lag (z,b,a,c) = L := by
    delta lag
    rw [← he,Real.sqrt_sq hl.le]
  have hq := cleared hs hm x n p
  have hr : rad z b (z*a) (s*f z b c) = L^2 :=
    (Submission.Lib.CliffordSliceHessian.mass_eq hs b a c).symm.trans he.symm
  have ht := T_eq he hn
  change hess _ _ _ * _^3 = rad _ _ _ (s*f z b c) *
    quad _ _ _ (s*f z b c) _ _ _ - first _ _ _ (s*f z b c) _ _ _ ^ 2 at hq
  rw [hL,hr,quad_eq hs,first_eq hs hl ht] at hq
  have hd := V_eq ht
  have hc := C_eq hl ht
  delta primal boundary B
  apply mul_left_cancel₀ (pow_ne_zero 2 hl.ne')
  linear_combination hq + L^2*x^2*hd + 4*z*e z*x*p*L^2*hc

/-- A rank-one subtraction in the primal form becomes a rank-one
addition in its inverse. -/
theorem young {H E K t F L : ℝ} (hh : 0 < H) (he : 0 ≤ E) (hk : 0 < K)
    (hL : L^2 = H * (K + E*F^2 + H*t^2)) (n m P Q : ℝ) :
    2*n*P + 2*E*m*Q - cost H E K t F P Q ≤ primal H E t F L n m := by
  let j := H*(H*t*n + E*F*m)/L^2
  have hj : (K + E*F^2 + H*t^2)*j = H*t*n + E*F*m := by
    dsimp only [j]
    rw [hL]
    field_simp
  have hp : primal H E t F L n m =
      H*(H*(n-t*j)^2 + E*(m-F*j)^2 + K*j^2) := by
    have hw : (H*(H*t*n+E*F*m)/L)^2 = H*(H*t*n+E*F*m)*j := by
      dsimp only [j]
      ring
    delta primal
    rw [hw]
    linear_combination -H*j*hj
  have ha : 0 ≤ (H*(n-t*j)-P/H)^2 := sq_nonneg _
  have hb : 0 ≤ E/H*(H*(m-F*j)-Q)^2 := by positivity
  have hc : 0 ≤ (H*K*j - (t*P + E*F*Q))^2/(H*K) := by positivity
  rw [hp]
  delta cost
  clear_value j
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) ha + hb + hc

theorem bound (hz : 0 ≤ e z) (hk : 0 < k z b) (hl : 0 < L)
    (he : L^2 = mass (z,b,a,c)) (hn : 0 < L+l z b c) (x n p U W : ℝ) :
    boundary z x p + z^2 * (dual z b a c L x U W + 2*n*U + 4*e z*p*W) ≤
      hess (z,b,a,c) (0,x,n,p) (0,x,n,p) := by
  have hh : 0 < h b := by delta h; positivity
  have hy := young hh hz hk (he.trans (lag_sq z b a c)) n (2*p)
    (L*U - B z b a c L*x) (L*W - C z b a c L*x)
  have hx := normalize hz hl he hn x n p
  apply le_of_mul_le_mul_left _ hl
  delta dual
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) z^2*hy - hx


open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordWindowBounds (center_ang cylinder_bound coord coord_mem)

/-- The window ensures positivity of the denominators k, L and L+l. -/
theorem margins {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1)
    (hb : |b-center (r,z)| ≤ 1/100000) (hc : |c-dt center (r,z)| ≤ 1/10000) :
    0 < k z b ∧ 0 < l z b c := by
  have he : 0 ≤ e z := by delta e; nlinarith [abs_le.mp hz]
  have h1 : |z*b^2| < 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact lt_of_le_of_lt (cylinder_bound ⟨hr.le,hr'⟩ hz (by linarith)) (by norm_num)
  have h2 : √(coord r) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (coord_mem ⟨hr.le,hr'⟩).2
  have h3 : |c| < 1 := by linarith [abs_sub_abs_le_abs_sub c (dt center (r,z)),center_ang hr hr' hz]
  have h4 : |z*e z*c| < 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg he]
    have : e z ≤ 1 := sub_le_self _ (sq_nonneg z)
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (abs_nonneg c) ((mul_le_of_le_one_left he hz).trans this)) h3
  constructor
  · delta k
    rw [show z^2*b^4 = (z*b^2)^2 by ring]
    nlinarith [abs_lt.mp h1]
  · delta l h
    nlinarith [abs_lt.mp h4,sq_nonneg (b+z*e z*c)]

/-- The dual bound on the actual scaled jet of an amplitude. -/
theorem window {A : Function2} (ha : Triangle.Data A) (hw : Window A)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) (x n p U W : ℝ) :
    let b := Triangle.shape A (r,z)
    let a := 2*r*(1-r)*dr (Triangle.shape A) (r,z)
    let c := dt (Triangle.shape A) (r,z)
    let L := lag (z,b,a,c)
    boundary z x p + z^2*(dual z b a c L x U W + 2*n*U + 4*e z*p*W) ≤
      hess (base A (r,z)) (0,x,n,p) (0,x,n,p) := by
  have hu : base A (r,z) = (z,Triangle.shape A (r,z),
      2*r*(1-r)*dr (Triangle.shape A) (r,z),dt (Triangle.shape A) (r,z)) := by
    delta base
    rw [vel_eq (amp_smooth ha) (p := (r,z)) hr]
    rfl
  have hm : 0 < mass (base A (r,z)) := mass_pos ha ⟨⟨hr.le,hr'⟩,abs_le.mp hz⟩
  rw [hu] at hm ⊢
  obtain ⟨hk,hn⟩ := margins hr hr' hz (hw _ _ hr hr' hz).1 (hw _ _ hr hr' hz).2.2
  have he : 0 ≤ e z := by delta e; nlinarith [abs_le.mp hz]
  have hl := Real.sqrt_pos.mpr hm
  exact bound he hk hl (Real.sq_sqrt hm.le) (add_pos hl hn) x n p U W

end Submission.Lib.CliffordSliceDual
