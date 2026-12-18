import Submission.Lib.CliffordNegative.Bound
import Submission.Lib.CliffordSliceHessian

/-! # Enclosing the two coefficients of a radial variation

Differentiate the value and logarithmic radial derivative, leaving the
angular derivative fixed. Dropping a square gives the upper bound used
in the interval computation.
-/
open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordAngular.Angular hiding Data sq Jet
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSliceHessian
open Submission.Lib.CliffordRanges
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNegative

theorem algebra {D : ℝ} (hd : 0 < D) (R S C U T x y : ℝ) :
    (D * quadratic C U T x y - (R*x+S*y)^2) / (√D)^3 ≤
    quadratic ((C-R^2*D⁻¹)*√(D⁻¹)) ((U-R*S*D⁻¹)*√(D⁻¹)) (T*√(D⁻¹)) x y := by
  rw [Real.sqrt_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show (√D)^3 = D*√D by rw [pow_succ,Real.sq_sqrt hd.le]]
  delta quadratic
  have h := Real.sqrt_pos.mpr hd
  field_simp
  nlinarith only [sq_nonneg (S*y)]

def val (z b c : ℝ) := (1-z^2)*(b+2*z*c)^2+1-z^2*(b^2)^2
def slope (z b c : ℝ) := (1-z^2)*(b+2*z*c)-z^2*b^2*b*2
def T (z b : ℝ) := z^2 * (1+b^2)^2
def R (z b a c : ℝ) := b*val z b c+(1+b^2)*slope z b c+z^2*(1+b^2)*a^2*b*2
def S (z b a : ℝ) := T z b*a
def C (z b a c : ℝ) :=
  val z b c + b*slope z b c*4 + (1+b^2)*(1-z^2-z^2*b^2*6) +
    z^2*(b^2*4+(1+b^2)*2)*a^2
def U (z b a : ℝ) := z^2*(1+b^2)*b*a*4
def D (z b a c : ℝ) := (1+b^2)*val z b c+T z b*a^2

theorem mass_value (z b a c : ℝ) : mass (z,b,a,c) = D z b a c := by
  dsimp only [mass,Submission.Lib.CliffordTriangle.Cylinder.area,D,T,val]
  ring

theorem mass_min {z b : ℝ} (hz : |z| ≤ 1) (hb : |z| * b^2 ≤ 993/1000) (a c : ℝ) :
    1/100 ≤ D z b a c := by
  have hv : 1/100 ≤ val z b c := by
    have h : 0 ≤ 1-z^2 := by nlinarith [abs_le.mp hz]
    have e : (|z| * b^2)^2 ≤ (993/1000:ℝ)^2 := by
      exact pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow,sq_abs] at e
    delta val
    linarith only [e,mul_nonneg h (sq_nonneg (b+2*z*c))]
  delta D T
  linarith only [hv, mul_nonneg (sq_nonneg b) (show 0 ≤ val z b c by linarith),
    show 0 ≤ z^2*(1+b^2)^2*a^2 by positivity]

theorem numerator {z s : ℝ} (hs : s^2 = 1-z^2) (b a c x y : ℝ) :
    num z s b a c x (z*y) (s*z*0) =
    D z b a c * quadratic (C z b a c) (U z b a) (T z b) x y -
      (R z b a c*x+S z b a*y)^2 := by
  simp only [num,mul_zero,add_zero]
  have e₁ : first z b (z*a) (s*(b+2*z*c)) x (z*y) (s*x) = R z b a c*x+S z b a*y := by
    delta first R S val slope T
    rw [mul_pow s,show s*(b+2*z*c)*(s*x) = s^2*((b+2*z*c)*x) by ring,hs]
    ring
  have e₂ : quad z b (z*a) (s*(b+2*z*c)) x (z*y) (s*x) =
      quadratic (C z b a c) (U z b a) (T z b) x y := by
    delta quad quadratic C U T val slope
    rw [mul_pow s, mul_pow s,show s*(b+2*z*c)*(s*x) = s^2*((b+2*z*c)*x) by ring,hs]
    ring
  rw [e₁,e₂,← mass_eq hs,mass_value]

theorem hess_bound {z b a c : ℝ} (hz : |z| ≤ 1) (hb : |z| * b^2 ≤ 993/1000) (x y : ℝ) :
    hess (z,b,a,c) (0,x,y,0) (0,x,y,0) ≤
    quadratic ((C z b a c-(R z b a c)^2*(D z b a c)⁻¹)*√((D z b a c)⁻¹))
      ((U z b a-R z b a c*S z b a*(D z b a c)⁻¹)*√((D z b a c)⁻¹))
      (T z b*√((D z b a c)⁻¹)) x y := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith [abs_le.mp hz])
  have hm : 0 < D z b a c := lt_of_lt_of_le (by norm_num) (mass_min hz hb a c)
  have h := cleared (b := b) (a := a) (c := c) hs (by rw [mass_value]; exact hm) x y 0
  rw [numerator hs,lag,mass_value] at h
  rw [(eq_div_iff (by positivity : (√(D z b a c))^3 ≠ 0)).mpr h]
  exact algebra hm _ _ _ _ _ _ _

private theorem twice {a : Box} {x : ℝ} (h : a.Has x) : (a.times 2).Has (x*2) := by
  simpa using h.times 2
private theorem four {a : Box} {x : ℝ} (h : a.Has x) : (a.times 4).Has (x*4) := by
  simpa using h.times 4
private theorem six {a : Box} {x : ℝ} (h : a.Has x) : (a.times 6).Has (x*6) := by
  simpa using h.times 6

theorem matrix_bound {z b a c : ℝ} (hz : |z| ≤ 1) (hb : |z| * b^2 ≤ 993/1000)
    {Z : Box} {j : Jet} (hZ : Z.Has z) (hj : j.Has b a c) (x y : ℝ) :
    hess (z,b,a,c) (0,x,y,0) (0,x,y,0) ≤ (matrix Z j).high x y := by
  obtain ⟨hB,ha,hc⟩ := hj
  have hx := sq_has hZ
  have h₂ := sq_has hB
  have he := Box.one_has.sub hx
  have hh := Box.one_has.add h₂
  have hv := hB.add (twice (hZ.mul hc))
  rw [show z*c*2 = 2*z*c by ring] at hv
  have hk := ((he.mul (sq_has hv)).add Box.one_has).sub (hx.mul (sq_has h₂))
  have hl := (he.mul hv).sub (twice ((hx.mul h₂).mul hB))
  have hm := he.sub (six (hx.mul h₂))
  have ht := hx.mul (sq_has hh)
  have hd := (hh.mul hk).add (ht.mul (sq_has ha))
  have hr := ((hB.mul hk).add (hh.mul hl)).add
    (twice (((hx.mul hh).mul (sq_has ha)).mul hB))
  have hs := ht.mul ha
  have hC := ((hk.add (four (hB.mul hl))).add (hh.mul hm)).add
    ((hx.mul ((four h₂).add (twice hh))).mul (sq_has ha))
  have hu := four (((hx.mul hh).mul hB).mul ha)
  have hmin := mass_min hz hb a c
  have hlow : (10000000000000:ℕ) ≤ D z b a c*(K:ℝ) := by
    delta K
    push_cast
    linarith
  have hi := hd.inv (by decide : 0 < 10000000000000) hlow
  have hp : 0 < D z b a c := by linarith
  have hL := hi.root (c := 0) (by change (0:ℝ) ≤ (D z b a c)⁻¹ * K; positivity)
  exact (hess_bound hz hb x y).trans (Q.bound (q := matrix Z j)
    ((hC.sub ((sq_has hr).mul hi)).mul hL)
    ((hu.sub ((hr.mul hs).mul hi)).mul hL)
    (ht.mul hL) x y)

theorem reflected {z b a c : ℝ} (hz : |z| ≤ 1) (hb : |z| * b^2 ≤ 993/1000) (x y : ℝ) :
    hess (-z,b,a,-c) (0,x,y,0) (0,x,y,0) = hess (z,b,a,c) (0,x,y,0) (0,x,y,0) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith [abs_le.mp hz])
  have hm : 0 < D z b a c := lt_of_lt_of_le (by norm_num) (mass_min hz hb a c)
  have hd : D (-z) b a (-c) = D z b a c := by delta D val T; ring
  have h₁ := cleared (b := b) (a := a) (c := c) hs (by rw [mass_value]; exact hm) x y 0
  have hs' : (√(1-z^2))^2 = 1-(-z)^2 := by rw [neg_sq]; exact hs
  have h₂ := cleared (b := b) (a := a) (c := -c) hs' (by rw [mass_value,hd]; exact hm) x y 0
  rw [numerator hs,lag,mass_value] at h₁
  rw [numerator hs',lag,mass_value,hd] at h₂
  apply mul_right_cancel₀ (by positivity : (√(D z b a c))^3 ≠ 0)
  rw [h₁,h₂]
  simp only [C,U,T,S,R,slope,val,neg_sq,mul_neg,neg_mul,neg_neg]

end Submission.Lib.CliffordNegative
