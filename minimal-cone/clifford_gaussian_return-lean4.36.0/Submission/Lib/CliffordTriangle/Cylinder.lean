import Submission.Lib.CliffordAngular.Angular

/-! # Graph equation in squared radius and latitude

Write G(r,t) = r p(r,T) where T = t / √r and r is squared radius in
the closed unit ball. At a zero the normalized block difference equals
p(r,T). These variables have a fixed scale at the outer boundary.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Cylinder

def radial (l r : ℝ) := 4*r^2*(1-r)*(1-r+l*r)
def driftR (l r : ℝ) := 8*r*(1-r)*(1-r+l*r) + 4*r*(1-r) - 2*r^2*(1+l)
def halfDeriv (l r : ℝ) := 4*r*(1-r)*(1-r+l*r) - 2*r^2*(1-r+l*r) -
  2*r^2*(1-r)*(1-l)
def K (T p b : ℝ) := 4*(1-T^2) + b^2 - (T*b-2*p)^2
def V (T p b : ℝ) := 2*T*p+(1-T^2)*b

/-- Principal and lower-order terms for an arbitrary radial variable.
B represents squared speed, D the radial drift, H half the derivative of B. -/
def eqn (B D H T : ℝ) (p : Jet) :=
  let A := K T p.y p.b + B*p.a^2
  let v := V T p.y p.b
  let c := T*p.b-2*p.y
  B * K T p.y p.b * p.c - B*p.a*v*p.d +
    (4*((1-T^2)^2-p.y^2)+(1-T^2)*B*p.a^2)*p.e +
    A*(D*p.a+6*p.y-2*T*p.b) - B*p.a^2*(2*c+H*p.a) -
    v*(-4*T+c*p.b)

def compact (l r T : ℝ) (p : Jet) :=
  eqn (radial l r) (driftR l r) (halfDeriv l r) T p

def toSection (a T : ℝ) (p : Jet) : Jet where
  y := a^2*p.y
  a := p.y + a^2*p.a - T*p.b/2
  b := a*p.b
  c := 2*p.a + a^2*p.c - T*p.d/2 + (T^2*p.e-T*p.b)/(4*a^2)
  d := a*p.d + (p.b-T*p.e)/a
  e := p.e

theorem gram_toSection (a T : ℝ) (p : Jet) :
    gram (toSection a T p).b (a^2) (a*T) (toSection a T p).y =
      a^4 * K T p.y p.b := by
  delta gram
  simp only [toSection,K]
  ring

theorem norm_toSection (a T : ℝ) (p : Jet) :
    let J := toSection a T p
    let m := speed J (a^2) (a*T) J.y
    let g := square (a^2) (a*T) J.y m J.b
    let d := drift J (a^2) (a*T) J.y
    ∀ l, g + l*(1-a^2)*d^2 = a^2 * (K T p.y p.b + radial l (a^2)*p.a^2) := by
  intro J m g d l
  dsimp only [J,m,g,d]
  delta speed drift
  simp only [toSection,square,K,radial]
  ring

set_option maxHeartbeats 4000000 in
theorem section_eq {a : ℝ} (ha : a ≠ 0) (l T : ℝ) (p : Jet) :
    value l (toSection a T p) (a^2) (a*T) (toSection a T p).y =
      a^2 * compact l (a^2) T p := by
  delta value speed drift axial
  simp only [quadratic,laplace,square,difference,toSection,
    compact,eqn,K,V,radial,driftR,halfDeriv]
  field_simp
  ring


theorem KH (T p b : ℝ) :
    (1-T^2)*K T p b - V T p b^2 = 4*((1-T^2)^2-p^2) := by
  unfold K V
  ring

theorem det (B T : ℝ) (p : Jet) :
    (B*K T p.y p.b) * (4*((1-T^2)^2-p.y^2)+(1-T^2)*B*p.a^2) -
        (B*p.a*V T p.y p.b)^2 =
      4*B*((1-T^2)^2-p.y^2)*(K T p.y p.b + B*p.a^2) := by
  unfold K V
  ring

theorem interior_pos {T p : ℝ} (h : |p| < 1-T^2) (b : ℝ) : 0 < K T p b := by
  have hs : 0 < (1-T^2)^2-p^2 := by
    have := sq_lt_sq' (abs_lt.mp h).1 (abs_lt.mp h).2
    linarith
  have ht : 0 < 1-T^2 := (abs_nonneg _).trans_lt h
  exact pos_of_mul_pos_right (by nlinarith [KH T p b,sq_nonneg (V T p b)]) ht.le

theorem rim (l T : ℝ) (p : Jet) :
    compact l 1 T p = eqn 0 0 0 T p - 2*(1+l)*K T p.y p.b*p.a := by
  simp only [compact,radial,driftR,halfDeriv,eqn]
  ring

theorem rim_slope {l T : ℝ} (hl : 0 ≤ l) (p : Jet) (hk : 0 < K T p.y p.b) :
    compact l 1 T p = 0 ↔ p.a = eqn 0 0 0 T p / (2*(1+l)*K T p.y p.b) := by
  rw [rim,eq_div_iff (by positivity), sub_eq_zero, mul_comm p.a, eq_comm]

def composeR (v w : ℝ) (p : Jet) : Jet :=
  ⟨p.y, v*p.a, p.b, v^2*p.c+w*p.a, v*p.d, p.e⟩

theorem radial_change (B D H T v w : ℝ) (p : Jet) :
    eqn B D H T (composeR v w p) =
      eqn (B*v^2) (D*v+B*w) (H*v+B*w) T p := by
  simp only [eqn,composeR]
  ring

/-- Equation in log radius u, with x = exp(2u). -/
def cylinder (l x T : ℝ) (p : Jet) := eqn (1+l*x) (4-(1-l)*x) (l*x) T p

theorem log_radius (l x T : ℝ) (hx : 0 ≤ x) (p : Jet) :
    let r := x/(1+x)
    cylinder l x T (composeR (2*r*(1-r)) (4*r*(1-r)*(1-2*r)) p) =
      compact l r T p := by
  unfold cylinder compact radial driftR halfDeriv
  dsimp only
  rw [radial_change]
  congr 1 <;> field_simp <;> ring

/-- Equation in inverse squared radius z. Coefficients extend to z = 0. -/
def cap (l z T : ℝ) (p : Jet) :=
  eqn (4*z*(z+l)) (2*(1+l)-4*z) (4*z+2*l) T p

theorem inv_radius (l z T : ℝ) (hz : 0 ≤ z) (p : Jet) :
    let r := 1/(1+z)
    cap l z T (composeR (-r^2) (2*r^3) p) = compact l r T p := by
  unfold cap compact radial driftR halfDeriv
  dsimp only
  rw [radial_change]
  congr 1 <;> field_simp <;> ring

end Submission.Lib.CliffordTriangle.Cylinder
