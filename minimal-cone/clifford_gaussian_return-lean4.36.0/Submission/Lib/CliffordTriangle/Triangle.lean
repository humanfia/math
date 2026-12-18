import Submission.Lib.CliffordTriangle.Strip

/-! # A single function on a strip

As suggested by the triangle coordinate of x0050 on root, use the
normalized data T = z b and Q = z (1 - b²). The central function b
is even in z. At z=±1 the parametrization forces one block to collapse.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Cylinder

def latitude (z : ℝ) (p : Jet) : Jet := prod (tAxis z) p

def block (z : ℝ) (p : Jet) : Jet :=
  let r := prod p p
  prod (tAxis z) ⟨1-r.y,-r.a,-r.b,-r.c,-r.d,-r.e⟩

def area (B z b a c : ℝ) :=
  (1+b^2)*((1-z^2)*(b+2*z*c)^2+1-z^2*b^4) + B*z^2*(1+b^2)^2*a^2

theorem density_eq (B u z : ℝ) (p : Jet) :
    density B (rAxis u) (latitude z p) (block z p) = area B z p.y p.a p.b := by
  simp only [density,rAxis,latitude,block,tAxis,prod,lengthSq,area]
  ring

theorem area_pos {B z b : ℝ} (hB : 0 ≤ B) (hz : |z| ≤ 1) (hb : |z*b^2| < 1)
    (a c : ℝ) : 0 < area B z b a c := by
  have h : 0 < 1-z^2*b^4 := by
    rw [show z^2*b^4=(z*b^2)^2 by ring]
    nlinarith [abs_lt.mp hb]
  have h' : 0 ≤ 1-z^2 := by nlinarith [abs_le.mp hz]
  unfold area
  rw [add_sub_assoc]
  positivity

theorem collapse (z b : ℝ) :
    (1-(z*b)^2)^2-(z*(1-b^2))^2 = (1-z^2)*(1-(z*b^2)^2) := by ring

theorem triangle_simple {b : ℝ} (hb : |b| < 1) (x : ℝ) : (1-b^2-2*b*x)+2*b*(b+x) = 1+b^2 ∧
    0 < (1-b^2)*((1-b^2-2*b*x)+2*b*(b+x))^2 := by
  have h : 1-b^2 > 0 := by nlinarith [abs_lt.mp hb]
  have e : (1-b^2-2*b*x)+2*b*(b+x) = 1+b^2 := by ring
  rw [e]
  exact ⟨rfl,by positivity⟩

/-- M_b / 2, with M the squared area density. -/
def source (B z b a c : ℝ) :=
  b*((1-z^2)*(b+2*z*c)^2+1-z^2*b^4) +
    (1+b^2)*((1-z^2)*(b+2*z*c)-2*z^2*b^3) + 2*B*z^2*(1+b^2)*b*a^2

/-- Numerator of the Euler equation for the area density. The symbols
B,D,H incorporate the radial weight and its logarithmic derivative. -/
def euler (B D H z : ℝ) (p : Jet) :=
  let h := 1+p.y^2
  let v := p.y+2*z*p.b
  let w := 1-z^2
  let m := area B z p.y p.a p.b
  let x := B*z^2*h^2*p.a
  let y := 2*z*h*w*v
  let s := source B z p.y p.a p.b
  let mu := H*z^2*h^2*p.a^2 + s*p.a + x*p.c + y*p.d/2
  let mz := h*(-z*v^2+w*v*2*p.b-z*p.y^4)+B*z*h^2*p.a^2+s*p.b+x*p.d/2+y*p.e
  let xu := D*z^2*h^2*p.a+B*z^2*(4*h*p.y*p.a^2+h^2*p.c)
  let yz := 2*h*(1-3*z^2)*v + 4*z*p.y*p.b*w*v + 2*z*h*w*(3*p.b+2*z*p.e)
  m * (xu+yz-s) - x*mu-y*mz

set_option maxHeartbeats 4000000 in
theorem euler_eq (B D H z u : ℝ) (p : Jet) :
    euler B D H z p =
      -(z*(1+p.y^2)) * strip B D H (rAxis u) (latitude z p) (block z p) := by
  simp only [euler,source,area,strip,rAxis,latitude,block,prod,tAxis,pair,lower,lengthSq]
  ring

end Submission.Lib.CliffordTriangle.Cylinder
