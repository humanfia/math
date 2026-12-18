-- Adapted from: here:root
-- My earlier x0050 work, StripModel.lean and StripSymbol.lean.
import Submission.Lib.CliffordTriangle.Equation

/-! # The nonlinear equation in squared angular coordinate

Use s = R²/(c+R²), x = z², b = √s F(s,x). The geometric
strip operator on (T,Q) = (z b, z(1−b²)) has a factor -z√s.
After cancellation the equation is polynomial through all four faces.
-/

open Submission.Lib.CliffordAngular.Angular (Jet)
open Submission.Lib.CliffordTriangle
open Cylinder
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSquare

def K (c l s : ℝ) := 4*(1-s)*(1-s+l*c*s)
def D (c l s : ℝ) := 4*(1-2*s)*(1-s+l*c*s)+2*(4*(1-s)-(1-l)*c*s)
def H (c l s : ℝ) := 4*(1-s)*(1-s+l*c*s) - 2*s*(1-s+l*c*s) -
  2*s*(1-s)*(1-l*c)

def gap (s x y : ℝ) := 1-x*s^2*y^4
def h (s y : ℝ) := 1+s*y^2
def N (s x y w : ℝ) := gap s x y + s*(1-x)*w^2
def P (k s x y v : ℝ) := gap s x y + k*s*x*h s y*v^2/4
def mass (k s x y v w : ℝ) := h s y*(N s x y w+k*s*x*h s y*v^2/4)

def base (k d j s x y v b : ℝ) :=
  let A := y+2*x*b
  let W := y+4*x*b
  let C := 1-s*y^2
  let L := y*C+4*x*b
  let U := C-4*s*x*y*b
  let f := h s y
  mass k s x y v W * (d*f*v/2-6*C*A+2*y*U) +
    k*s*x*f^2*v^2/4*(-2*L-j*f*v/2) - (gap s x y-s*y*(1-x)*W)*(4*s*y*A^2+L*U)

def expand (k d j s x y v b u r t : ℝ) :=
  let A := y+2*x*b
  let W := y+4*x*b
  let f := h s y
  k*f*N s x y W/4 * (f*u+2*s*A*v^2) -
    k*s*(1-x)*f*W*v*(f*(v+2*x*r)+4*x*s*A*v*b) +
    8*(1-x)*P k s x y v * (f*(2*b+t)+4*x*s*A*b^2) +
    base k d j s x y v b

def scaled (ρ z y v b u r t : ℝ) : Jet :=
  ⟨ρ*y,v/(2*ρ),2*ρ*z*b,u/(4*ρ^3),2*z*r/ρ,2*ρ*t⟩

set_option maxHeartbeats 4000000 in
theorem strip_expand (k d j ρ z y v b u r t : ℝ) (hρ : ρ ≠ 0) :
    let g := scaled ρ z y v b u r t
    strip (ρ^4*k) (ρ^2*d) (ρ^2*j) (rAxis (ρ^2)) (latitude z g) (block z g) =
      -(z*ρ) * expand k d j (ρ^2) (z^2) y v b u r t := by
  simp only [strip,rAxis,latitude,block,prod,tAxis,pair,lower,lengthSq,scaled,
    expand,N,P,h,gap,base,mass]
  field_simp
  ring

def adapt (ρ z : ℝ) (p : Jet) : Jet :=
  scaled ρ z p.y (p.y+2*ρ^2*p.a) p.b (-p.y+4*ρ^2*p.a+4*ρ^4*p.c)
    (p.b+ρ^2*p.d) (p.b+2*z^2*p.e)

def eqn (c l s x : ℝ) (p : Jet) :=
  expand (K c l s) (D c l s) (H c l s) s x p.y (p.y+2*s*p.a) p.b
    (-p.y+4*s*p.a+4*s^2*p.c) (p.b+s*p.d) (p.b+2*x*p.e)

theorem equation {ρ : ℝ} (hρ : ρ ≠ 0) (l z : ℝ) (p : Jet) :
    Triangle.op l (ρ^2) z (adapt ρ z p) = -(z*ρ)*eqn 1 l (ρ^2) (z^2) p := by
  have hr : radial l (ρ^2) = ρ^4*K 1 l (ρ^2) := by unfold radial K; ring
  have hd : driftR l (ρ^2) = ρ^2*D 1 l (ρ^2) := by unfold driftR D; ring
  have hh : halfDeriv l (ρ^2) = ρ^2*H 1 l (ρ^2) := by unfold halfDeriv H; ring
  rw [Triangle.op,hr,hd,hh,adapt,strip_expand _ _ _ _ _ _ _ _ _ _ _ hρ,eqn,
    show ρ^4 = (ρ^2)^2 by ring]

end Submission.Lib.CliffordSquare
