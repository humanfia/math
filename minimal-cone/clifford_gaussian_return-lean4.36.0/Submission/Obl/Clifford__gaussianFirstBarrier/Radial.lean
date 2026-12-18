import Submission.Obl.Clifford__gaussianFirstBarrier.Cover

/-! # A differentiated comparison in the radial direction

Here the angular diffusion coefficient removes the second angular
derivative, which is not controlled at a radial derivative maximum.
The factor of z in the lower angular drift is divided out using the
trial slopes only. A small positive tilt in z excludes an axial peak.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (Step parts)
open scoped Angle.Step

structure Packet (R : Type) where
  Y : R
  S : R
  C : R
  h : R
  g : R
  l : R

structure Input (R : Type) where
  R₀ : R
  ξ : R
  D : R
  H : R
  D' : R
  H' : R
  z : R
  b : R
  a : R
  w : R
  c : R
  u : R
  e : R
  cr : R
  dr : R
  er : R
  wr : R
  σ : R
  k : R
  y : R
  α : R
  β : R
  y' : R
  δ : R
  τ : R

section
variable {R : Type} [Add R] [Neg R] [Mul R] [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 3]
  [OfNat R 4] [OfNat R 5] [OfNat R 8] [OfNat R 9] [OfNat R 11]

def Input.B (x : Input R) := 4*x.R₀*x.R₀*x.ξ*x.ξ
def Input.B' (x : Input R) := 8*x.R₀*x.ξ*(1+(-(2*x.R₀)))

def sample (x : Input R) : Packet (Step x.σ x.k) :=
  let B : Step x.σ x.k := ⟨x.B,0,x.B',0⟩
  let z : Step x.σ x.k := .fixed x.z
  let a : Step x.σ x.k := ⟨x.a,x.α,x.c,x.δ⟩
  let o := parts B ⟨x.D,0,x.D',0⟩ ⟨x.H,0,x.H',0⟩ z
    ⟨x.b,x.y,x.a,x.y'⟩ a ⟨x.z*x.w,x.β,x.u,-x.τ⟩
    ⟨x.c,x.k*x.α+x.δ,x.cr,0⟩ ⟨2*x.u,2*(x.k*x.β + -x.τ),x.dr,0⟩ ⟨x.e,0,x.er,0⟩
  ⟨4*o.h*(o.g+B*(z*z)*o.h*a*a),o.S,o.C,o.h,o.g,o.l⟩

variable [Sub R] [OfNat R 1000000] [OfNat R 200000000000000000000000000]

def gain (x : Input R) :=
  let o := sample x
  let h := o.h.finish
  4*x.R₀*x.R₀*(200000000000000000000000000*h*h*o.g.finish*x.α*x.α-1000000*o.C.finish)*x.ξ*x.ξ

def score (x : Input R) :=
  let o := sample x
  let Y := o.Y.finish
  let J := o.Y.slope
  Y*o.S.cost-J*o.S.gap -
    2*o.l.finish*(Y*(o.Y.gap*x.wr+o.Y.cost*x.w)-J*o.Y.gap*x.w) + Y*gain x

end
end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
