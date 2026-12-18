import Submission.Obl.Clifford__gaussianFirstBarrier.Pairing

/-! ## Algebraic test for an angular derivative maximum

Write the strip operator as z S + T. The coefficient C of the radial
operator and its derivative eliminate the uncontrolled second radial
derivative of the error. The positive term left by the convex penalty
is estimated using the first square of the diffusion.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open scoped Step

structure Parts (R : Type) where
  C : R
  S : R
  T : R
  h : R
  g : R
  l : R

def parts {R : Type} [Add R] [Sub R] [Neg R] [Mul R]
    [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5] [OfNat R 8]
    [OfNat R 9] [OfNat R 11] (B D H z b a v c d e : R) : Parts R :=
  let x := b*b
  let y := x*x
  let u := z*z
  let l := 1-u
  let h := 1+x
  let j := b+2*z*v
  let g := 1-u*y
  let m := h*(g+l*(j*j))
  let q := B*u*h*a*a
  let rem :=
    B*(D-H)*h*h*h*u*a*a*a +
    2*B*a*a*h*h*(b*(1+u*(1+2*x)) + l*z*v) +
    b*h*(5*y+3+u*x*(-3*y-8*x+3)) +
    l*v*(2*z*x*h*(11*x-9) + 4*v*b*(2+u*(5*y-2*x-9)) +
        8*z*v*v*(1-u*(2*x+3)))
  let C := h*m
  let X := 2*h*h*a*j*l
  let Y := 4*h*(g+q)
  ⟨C,(-C)*(B*c+D*a)-Y*(l*e-2*(b+z*v))+B*(X*(z*d+2*a))-rem,
    -2*Y*l*v,h,g,l⟩

structure Inputs (R : Type) where
  B : R
  D : R
  H : R
  z : R
  b : R
  a : R
  v : R
  c : R
  d : R
  e : R
  az : R
  cz : R
  dz : R
  ez : R
  σ : R
  k : R
  w : R
  α : R
  β : R
  w' : R
  square : R

section
variable {R : Type} [Add R] [Neg R] [Mul R] [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5] [OfNat R 8] [OfNat R 9] [OfNat R 11]

def samples (x : Inputs R) : Parts (Step x.σ x.k) :=
  parts (.fixed x.B) (.fixed x.D) (.fixed x.H)
    ⟨x.z,0,1,0⟩ ⟨x.b,x.w,x.v,x.w'⟩ ⟨x.a,x.α,x.az,0⟩ ⟨x.v,x.β,x.e,0⟩
    ⟨x.c,0,x.cz,0⟩ ⟨x.d,2*x.k*x.α,x.dz,0⟩ ⟨x.e,x.k*x.β,x.ez,0⟩

variable [Sub R] [OfNat R 20000000] [OfNat R 200000000000000000000000]

def score (x : Inputs R) :=
  let o := samples x
  let C := o.C.finish
  let J := o.C.slope
  x.z*x.z*(C*o.S.cost-J*o.S.gap) +
    (x.z*(C*o.T.cost-J*o.T.gap)-C*o.T.gap) +
    x.z*x.z*C*o.h.finish*o.g.finish*
      (200000000000000000000000*4*o.l.finish*x.β*x.β + 20000000*x.B*o.h.finish*x.square)

end
end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
