import Submission.Obl.Clifford__gaussianFirstBarrier.Stationary
import Submission.Obl.Clifford__gaussianFirstBarrier.Pairing

/-! ## The polynomial part of the diagonal comparison

In S the reference Hessian and quotient of the reference angular
slope by q are held common to both curves. This leaves their differences
in the two prescribed equations as explicit terms with known signs or
controlled by the derivative test.
-/
open Submission.Lib.CliffordDrivenTriangle (K gap weight)
open Submission.Lib.CliffordSupport.Quadratic (bias)
open Submission.Lib.CliffordSignedSystem (L P Q)
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step Motion)
open scoped Angle.Step Angle.Motion

structure Factors (R : Type) where
  r : R
  q : R
  x : R
  y : R
  w : R
  o : R
  a : R
  b : R
  c : R
  G : R
  U : R
  V : R
  i : R
  j : R
  h : R
  t : R

structure Terms (R : Type) where
  K : R
  D : R
  O : R
  X : R
  B : R
  Y : R
  L : R
  S : R

section
variable {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [OfNat R 1] [OfNat R 2]
  [OfNat R 4] [OfNat R 5] [OfNat R 8] [OfNat R 10]

def terms (f : Factors R) : Terms R :=
  let r := f.r
  let q := f.q
  let a := f.a
  let b := f.b
  let c := f.c
  let K := 1+r*(a*a)
  let D := K*f.G
  let O := f.o+(a*a)*f.w
  let X := D*(1+O*f.x)+(K*K)*f.w*f.y*(f.V*f.V)
  let B := D*O+(K*K)*f.w*f.V*f.U
  let Y := D*(K*f.w-O*f.x)+(K*K)*f.w*f.x*(f.U*f.U)
  let p := a+q*c
  let d := a+2*q*c
  let u := 2*(q*b)
  let m := r*u+q*d
  let L := K*(f.G+r*(d*d+u*u)+2*q*d*u+O*(m*m))
  let P := 4*K*f.w*(r*f.G+4*f.x*f.y*(d*d))
  let M := 4*K*f.w*(f.G-4*f.x*f.y*d*(2*b))
  let Q := 4*(f.G*(r+O*(q*q))+K*f.w*(4*f.x*f.y)*(u*u))
  let T := 4*q*(f.G*O+K*f.w*(4*f.x*f.y)*(2*b*(2*b)))
  let n := -(K*b+(a*a)*p)
  let A := 2*r*n+(K-2*r*a*p)*a-2*p*(1-r*(a*a))
  let W := 2*n+f.o*A
  let g := L+f.o*f.w*(q*q)*(A*A)
  let e := (q*q*(W*W)+4*(p*p))*(1-r*(a*a))-4*W*p*(r-q*q*(a*a))
  let Z := L*(10*n+f.o*(2*r*n-2*p*(1-r*(a*a)))-(5-r)*A)-
    2*n*g+2*p*e-f.w*(q*q)*(A*A*A)
  let J := K*(2*M*b+2*T*c)+P*(p*(4*a*b+2*r*b*b))+
    M*(2*p*(a*d+2*r*q*b*c))+Q*(p*(2*r*c*c))-Z
  let S := 4*f.x*X*f.i+8*f.x*f.y*B*f.j+4*f.y*Y*f.h+J+8*r*D*f.t
  ⟨K,D,O,X,B,Y,L,S⟩

end
noncomputable section

def rawFactors (r q : ℝ) (p h : Grid) (t : ℝ) : Factors ℝ :=
  ⟨r,q,x r q,y r q,(1-r)^2,r-2,p.a,p.b,p.c,gap q p.a,up q p,down q p,h.i,h.j,h.h,t⟩

def rawTerms (r q : ℝ) (p h : Grid) (t : ℝ) : Terms ℝ :=
  ⟨K r p.a,D r q p,o r p,X r q p,B r q p,Y r q p,size r q p,
    form r q p h.i h.j h.h + rest r q p + 8*r*D r q p*t⟩

theorem exact_terms (r q : ℝ) (p h : Grid) (t : ℝ) :
    terms (rawFactors r q p h t) = rawTerms r q p h t := by
  have he : 4*x r q*y r q = r^2-q^2 := by unfold x y; ring
  have hw : weight 0 r = (1-r)^2 := by unfold weight; ring
  have hb : bias 0 r = r-2 := by unfold bias; ring
  have hd : 2*(p.a+q*p.c)-p.a = p.a+2*q*p.c := by ring
  simp only [rawFactors,rawTerms,terms,form,X,B,Y,D,o,size,rest,low,zeroPart,m₁,m₂,
    n₀,axial,P,Q,L,K,hw,hb,hd,he,pow_two,pow_succ _ 2]

structure Data where
  r : ℝ
  q : ℝ
  e : ℝ
  k : ℝ
  v : ℝ
  b : ℝ
  d : ℝ
  tilt : ℝ
  p : Grid
  z : Grid

namespace Data
variable (a : Data)

def du := a.k+a.d-a.tilt
def dv := a.k*a.b+a.d+a.tilt
def cb := (1+a.b)/2
def cc := (1-a.b)/2

def after : Grid :=
  ⟨a.p.a+a.e*a.v,a.p.u+a.e,a.p.v+a.e*a.b,
    a.p.i+a.e*a.du,a.p.j+a.e*a.dv,a.p.h⟩
def later : Grid :=
  ⟨a.z.a+a.e,a.z.u+a.e*a.du,a.z.v+a.e*a.dv,
    a.z.i+a.e*(a.k*a.du),a.z.j+a.e*(a.k*a.dv),a.z.h⟩

def R : Step a.e a.k := ⟨a.r,0,1,0⟩
def T : Step a.e a.k := ⟨a.q,0,1,0⟩
def A : Step a.e a.k := ⟨a.p.a,a.v,a.z.a,1-a.k*a.v⟩
def U : Step a.e a.k := ⟨a.p.u,1,a.z.u,a.d-a.tilt⟩
def V : Step a.e a.k := ⟨a.p.v,a.b,a.z.v,a.d+a.tilt⟩
def G : Step a.e a.k := 1-(a.T*a.T)*(a.A*a.A*a.A*a.A)
def high : Step a.e a.k := a.A+2*a.T*a.U
def low : Step a.e a.k := a.A-2*a.T*a.V

def entries : Factors (Step a.e a.k) :=
  ⟨a.R,a.T,⟨x a.r a.q,0,1,0⟩,Step.fixed (y a.r a.q),
    ⟨(1-a.r)^2,0,-2*(1-a.r),0⟩,⟨a.r-2,0,1,0⟩,
    a.A,⟨a.p.b,a.cb,a.z.b,a.d⟩,⟨a.p.c,a.cc,a.z.c,-a.tilt⟩,
    a.G,a.high,a.low,⟨a.p.i,0,a.z.i,0⟩,⟨a.p.j,0,a.z.j,0⟩,⟨a.p.h,0,a.z.h,0⟩,
    ⟨a.p.c/a.q,0,(a.z.c-a.p.c/a.q)/a.q,0⟩⟩

def result := terms a.entries

end Data
end
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
