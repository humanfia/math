-- Adapted from: here:o046
import Submission.Lib.CliffordAngular.Angular

/-! # Cleared polynomial residual in the s,x strip variables

The chart used here is X=(5/32)s(1+3s/2)²/(1−s), b=√s U(s,x),
with x=z². The formula is the Gaussian residual after multiplying
by −(1+9s/2−3s²)³ and dividing by z√s. The jet in polynomial is
in (s,x) coordinates and its field d is twice
the mixed partial.
-/
set_option autoImplicit false
namespace Submission.Lib.CliffordLaurent
namespace Compute

/-- Polynomial numerator with the factors 1-s and all the radial chart
denominators cleared. Inputs are 1,c,d,s,x and U,U_s,U_x,U_ss,U_xx,U_sx. -/
def scaled {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α]
    (o c d s x U r t rr xx rx : α) : α :=
  let w := o-s
  let e := o-x
  let b := s*U*U
  let h := o+b
  let sq := b*b
  let V := U+(2:ℤ) • s*r
  let H := U+(4:ℤ) • x*t
  let T := V+(2:ℤ) • x*(t+(2:ℤ) • s*rx)
  let g := o-x*sq
  let m := h*(e*s*H*H+g)
  let q := o+d*s
  let K := q+(2:ℤ) • d*s*w
  let I := d*(K-((3:ℤ) • o-(4:ℤ) • s)*q)
  let L := s*w*w
  let A := L*q*q*V*V
  let B := (4:ℤ) • w-c*q*q*s
  let f := (2:ℤ) • e*x*t
  let K2 := K*K
  let K3 := K*K2
  let P := m*q*((B*K2+w*q*K*(o-(3:ℤ) • s)+(2:ℤ) • L*I)*V+(2:ℤ) • L*q*K*((3:ℤ) • r+(2:ℤ) • s*rr))
  let Q := (4:ℤ) • (g*K2+x*h*A)*K*(e*((6:ℤ) • t+(4:ℤ) • x*xx)-(2:ℤ) • (U+(2:ℤ) • x*t))
  let R := (4:ℤ) • q*q*K*h*L*V*H*e*T
  let D := B*q*h*h*x*A*V+(2:ℤ) • A*h*K*(U*(o+x*(o+(2:ℤ) • b))+f)+U*K3*((5:ℤ) • sq+(3:ℤ) • o+x*b*((3:ℤ) • o-(3:ℤ) • sq-(8:ℤ) • b))
  let E := f*K3*((2:ℤ) • b*((11:ℤ) • b-(9:ℤ) • o)*h+(8:ℤ) • s*t*U*((2:ℤ) • o+x*((5:ℤ) • sq-(2:ℤ) • b-(9:ℤ) • o))+(32:ℤ) • x*s*t*t*(o-x*((2:ℤ) • b+(3:ℤ) • o)))
  let res := h*(P+Q-R+D)+E
  res

end Compute

open Compute Submission.Lib.CliffordAngular.Angular
namespace Candidate

noncomputable def polynomial (s x : ℝ) (v : Jet) :=
  scaled 1 (5/32) (3/2) s x v.y v.a v.b v.c v.e (v.d/2)

end Candidate
end Submission.Lib.CliffordLaurent
