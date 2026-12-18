-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Cleared.lean.
import Submission.Obl.Clifford__trialGrowth.Repair.Regular
import Submission.Lib.CliffordTriangle

/-! ## The residual in terms of derivatives on the triangle
Write y = sz and G(s,y) = U(s,y²). The factor y clears the last
occurrence of the quotient (∂G/∂y)/y. The Jet convention uses twice
the mixed derivative in the fifth entry.
-/
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open scoped ContDiff
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.ExtensionBound

def whole {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α]
    (o s y U a b c d e w q K I B : α) :=
  let v := y*y
  let X := s*s-v
  let W := s*U*U
  let h := o+W
  let sq := W*W
  let H := U+(2:ℤ) • y*b
  let V := H+(2:ℤ) • s*a
  let T := V+(3:ℤ) • y*b+s*y*d+(2:ℤ) • v*e
  let g := o-v*U*U*U*U
  let m := h*(X*H*H+s*g)
  let L := w*w
  let A := L*q*q*V*V
  let f := X*y*b
  let K2 := K*K
  let K3 := K*K2
  let P := m*q*((B*K2+w*q*K*(o-(3:ℤ) • s)+(2:ℤ) • s*L*I)*V+
    (2:ℤ) • L*q*K*((3:ℤ) • s*a+(2:ℤ) • s*s*c+(3:ℤ) • y*b+(2:ℤ) • s*y*d+(2:ℤ) • v*e))
  let Q := (4:ℤ) • (s*g*K2+v*h*A)*K*(X*(y*e+(2:ℤ) • b)-(2:ℤ) • y*(U+y*b))
  let R := (4:ℤ) • q*q*K*h*L*V*H*X*T
  let J := B*q*h*h*v*A*V+(2:ℤ) • A*h*K*(U*(s*s+v*(o+(2:ℤ) • W))+f)+
    U*K3*(s*((5:ℤ) • sq+(3:ℤ) • o)+v*U*U*((3:ℤ) • o-(3:ℤ) • sq-(8:ℤ) • W))
  let E := f*K3*((2:ℤ) • y*U*U*((11:ℤ) • W-(9:ℤ) • o)*h+
    (4:ℤ) • b*U*((2:ℤ) • s*s+v*((5:ℤ) • sq-(2:ℤ) • W-(9:ℤ) • o))+
    (8:ℤ) • y*b*b*(s*s-v*((2:ℤ) • W+(3:ℤ) • o)))
  h*(y*(P-R+J)+Q)+E

def evaluate {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α]
    (o C D s y U a b c d e w : α) :=
  let q := o+D*s
  let K := q+(2:ℤ) • D*s*w
  let I := D*(K-((3:ℤ) • o-(4:ℤ) • s)*q)
  let B := (4:ℤ) • w-C*q*q*s
  whole o s y U a b c d e w q K I B

def triangle (u : Function2) (p : ℝ × ℝ) := u (p.1,p.2^2)

def adjusted (y : ℝ) (p : Jet) : Jet :=
  ⟨p.y,p.a,2*y*p.b,p.c,2*y*p.d,2*p.b+4*y^2*p.e⟩

theorem jet_triangle {u : Function2} (h : ContDiff ℝ ∞ u) (s y : ℝ) :
    jet (triangle u) (s,y) = adjusted y (jet u (s,y^2)) := by
  have hh : ContDiffAt ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) (s,y) := contDiffAt_snd
  unfold triangle
  simp only [pow_two]
  rw [jet_comp h.contDiffAt contDiffAt_fst (hh.mul hh),jet_prod hh hh,jet_snd,jet_fst]
  simp only [composite,lin,quad,Submission.Lib.CliffordTriangle.Cylinder.prod,
    adjusted,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem whole_real (o s y U a b c d e w q K I B : ℝ) :
    whole o s y U a (2*y*b) c (2*y*d) (2*b+4*y^2*e) w q K I B =
      y * Repair.numerator o s (y^2) U a b c d e w q K I B := by
  simp only [whole,Repair.numerator,zsmul_eq_mul,Int.cast_ofNat]
  ring

theorem whole_jet {u : Function2} (h : ContDiff ℝ ∞ u) (s y : ℝ) :
    let J := jet (triangle u) (s,y)
    evaluate 1 (5/32) (3/2) s y J.y J.a J.b J.c J.d J.e (1-s) =
      y * Repair.expression s (y^2) (jet u (s,y^2)) := by
  simp only [jet_triangle h,evaluate,adjusted,whole_real,Repair.expression,Repair.regular]

end Submission.Obl.Clifford__trialComplexBound.ExtensionBound
