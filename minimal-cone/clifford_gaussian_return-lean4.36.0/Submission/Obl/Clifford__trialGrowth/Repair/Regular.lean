import Submission.Obl.Clifford__trialGrowth.Repair.Expansion

/-! ## Polynomial residual in s and v = s² x

After multiplying the square residual by s, all inverse powers of s
disappear. The constant and linear terms in s of the new polynomial
vanish identically, even with the six jet components held independent.
-/
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

def numerator {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α]
    (o s v U a b c d e w q K I B : α) :=
  let X := s*s-v
  let W := s*U*U
  let h := o+W
  let sq := W*W
  let H := U+(4:ℤ) • v*b
  let V := H+(2:ℤ) • s*a
  let T := V+(2:ℤ) • v*((5:ℤ) • b+s*d+(4:ℤ) • v*e)
  let g := o-v*U*U*U*U
  let m := h*(X*H*H+s*g)
  let L := w*w
  let A := L*q*q*V*V
  let f := (2:ℤ) • X*v*b
  let K2 := K*K
  let K3 := K*K2
  let P := m*q*((B*K2+w*q*K*(o-(3:ℤ) • s)+(2:ℤ) • s*L*I)*V+
    (2:ℤ) • L*q*K*((3:ℤ) • s*a+(2:ℤ) • s*s*c+(10:ℤ) • v*b+(4:ℤ) • s*v*d+(8:ℤ) • v*v*e))
  let Q := (4:ℤ) • (s*g*K2+v*h*A)*K*(X*((6:ℤ) • b+(4:ℤ) • v*e)-(2:ℤ) • (U+(2:ℤ) • v*b))
  let R := (4:ℤ) • q*q*K*h*L*V*H*X*T
  let J := B*q*h*h*v*A*V+(2:ℤ) • A*h*K*(U*(s*s+v*(o+(2:ℤ) • W))+f)+
    U*K3*(s*((5:ℤ) • sq+(3:ℤ) • o)+v*U*U*((3:ℤ) • o-(3:ℤ) • sq-(8:ℤ) • W))
  let E := f*K3*((2:ℤ) • U*U*((11:ℤ) • W-(9:ℤ) • o)*h+
    (8:ℤ) • b*U*((2:ℤ) • s*s+v*((5:ℤ) • sq-(2:ℤ) • W-(9:ℤ) • o))+
    (32:ℤ) • v*b*b*(s*s-v*((2:ℤ) • W+(3:ℤ) • o)))
  h*(P+Q-R+J)+E

def regular {α : Type} [Add α] [Sub α] [Mul α] [SMul ℤ α]
    (o C D s v U a b c d e : α) :=
  let w := o-s
  let q := o+D*s
  let K := q+(2:ℤ) • D*s*w
  let I := D*(K-((3:ℤ) • o-(4:ℤ) • s)*q)
  let B := (4:ℤ) • w-C*q*q*s
  numerator o s v U a b c d e w q K I B

open Expansion
variable {n : ℕ} {u : Pt → ℝ}

def form (h : Deg n u) : Expansion :=
  regular (number 1) (number (5/32)) (number (3/2)) Expansion.radial (parameter Deg.snd)
    (parameter h) (parameter h.r) (parameter h.x) (parameter h.r.r)
    (parameter (h.r.x.add h.x.r)) (parameter h.x.x)

set_option maxHeartbeats 2000000 in
theorem form_order (h : Deg n u) : (form h).n ≤ 9*n+20 := by
  simp only [form,regular,numerator,plus_n,minus_n,times_n,smul_n,number,Expansion.radial,parameter]
  simp (disch := omega) only [zero_add,max_self,max_eq_left,max_eq_right,Nat.reduceAdd]
  omega

set_option maxHeartbeats 2000000 in
theorem form_zero (h : Deg n u) (p : Pt) : (form h).c p = 0 := by
  simp only [form,regular,numerator,plus_c,minus_c,times_c,smul_c,number,parameter,
    Expansion.radial,Int.cast_ofNat,mul_zero,zero_mul,zero_add,add_zero,sub_zero,one_mul,mul_one]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem form_linear (h : Deg n u) (p : Pt) : (form h).l p = 0 := by
  simp only [form,regular,numerator,plus_l,minus_l,times_l,smul_l,plus_c,minus_c,times_c,
    smul_c,number,parameter,Expansion.radial,Int.cast_ofNat,mul_zero,zero_mul,zero_add,
    add_zero,sub_zero,one_mul,mul_one]
  ring

def expression (s v : ℝ) (J : Jet) :=
  regular 1 (5/32) (3/2) s v J.y J.a J.b J.c J.d J.e

theorem form_eval (h : Deg n u) (p : Pt) :
    (form h).f p = expression p.1 p.2 (jet u p) := by
  simp only [form,regular,numerator,plus_f,minus_f,times_f,smul_f,number,parameter,
    Expansion.radial,expression,jet,zsmul_eq_mul]

theorem factorization (h : Deg n u) :
    ∃ r, Deg (9*n+20) r ∧ ∀ p : Pt, expression p.1 p.2 (jet u p) = p.1^2*r p := by
  obtain ⟨r,hr,he⟩ := (form h).divide (form_zero h) (form_linear h)
  exact ⟨r,hr.mono (form_order h),fun p => (form_eval h p).symm.trans (he p)⟩

end Submission.Obl.Clifford__trialGrowth.Repair
