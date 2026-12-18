import Submission.Lib.CliffordDrivenTriangle

/-!
# The quasilinear equation for the signed height

Write B = qA. The three weights of the Hessian of B, the conormal and
its squared length depend just on (r,q,A,Bᵣ,Bq). In the remainder the
only explicit derivatives of A occur as q Aᵢ Aⱼ.
-/

open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (Jet jet dr dt)
open Submission.Lib.CliffordStripModel
open Submission.Lib.CliffordDrivenTriangle
open Submission.Lib.CliffordNewton (tt dd jet_T jet_D)
open Submission.Lib.CliffordTriangle.Cylinder (tAxis rAxis prod)
open scoped ContDiff
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordSignedSystem

/-- Here a = A, u = Bᵣ, v = Bq. -/
def N (r q a u v : ℝ) : Coeff :=
  ⟨-K r a*u-q*a^2*v, K r a-2*r*a*v,-v⟩

def X (r q a : ℝ) : Triple := (r,q*a,q*(1-r*a^2))
def V (r q a u : ℝ) : Coeff := ⟨1,u,-q*a^2-2*r*a*u⟩

def P (l r q a v : ℝ) :=
  4 * K r a * weight l r * (r * gap q a + (r^2-q^2)*(2*v-a)^2)

def M (l r q a u v : ℝ) :=
  4 * K r a * weight l r * (q * gap q a - (r^2-q^2)*(2*v-a)*(2*u))

def Q (l r q a u : ℝ) :=
  4 * (gap q a * (r + (bias l r + a^2*weight l r)*q^2) +
    K r a * weight l r * (r^2-q^2)*(2*u)^2)

def L (l r q a u v : ℝ) :=
  K r a * (gap q a + r * ((2*v-a)^2 + (2*u)^2) + 2*q*(2*v-a)*(2*u) +
    (bias l r + a^2 * weight l r)*(r*(2*u)+q*(2*v-a))^2)

def Z (l r q a u v : ℝ) := zeroth l (X r q a) (N r q a u v)

section
variable (l r q a u v : ℝ)

set_option maxHeartbeats 1200000

theorem cofactor_r :
    let w := radialForm (N r q a u v)
    adj (bias l r) (X r q a) w w = P l r q a v := by
  simp only [radialForm,N,X,adj,bias,K,P,gap,weight]
  ring

theorem cofactor_m :
    adj (bias l r) (X r q a) (radialForm (N r q a u v)) (V r q a u) =
    -M l r q a u v := by
  simp only [radialForm,N,V,X,adj,bias,K,M,gap,weight]
  ring

theorem cofactor_q :
    adj (bias l r) (X r q a) (V r q a u) (V r q a u) = Q l r q a u := by
  simp only [V,X,adj,bias,K,Q,gap,weight]
  ring

theorem length_eq :
    let n := N r q a u v
    let x := X r q a
    n.pair n x + bias l r * (n.ax x)^2 = L l r q a u v := by
  simp only [N,X,Coeff.pair,Coeff.ax,L,K,gap,weight,bias]
  ring

/-- The residual curvature after extracting K times the Hessian of B. -/
def C (r a u v w₁ w₂ w₃ : ℝ) : Curv :=
  ⟨v * (4*a*u+2*r*w₁), 2*v * (a*(2*v-a)+2*r*w₂), v * (2*r*w₃)⟩

def addH (k : ℝ) (B : Jet) (c : Curv) : Curv :=
  ⟨k * B.c + c.rr, k * B.d + c.rq, k * B.e + c.qq⟩

theorem frame (F : Jet) :
    let B := tt q F
    let Y := dd r q F
    let n := N r q F.y B.a B.b
    detN B Y = n ∧ (r,B.y,Y.y) = X r q F.y ∧
    (⟨1,B.a,Y.a⟩ : Coeff) = V r q F.y B.a ∧
    bend n B Y = addH (K r F.y) B
      (C r F.y B.a B.b (q*F.a*F.a) (q*F.a*F.b) (q*F.b*F.b)) := by
  simp only [tt_eq,dd_eq,tAxis,rAxis,prod,detN,bend,N,K,V,X,addH,C,
    Coeff.mk.injEq,Curv.mk.injEq,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> repeat' first | constructor | ring

end

def rem (l r q a u v w₁ w₂ w₃ : ℝ) :=
  let c := C r a u v w₁ w₂ w₃
  P l r q a v * c.rr + M l r q a u v * c.rq + Q l r q a u * c.qq -
    Z l r q a u v

def form (l r q a : ℝ) (B : Jet) :=
  K r a * (P l r q a B.b * B.c + M l r q a B.a B.b * B.d + Q l r q a B.a * B.e)

theorem signed (l r q : ℝ) (F : Jet) :
    let B := tt q F
    let Y := dd r q F
    (-graph l r B Y) =
      form l r q F.y B + rem l r q F.y B.a B.b (q*F.a*F.a) (q*F.a*F.b) (q*F.b*F.b) ∧
    square l r B Y = L l r q F.y B.a B.b := by
  dsimp only
  obtain ⟨hn,hx,hv,hc⟩ := frame r q F
  constructor
  · rw [graph,hn,hx,contract,hv,hc,show (X r q F.y).1 = r from rfl,
      cofactor_r,cofactor_m,cofactor_q]
    dsimp only [addH,form,rem,Z]
    ring
  · rw [square,hn,hx]
    exact length_eq ..

end Submission.Lib.CliffordSignedSystem

open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (Jet jet dr dt)
open Submission.Lib.CliffordDrivenTriangle
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordNewton (tt dd jet_T jet_D)
open scoped ContDiff
namespace Submission.Lib.CliffordSignedSystem

def weighted (i j : Pair) (A : Shape) (p : Pair) :=
  p.2 * fderiv ℝ A p i * fderiv ℝ A p j

def lower (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (p : Pair) :=
  let r := p.1
  let q := p.2
  let u := dr (T A) p
  let v := dt (T A) p
  rem l r q (A p) u v (weighted (1,0) (1,0) A p)
    (weighted (1,0) (0,1) A p) (weighted (0,1) (0,1) A p) +
    t * (f (r,T A p) * (√(L l r q (A p) u v))^3)

def applyForm (l : ℝ) (A B : Shape) (p : Pair) :=
  let j := jet B p
  let r := p.1
  let q := p.2
  let u := dr (T A) p
  let v := dt (T A) p
  K r (A p) * (P l r q (A p) v * j.c + M l r q (A p) u v * j.d + Q l r q (A p) u * j.e)

def residual (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (p : Pair) :=
  applyForm l A (T A) p + lower l f t A p

variable {A f U : Shape} {l t d : ℝ} {k : ℕ} {p : Pair}

theorem identity (ha : ContDiff ℝ ∞ A) (l : ℝ) (f : Shape) (t : ℝ) (p : Pair) :
    residual l f t A p = opJ l f p.1 (state t A p) := by
  let B := jet (T A) p
  let F := jet A p
  change form l p.1 p.2 F.y B +
    (rem l p.1 p.2 F.y B.a B.b (p.2*F.a*F.a) (p.2*F.a*F.b) (p.2*F.b*F.b) +
    t * (f (p.1,B.y) * (√(L l p.1 p.2 F.y B.a B.b))^3)) =
    -Submission.Lib.CliffordStripModel.graph l p.1 B (jet (D A) p) +
      t * source l f p.1 B (jet (D A) p)
  obtain ⟨hg,hl⟩ := signed l p.1 p.2 F
  rw [show B = tt p.2 F from jet_T ha p,jet_D ha,hg,source,hl,add_assoc]

theorem equation (ha : ContDiff ℝ ∞ A) (he : Solves k f t A) (hp : p ∈ domain) :
    applyForm (scale k) A (T A) p + lower (scale k) f t A p = 0 := by
  change residual _ _ _ _ _ = _
  rw [identity ha,opJ_eq ha hp,he _ hp,mul_zero]

theorem stationary (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (he : Solves k f t A)
    (hu : Linearized k f t A U d) (hp : p ∈ domain) (hpos : 0 < speedSq (scale k) A p) :
    HasDerivAt (fun s : ℝ => residual (scale k) f (t+s*d) (A+s • U) p) 0 0 := by
  have hd := state_deriv ha hu.1.1 p t d
  have hc := ((opJ_smooth hf ha hp hpos t).differentiableAt (by simp)).hasFDerivAt
  rw [show state t A p = state (t+0*d) (A+(0:ℝ) • U) p by simp] at hc
  have H := hc.comp_hasDerivAt 0 hd
  rw [zero_mul,add_zero,zero_smul,add_zero] at H
  conv => arg 2; rw [← driven hf ha he hu hp hpos]
  exact H.congr_of_eventuallyEq (.of_forall fun s =>
    identity (ha.add (hu.1.1.const_smul s)) _ _ _ _)

end Submission.Lib.CliffordSignedSystem

namespace Submission.Lib.CliffordSignedSystem

theorem matrix_eq {A : Shape} (ha : ContDiff ℝ ∞ A) (l : ℝ) (B : Shape) (p : Pair) :
    applyForm l A B p = matrix l A p (jet B p).c (jet B p).d (jet B p).e := by
  have h := jet_T ha p
  have hu : dr (T A) p = p.2 * dr A p := by
    simpa [tt_eq,Submission.Lib.CliffordTriangle.Cylinder.prod,
      Submission.Lib.CliffordTriangle.Cylinder.tAxis,jet] using congrArg Jet.a h
  have hv : 2 * dt (T A) p - A p = ang p.2 (A p) (dt A p) := by
    have he := congrArg Jet.b h
    simp [tt_eq,Submission.Lib.CliffordTriangle.Cylinder.prod,
      Submission.Lib.CliffordTriangle.Cylinder.tAxis,jet] at he
    rw [he,ang]
    ring
  have he : 1 + (bias l p.1 + A p ^ 2 * weight l p.1)*p.1 = K p.1 (A p) * weight l p.1 := by
    delta bias weight K
    ring
  simp only [applyForm,P,M,Q,matrix,principal,hv,hu,rad]
  linear_combination -(4*K p.1 (A p)*gap p.2 (A p)*(p.1*(jet B p).c+p.2*(jet B p).d))*he

end Submission.Lib.CliffordSignedSystem
