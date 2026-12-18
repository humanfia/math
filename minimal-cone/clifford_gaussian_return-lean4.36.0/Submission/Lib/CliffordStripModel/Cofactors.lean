import Submission.Lib.CliffordSupport
import Submission.Lib.CliffordTriangle.Equation

/-! # Eliminating the parameter covector from the triangle equation

The contraction of the second derivatives only depends on the
cross products of the conormal with the two coordinate covectors.
-/

open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (Jet)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripModel

def cross (n p : Coeff) : Coeff :=
  ⟨n.t*p.Q-n.Q*p.t,n.Q*p.r-n.r*p.Q,n.r*p.t-n.t*p.r⟩

def radialForm (n : Coeff) : Coeff := ⟨0,-n.Q,n.t⟩

def adj (b : ℝ) (x : Triple) (u v : Coeff) : ℝ :=
  let r := x.1
  let t := x.2.1
  let q := x.2.2
  let e := r-t^2
  let w := 1+b*r
  4*(e+b*(e*t^2+q^2))*u.r*v.r -
    8*t*w*e*(u.r*v.t+u.t*v.r) - 4*q*w*(u.r*v.Q+u.Q*v.r) +
    16*w*(r*e-q^2)*u.t*v.t + 8*t*q*w*(u.t*v.Q+u.Q*v.t) + 4*w*e*u.Q*v.Q

def zeroth (l : ℝ) (x : Triple) (n : Coeff) : ℝ :=
  let v := n.shift (bias l x.1*n.ax x)
  action l x.1 (n.pair n x) (n.ax x) (10*n.r)
    (n.r*(2*x.1)+n.Q*(2*x.2.2)) (n.r*(2*v.pair v x)+n.Q*(2*v.diff x))

def contract (l : ℝ) (x : Triple) (n u v : Coeff) (B : Curv) : ℝ :=
  let g := adj (bias l x.1) x
  zeroth l x n - (g u u * B.rr - g u v * B.rq + g v v * B.qq)

set_option maxHeartbeats 2000000 in
theorem contract_eq (l : ℝ) (x : Triple) (n p : Coeff) (B : Curv) :
    op l x n p B = contract l x n (radialForm n) (cross n p) B := by
  simp only [op,lap,alongX,alongV,action,Curv.val,contract,zeroth,adj,radialForm,cross,
    Coeff.shift,Coeff.pair,Coeff.ax,Coeff.diff]
  ring

def scaleN (s : ℝ) (n : Coeff) : Coeff := ⟨s*n.r,s*n.t,s*n.Q⟩

def bend (n : Coeff) (T Q : Jet) : Curv :=
  ⟨n.t*T.c+n.Q*Q.c,n.t*T.d+n.Q*Q.d,n.t*T.e+n.Q*Q.e⟩

def detN (T Q : Jet) : Coeff :=
  ⟨T.b*Q.a-Q.b*T.a,Q.b,-T.b⟩

def graph (l r : ℝ) (T Q : Jet) : ℝ :=
  let n := detN T Q
  contract l (r,T.y,Q.y) n (radialForm n) ⟨1,T.a,Q.a⟩ (bend n T Q)

theorem zeroth_scale (l s : ℝ) (x : Triple) (n : Coeff) :
    zeroth l x (scaleN s n) = s^3*zeroth l x n := by
  simp only [zeroth,scaleN,Coeff.shift,Coeff.pair,Coeff.ax,Coeff.diff,action]
  ring

theorem contract_scale (l s : ℝ) (x : Triple) (n v : Coeff) (T Q : Jet) :
    contract l x (scaleN s n) (radialForm (scaleN s n)) (scaleN s v) (bend (scaleN s n) T Q) =
      s^3 * contract l x n (radialForm n) v (bend n T Q) := by
  simp only [contract,zeroth_scale]
  simp only [adj,scaleN,radialForm,bend]
  ring

theorem graph_eq (l r s : ℝ) (T Q : Jet) (n p : Coeff)
    (hn : detN T Q = scaleN s n) (hp : cross (detN T Q) p = ⟨1,T.a,Q.a⟩) :
    graph l r T Q = s^3 * op l (r,T.y,Q.y) n p (bend n T Q) := by
  have hh : cross (scaleN s n) p = scaleN s (cross n p) := by
    simp only [cross,scaleN,Coeff.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  rw [graph,← hp,hn,hh,contract_scale,contract_eq]

open Submission.Lib.CliffordTriangle.Cylinder

def radialPull (r z : ℝ) (p : Jet) :=
  composite p (rAxis r) ⟨r*z,z,r,0,2,0⟩

set_option maxHeartbeats 4000000 in
theorem graph_pull (l r z : ℝ) (U V : Jet) :
    graph l r (radialPull r z U) (radialPull r z V) = r^3 * graph l r U V := by
  have he : detN (radialPull r z U) (radialPull r z V) = scaleN r (detN U V) := by
    simp only [detN,radialPull,rAxis,composite,lin,scaleN,Coeff.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  simp only [graph,he,contract,zeroth_scale]
  simp only [radialPull,rAxis,composite,lin,quad,scaleN,adj,radialForm,bend,detN]
  ring

def rootJet (a : ℝ) : Jet := ⟨a,1/(2*a),0,-1/(4*a^3),0,0⟩

set_option maxHeartbeats 6000000 in
theorem graph_angular (l a : ℝ) (ha : a ≠ 0) (U V : Jet) :
    graph l (a^2) (prod (rootJet a) U) (prod (ac a) V) =
      a^5 * strip (radial l (a^2)) (driftR l (a^2)) (halfDeriv l (a^2)) (rAxis (a^2)) U V := by
  simp only [graph,detN,rootJet,ac,prod,contract,adj,zeroth,radialForm,bend,action,bias,drift,
    extra,Coeff.pair,Coeff.ax,Coeff.shift,Coeff.diff,strip,radial,driftR,halfDeriv,rAxis,
    lower,pair,lengthSq]
  field_simp
  ring

end Submission.Lib.CliffordStripModel
