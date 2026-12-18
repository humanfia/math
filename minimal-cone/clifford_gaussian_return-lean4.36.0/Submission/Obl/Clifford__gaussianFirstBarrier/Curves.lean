import Submission.Obl.Clifford__gaussianFirstBarrier.Shift
import Submission.Obl.Clifford__gaussianFirstBarrier.Limit

/-! ## Simultaneous radial differentiation on the initial and adjusted jets -/
open Set
open Submission.Lib.CliffordAngular.Angular (Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial driftR halfDeriv)
open Submission.Lib.CliffordTriangle.Triangle (op)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (Step Motion parts raw C)
open scoped Angle.Step Angle.Motion

def slopeD (r : ℝ) := 12-44*r+24*r^2
def slopeH (r : ℝ) := 4-24*r+24*r^2

structure Frame (x : Input ℝ) : Prop where
  gap : x.ξ = 1-x.R₀
  drift : x.D = driftR 0 x.R₀
  half : x.H = halfDeriv 0 x.R₀
  drift' : x.D' = slopeD x.R₀
  half' : x.H' = slopeH x.R₀
  sign : x.σ^2 = 1
  mixed : x.u = x.z*x.wr

variable {x : Input ℝ}

theorem Frame.radial_eq (h : Frame x) : x.B = radial 0 x.R₀ := by
  rw [Input.B,h.gap,radial]
  ring

theorem Frame.changes (h : Frame x) :
    HasDerivAt (fun t => radial 0 (x.R₀+t)) x.B' 0 ∧
    HasDerivAt (fun t => driftR 0 (x.R₀+t)) x.D' 0 ∧
    HasDerivAt (fun t => halfDeriv 0 (x.R₀+t)) x.H' 0 := by
  have a := (hasDerivAt_id' (0:ℝ)).const_add x.R₀
  have b := a.const_sub 1
  have c := a.fun_pow 2
  simp only [Input.B',h.gap,h.drift',h.half',radial,driftR,halfDeriv,
    zero_mul,add_zero,sub_zero,mul_one]
  refine ⟨((((c.const_mul 4).fun_mul b).fun_mul b)).congr_deriv ?_,
    (((((a.const_mul 8).fun_mul b).fun_mul b).fun_add
      ((a.const_mul 4).fun_mul b)).fun_sub (c.const_mul 2)).congr_deriv ?_,
    (((((a.const_mul 4).fun_mul b).fun_mul b).fun_sub
      ((c.const_mul 2).fun_mul b)).fun_sub ((c.const_mul 2).fun_mul b)).congr_deriv ?_⟩
  all_goals norm_num [slopeD,slopeH]; ring

def pair (σ k : ℝ) (f : ℝ → ℝ) (v d : ℝ) (e : f 0 = v) (h : HasDerivAt f d 0) : Motion σ k :=
  ⟨⟨v,0,d,0⟩,f,f,⟨e,by simpa [Step.finish] using e,h,by simpa [Step.slope] using h⟩⟩

namespace Input
variable (x : Input ℝ)

def before : Jet := ⟨x.b,x.a,x.z*x.w,x.c,2*x.u,x.e⟩
def initial : Jet := ⟨x.a,x.c,x.u,x.cr,x.dr,x.er⟩
def after : Jet := ⟨x.b+x.σ*x.y,x.a+x.σ*x.α,x.z*x.w+x.σ*x.β,
  x.c+x.σ*(x.k*x.α+x.δ),2*x.u+x.σ*(2*(x.k*x.β + -x.τ)),x.e⟩
def later : Jet := ⟨x.a+x.σ*(x.y'+x.k*x.y),x.c+x.σ*(x.δ+x.k*x.α),x.u+x.σ*(-x.τ+x.k*x.β),
  x.cr+x.σ*(x.k*(x.k*x.α+x.δ)),x.dr+x.σ*(x.k*(2*(x.k*x.β + -x.τ))),x.er⟩

def S (z r : ℝ) (p : Jet) := (raw (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z p).S

def motions (h : Frame x) : Packet (Motion x.σ x.k) :=
  let B := pair x.σ x.k (fun t => radial 0 (x.R₀+t)) x.B x.B'
    (by rw [add_zero,h.radial_eq]) h.changes.1
  let z : Motion x.σ x.k := .constant x.z
  let a : Motion x.σ x.k := .ofData ⟨x.a,x.α,x.c,x.δ⟩
  let o := parts B
    (pair _ _ (fun t => driftR 0 (x.R₀+t)) x.D x.D' (by rw [add_zero,h.drift]) h.changes.2.1)
    (pair _ _ (fun t => halfDeriv 0 (x.R₀+t)) x.H x.H' (by rw [add_zero,h.half]) h.changes.2.2)
    z (.ofData ⟨x.b,x.y,x.a,x.y'⟩) a (.ofData ⟨x.z*x.w,x.β,x.u,-x.τ⟩)
    (.ofData ⟨x.c,x.k*x.α+x.δ,x.cr,0⟩)
    (.ofData ⟨2*x.u,2*(x.k*x.β + -x.τ),x.dr,0⟩) (.ofData ⟨x.e,0,x.er,0⟩)
  ⟨4*o.h*(o.g+B*(z*z)*o.h*a*a),o.S,o.C,o.h,o.g,o.l⟩

def coeff (z r : ℝ) (p : Jet) :=
  let o := raw (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z p
  4*o.h*(o.g+radial 0 r*(z*z)*o.h*p.a*p.a)

theorem coeff_eq (z r : ℝ) (p : Jet) : coeff z r p = Y (radial 0 r) z p := by
  simp only [coeff,raw,parts,Y,P,Submission.Lib.CliffordStripPrincipal.h]
  ring

theorem left_motion (h : Frame x) (t : ℝ) :
    let j := line x.before x.initial t
    S x.z (x.R₀+t) j = (x.motions h).S.left t ∧
    coeff x.z (x.R₀+t) j = (x.motions h).Y.left t ∧
    (raw (radial 0 (x.R₀+t)) (driftR 0 (x.R₀+t)) (halfDeriv 0 (x.R₀+t)) x.z j).C =
      (x.motions h).C.left t := by
  exact ⟨rfl,rfl,rfl⟩

theorem right_motion (h : Frame x) (t : ℝ) :
    let j := line x.after x.later t
    S x.z (x.R₀+t) j = (x.motions h).S.right t ∧
    coeff x.z (x.R₀+t) j = (x.motions h).Y.right t ∧
    (raw (radial 0 (x.R₀+t)) (driftR 0 (x.R₀+t)) (halfDeriv 0 (x.R₀+t)) x.z j).C =
      (x.motions h).C.right t := by
  let a := fun p : Step x.σ x.k => p.finish+t*p.slope
  have he : line x.after x.later t =
      ⟨a ⟨x.b,x.y,x.a,x.y'⟩,a ⟨x.a,x.α,x.c,x.δ⟩,a ⟨x.z*x.w,x.β,x.u,-x.τ⟩,
       a ⟨x.c,x.k*x.α+x.δ,x.cr,0⟩,a ⟨2*x.u,2*(x.k*x.β + -x.τ),x.dr,0⟩,a ⟨x.e,0,x.er,0⟩⟩ := by
    simp [a,Step.finish,Step.slope,line,later,after]
  rw [he]
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 2000000 in
theorem paths (h : Frame x) :
    (sample x).S.Tracks (fun t => S x.z (x.R₀+t) (line x.before x.initial t))
      (fun t => S x.z (x.R₀+t) (line x.after x.later t)) ∧
    (sample x).Y.Tracks (fun t => Y (radial 0 (x.R₀+t)) x.z (line x.before x.initial t))
      (fun t => Y (radial 0 (x.R₀+t)) x.z (line x.after x.later t)) ∧
    (sample x).C.finish = C x.z x.after := by
  have hh := x.right_motion h 0
  simp only [add_zero,show line x.after x.later 0 = x.after by simp [line]] at hh
  have he := (x.motions h).C.sound.last
  rw [← hh.2.2,(Angle.split ..).1] at he
  simp only [← coeff_eq,fun t => (x.left_motion h t).1,fun t => (x.right_motion h t).1,
    fun t => (x.left_motion h t).2.1,fun t => (x.right_motion h t).2.1]
  exact ⟨(x.motions h).S.sound,(x.motions h).Y.sound,he.symm⟩

end Input

theorem split (r z : ℝ) (p : Jet) :
    op 0 r z p = z * Input.S z r p - 2*(1-z^2)*Y (radial 0 r) z p*p.b := by
  rw [(Angle.split ..).2]
  simp only [Input.S,raw,parts,Y,P,h]
  ring

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
