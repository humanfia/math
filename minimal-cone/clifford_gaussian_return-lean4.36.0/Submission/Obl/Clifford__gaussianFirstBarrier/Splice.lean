import Submission.Lib.CliffordStripVariation
import Submission.Obl.Clifford__gaussianFirstBarrier.Score
import Submission.Obl.Clifford__gaussianFirstBarrier.Verify

/-! ## Apply paired differentiation to the two strip operators -/
open Submission.Lib.CliffordAngular.Angular (Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial driftR halfDeriv)
open Submission.Lib.CliffordTriangle.Triangle (op)
open Submission.Lib.CliffordStripVariation (line)
open Submission.Lib.CliffordStripPrincipal (h M P)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open scoped Step Motion

def C (z : ℝ) (p : Jet) := h p * M 0 z p

def raw (B D H z : ℝ) (p : Jet) := parts B D H z p.y p.a p.b p.c p.d p.e

theorem split (r z : ℝ) (p : Jet) :
    let o := raw (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z p
    o.C = C z p ∧ op 0 r z p = z * o.S + o.T := by
  dsimp only
  constructor
  · simp only [raw,parts,C,h,Submission.Lib.CliffordStripPrincipal.area_split,
      Submission.Lib.CliffordStripPrincipal.P,Submission.Lib.CliffordStripPrincipal.J]
    ring
  · rw [Drive.Outer.equation r z 0 p]
    simp only [Drive.Outer.scaled,Arithmetic.poly,raw,parts,Drive.Outer.coef,h,P,
      Submission.Obl.Clifford__trialGrowth.Leading.speed,
      Submission.Obl.Clifford__trialGrowth.Leading.h]
    ring

namespace Inputs

variable (x : Inputs ℝ)

def before : Jet := ⟨x.b,x.a,x.v,x.c,x.d,x.e⟩
def initial : Jet := ⟨x.v,x.az,x.e,x.cz,x.dz,x.ez⟩
def after : Jet := ⟨x.b+x.σ*x.w,x.a+x.σ*x.α,x.v+x.σ*x.β,x.c,
  x.d+x.σ*(2*x.k*x.α),x.e+x.σ*(x.k*x.β)⟩
def later : Jet := ⟨x.v+x.σ*(x.w'+x.k*x.w),x.az+x.σ*(x.k*x.α),x.e+x.σ*(x.k*x.β),
  x.cz,x.dz+x.σ*(x.k*(2*x.k*x.α)),x.ez+x.σ*(x.k*(x.k*x.β))⟩

def left (t : ℝ) := raw x.B x.D x.H (x.z+t) (line x.before x.initial t)
def right (t : ℝ) := raw x.B x.D x.H (x.z+t) (line x.after x.later t)

def motions : Parts (Motion x.σ x.k) :=
  parts (.constant x.B) (.constant x.D) (.constant x.H)
    ⟨⟨x.z,0,1,0⟩,fun t => x.z+t,fun t => x.z+t,by
      refine ⟨by simp,by simp [Step.finish],(hasDerivAt_id' _).const_add _,?_⟩
      simpa [Step.slope] using ((hasDerivAt_id' (0:ℝ)).const_add x.z)⟩
    (.ofData ⟨x.b,x.w,x.v,x.w'⟩) (.ofData ⟨x.a,x.α,x.az,0⟩)
    (.ofData ⟨x.v,x.β,x.e,0⟩) (.ofData ⟨x.c,0,x.cz,0⟩)
    (.ofData ⟨x.d,2*x.k*x.α,x.dz,0⟩) (.ofData ⟨x.e,x.k*x.β,x.ez,0⟩)

theorem left_motion (t : ℝ) : x.left t =
    ⟨x.motions.C.left t,x.motions.S.left t,x.motions.T.left t,
    x.motions.h.left t,x.motions.g.left t,x.motions.l.left t⟩ := by rfl

theorem right_motion (t : ℝ) : x.right t =
    ⟨x.motions.C.right t,x.motions.S.right t,x.motions.T.right t,
    x.motions.h.right t,x.motions.g.right t,x.motions.l.right t⟩ := by
  let atStep := fun p : Step x.σ x.k => p.finish+t*p.slope
  have h : line x.after x.later t =
      ⟨atStep ⟨x.b,x.w,x.v,x.w'⟩,atStep ⟨x.a,x.α,x.az,0⟩,atStep ⟨x.v,x.β,x.e,0⟩,
       atStep ⟨x.c,0,x.cz,0⟩,atStep ⟨x.d,2*x.k*x.α,x.dz,0⟩,atStep ⟨x.e,x.k*x.β,x.ez,0⟩⟩ := by
    simp [atStep,Step.finish,Step.slope,line,later,after]
  rw [right,h]
  rfl

set_option maxHeartbeats 1600000 in
theorem paths :
    (samples x).C.Tracks (fun t => (x.left t).C) (fun t => (x.right t).C) ∧
    (samples x).S.Tracks (fun t => (x.left t).S) (fun t => (x.right t).S) ∧
    (samples x).T.Tracks (fun t => (x.left t).T) (fun t => (x.right t).T) := by
  simp only [x.left_motion,x.right_motion]
  exact ⟨x.motions.C.sound,x.motions.S.sound,x.motions.T.sound⟩

end Inputs
end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
