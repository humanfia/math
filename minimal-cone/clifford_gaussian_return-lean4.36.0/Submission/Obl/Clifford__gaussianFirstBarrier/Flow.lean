import Submission.Obl.Clifford__gaussianFirstBarrier.Paths
import Submission.Obl.Clifford__gaussianFirstBarrier.Remove

/-! ## Differentiation of the two remaining Hessian terms and the drift -/
open Submission.Lib.CliffordAngular.Angular (Function2)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open scoped Angle.Step

namespace Data
variable (a : Data) {f : Function2} {t : ℝ}

def force₀ (f : Function2) (s : ℝ) :=
  loadAt f 1 (a.r+s) (a.q+s) (line a.p a.z s)
def force₁ (f : Function2) (t s : ℝ) :=
  loadAt f t (a.r+s) (a.q+s) (line a.after a.later s)

def lastX (s : ℝ) := (x a.r a.q+s)*(a.last s).X
def lastB (s : ℝ) := (x a.r a.q+s)*y a.r a.q*(a.last s).B

def second (s : ℝ) :=
  4*a.lastX s*(a.e*a.du+s*(a.e*(a.k*a.du))) +
    8*a.lastB s*(a.e*a.dv+s*(a.e*(a.k*a.dv)))

def drift (s : ℝ) :=
  8*(a.r+s)*(a.last s).D*((a.e*a.cc+s*(a.e*(a.k*a.cc-a.tilt)))/(a.q+s))

theorem before_eq (f : Function2) (s : ℝ) :
    flow f 1 a.r a.q a.p a.z s = (a.first s).S + a.force₀ f s := by
  have he : (line a.p a.z s).c = a.p.c+s*a.z.c := by simp only [line,Grid.c]; ring
  rw [flow,eqn,he]
  rfl

theorem after_eq (f : Function2) (t s : ℝ) :
    flow f t a.r a.q a.after a.later s = (a.last s).S + a.second s + a.drift s + a.force₁ f t s := by
  have h₁ : (line a.after a.later s).c =
      (a.p.c+s*a.z.c)+(a.e*a.cc+s*(a.e*(a.k*a.cc-a.tilt))) := by
    simp only [line,after,later,Grid.c,du,dv,cc]; ring
  have hi : (line a.after a.later s).i = (line a.p a.z s).i+
      (a.e*a.du+s*(a.e*(a.k*a.du))) := by simp only [line,after,later]; ring
  have hj : (line a.after a.later s).j = (line a.p a.z s).j+
      (a.e*a.dv+s*(a.e*(a.k*a.dv))) := by simp only [line,after,later]; ring
  have hh : (line a.after a.later s).h = (line a.p a.z s).h := rfl
  have hx : x (a.r+s) (a.q+s) = x a.r a.q+s := by unfold x; ring
  have hy : y (a.r+s) (a.q+s) = y a.r a.q := by unfold y; ring
  rw [flow,eqn,h₁,hi,hj,hh,add_div]
  dsimp only [last,second,drift,force₁,lastX,lastB,rawTerms,form,quot]
  rw [hx,hy]
  ring

theorem tracksS (hq : a.q ≠ 0) :
    a.result.S.Tracks (fun t => (a.first t).S) (fun t => (a.last t).S) :=
  a.tracks (f := fun {_} => Terms.S) hq (by intros; rfl) (by intros; rfl)

theorem tracksX (hq : a.q ≠ 0) :
    a.result.X.Tracks (fun t => (a.first t).X) (fun t => (a.last t).X) :=
  a.tracks (f := fun {_} => Terms.X) hq (by intros; rfl) (by intros; rfl)

theorem tracksB (hq : a.q ≠ 0) :
    a.result.B.Tracks (fun t => (a.first t).B) (fun t => (a.last t).B) :=
  a.tracks (f := fun {_} => Terms.B) hq (by intros; rfl) (by intros; rfl)

theorem tracksY (hq : a.q ≠ 0) :
    a.result.Y.Tracks (fun t => (a.first t).Y) (fun t => (a.last t).Y) :=
  a.tracks (f := fun {_} => Terms.Y) hq (by intros; rfl) (by intros; rfl)

theorem tracksD (hq : a.q ≠ 0) :
    a.result.D.Tracks (fun t => (a.first t).D) (fun t => (a.last t).D) :=
  a.tracks (f := fun {_} => Terms.D) hq (by intros; rfl) (by intros; rfl)

theorem tracksL (hq : a.q ≠ 0) :
    a.result.L.Tracks (fun t => (a.first t).L) (fun t => (a.last t).L) :=
  a.tracks (f := fun {_} => Terms.L) hq (by intros; rfl) (by intros; rfl)

def g := a.result.Y.slope/a.result.Y.finish

def secondVal :=
  let x := x a.r a.q
  let y := y a.r a.q
  4*x*a.result.X.finish*a.du + 8*x*y*a.result.B.finish*a.dv

def secondCost :=
  let x := x a.r a.q
  let y := y a.r a.q
  let u := a.result.X
  let v := a.result.B
  4*(u.finish+x*(u.slope-a.g*u.finish))*a.du +
    8*y*(v.finish+x*(v.slope-a.g*v.finish))*a.dv

def driftVal := 8*a.r*a.result.D.finish*(a.cc/a.q)
def driftCost :=
  let D := a.result.D
  8*((a.q-a.r)/a.q^2*D.finish*a.cc +
    (D.slope-a.g*D.finish)*a.r/a.q*a.cc-a.r/a.q*D.finish*a.tilt)

def error := a.result.S.cost-a.g*a.result.S.gap+a.secondCost+a.driftCost

theorem second_data (hq : a.q ≠ 0) :
    a.second 0 = a.e*a.secondVal ∧
    HasDerivAt a.second (a.e*(a.secondCost+(a.k+a.g)*a.secondVal)) 0 := by
  have hx := a.tracksX hq
  have hb := a.tracksB hq
  have h := hasDerivAt_id' (0:ℝ)
  constructor
  · simp only [second,lastX,lastB,secondVal,hx.last,hb.last]; ring
  have h₁ := (h.const_add (x a.r a.q)).fun_mul hx.dg
  have h₂ := ((h.const_add (x a.r a.q)).mul_const (y a.r a.q)).fun_mul hb.dg
  have hu := (h.mul_const (a.e*(a.k*a.du))).const_add (a.e*a.du)
  have hv := (h.mul_const (a.e*(a.k*a.dv))).const_add (a.e*a.dv)
  apply (((h₁.const_mul 4).fun_mul hu).fun_add ((h₂.const_mul 8).fun_mul hv)).congr_deriv
  simp only [secondVal,secondCost,hx.last,hb.last,x,y]
  ring

theorem drift_data (hq : a.q ≠ 0) :
    a.drift 0 = a.e*a.driftVal ∧
    HasDerivAt a.drift (a.e*(a.driftCost+(a.k+a.g)*a.driftVal)) 0 := by
  have hd := a.tracksD hq
  have h := hasDerivAt_id' (0:ℝ)
  constructor
  · simp only [drift,driftVal,hd.last]; ring
  have h₁ := ((h.const_add a.r).const_mul 8).fun_mul hd.dg
  have h₂ := ((h.mul_const (a.e*(a.k*a.cc-a.tilt))).const_add (a.e*a.cc)).fun_div
    (h.const_add a.q) (by simpa using hq)
  apply (h₁.fun_mul h₂).congr_deriv
  simp only [driftCost,driftVal,hd.last,zero_mul,add_zero]
  field_simp
  ring

end Data
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
