import Submission.Obl.Clifford__gaussianFirstBarrier.Polynomial
import Submission.Obl.Clifford__gaussianFirstBarrier.Curves

/-! ## Following the physical coefficients along the two curves -/
open Submission.Lib.CliffordDrivenTriangle (K gap)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Motion Step)
open scoped Angle.Step Angle.Motion

def Factors.map {R S : Type} (p : Factors R) (f : R → S) : Factors S :=
  ⟨f p.r,f p.q,f p.x,f p.y,f p.w,f p.o,f p.a,f p.b,f p.c,f p.G,f p.U,f p.V,
    f p.i,f p.j,f p.h,f p.t⟩

def Terms.map {R S : Type} (p : Terms R) (f : R → S) : Terms S :=
  ⟨f p.K,f p.D,f p.O,f p.X,f p.B,f p.Y,f p.L,f p.S⟩

namespace Data
variable (a : Data)

theorem weight_change :
    HasDerivAt (fun t => (1-(a.r+t))^2) (-2*(1-a.r)) 0 := by
  apply ((((hasDerivAt_id' (0:ℝ)).const_add a.r).const_sub 1).fun_pow 2).congr_deriv
  norm_num

def quot (t : ℝ) := (a.p.c+t*a.z.c)/(a.q+t)

theorem quot_change (hq : a.q ≠ 0) :
    HasDerivAt a.quot ((a.z.c-a.p.c/a.q)/a.q) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  apply (((h.mul_const a.z.c).const_add a.p.c).fun_div (h.const_add a.q)
    (by simpa using hq)).congr_deriv
  simp only [zero_mul,add_zero,one_mul,mul_one]
  field_simp

def curves (hq : a.q ≠ 0) : Factors (Motion a.e a.k) :=
  let r := Motion.ofData a.R
  let q := Motion.ofData a.T
  let h := Motion.ofData a.A
  let u := Motion.ofData a.U
  let v := Motion.ofData a.V
  ⟨r,q,.ofData a.entries.x,.constant (y a.r a.q),
   Spoke.pair a.e a.k _ ((1-a.r)^2) _ (by simp) a.weight_change,.ofData a.entries.o,
   h,.ofData a.entries.b,.ofData a.entries.c,
   1-(q*q)*(h*h*h*h),h+2*q*u,h-2*q*v,.ofData a.entries.i,.ofData a.entries.j,.ofData a.entries.h,
   Spoke.pair a.e a.k _ (a.p.c/a.q) _ (by simp [quot]) (a.quot_change hq)⟩

set_option maxHeartbeats 300000 in
theorem motion_data {e k : ℝ} (p : Factors (Motion e k)) :
    (terms p).map Motion.data = terms (p.map Motion.data) := by
  have ha (u v : Motion e k) : (u+v).data = u.data + v.data := rfl
  have hs (u v : Motion e k) : (u-v).data = u.data - v.data := rfl
  have hn (u : Motion e k) : (-u).data = -u.data := rfl
  have hm (u v : Motion e k) : (u*v).data = u.data * v.data := rfl
  have h1 : (1 : Motion e k).data = 1 := rfl
  have h2 : (2 : Motion e k).data = 2 := rfl
  have h4 : (4 : Motion e k).data = 4 := rfl
  have h5 : (5 : Motion e k).data = 5 := rfl
  have h8 : (8 : Motion e k).data = 8 := rfl
  have h10 : (10 : Motion e k).data = 10 := rfl
  simp only [Terms.map,Factors.map,terms,ha,hs,hn,hm,h1,h2,h4,h5,h8,h10]

theorem curves_data (hq : a.q ≠ 0) :
    (terms (a.curves hq)).map Motion.data = a.result := by
  rw [motion_data,show (a.curves hq).map Motion.data = a.entries from rfl]
  rfl

theorem start (hq : a.q ≠ 0) (t : ℝ) :
    (a.curves hq).map (fun m => m.left t) =
      rawFactors (a.r+t) (a.q+t) (line a.p a.z t) (line a.p a.z t) (a.quot t) := by
  change Factors.mk (a.r+t*1) (a.q+t*1) (x a.r a.q+t*1) (y a.r a.q)
    ((1-(a.r+t))^2) (a.r-2+t*1) (a.p.a+t*a.z.a)
    (a.p.b+t*a.z.b) (a.p.c+t*a.z.c)
    (1-(a.q+t*1)*(a.q+t*1)*((a.p.a+t*a.z.a)*(a.p.a+t*a.z.a)*
      (a.p.a+t*a.z.a)*(a.p.a+t*a.z.a)))
    (a.p.a+t*a.z.a+2*(a.q+t*1)*(a.p.u+t*a.z.u))
    (a.p.a+t*a.z.a-2*(a.q+t*1)*(a.p.v+t*a.z.v))
    (a.p.i+t*a.z.i) (a.p.j+t*a.z.j) (a.p.h+t*a.z.h) (a.quot t) = _
  simp only [rawFactors,line,Grid.b,Grid.c,x,y,gap,up,down,Factors.mk.injEq]
  repeat' first | constructor | ring1

theorem finish (hq : a.q ≠ 0) (t : ℝ) :
    (a.curves hq).map (fun m => m.right t) =
      rawFactors (a.r+t) (a.q+t) (line a.after a.later t) (line a.p a.z t) (a.quot t) := by
  let r := a.R.finish+t*a.R.slope
  let q := a.T.finish+t*a.T.slope
  let A := a.A.finish+t*a.A.slope
  let U := a.U.finish+t*a.U.slope
  let V := a.V.finish+t*a.V.slope
  let read := fun z : Step a.e a.k => z.finish+t*z.slope
  change Factors.mk r q (read a.entries.x) (y a.r a.q) ((1-(a.r+t))^2)
    (read a.entries.o) A (read a.entries.b) (read a.entries.c)
    (1-(q*q)*(A*A*A*A)) (A+2*q*U) (A-2*q*V)
    (read a.entries.i) (read a.entries.j) (read a.entries.h) (a.quot t) = _
  have ha : A = (line a.after a.later t).a := by
    simp only [A,Data.A,Step.finish,Step.slope,line,after,later]; ring
  have hu : U = (line a.after a.later t).u := by
    simp only [U,Data.U,Step.finish,Step.slope,line,after,later,du]; ring
  have hv : V = (line a.after a.later t).v := by
    simp only [V,Data.V,Step.finish,Step.slope,line,after,later,dv]; ring
  have hr : r = a.r+t := by simp [r,Data.R,Step.finish,Step.slope]
  have ht : q = a.q+t := by simp [q,Data.T,Step.finish,Step.slope]
  rw [ha,hu,hv,hr,ht]
  simp only [rawFactors,gap,up,down,Factors.mk.injEq,pow_succ,pow_zero]
  simp only [x,y,entries,Step.finish,Step.slope,read,Grid.b,Grid.c,after,later,
    cb,cc,du,dv,line]
  repeat' first | constructor | ring1

def first (t : ℝ) :=
  rawTerms (a.r+t) (a.q+t) (line a.p a.z t) (line a.p a.z t) (a.quot t)
def last (t : ℝ) :=
  rawTerms (a.r+t) (a.q+t) (line a.after a.later t) (line a.p a.z t) (a.quot t)

theorem first_eq (hq : a.q ≠ 0) (t : ℝ) :
    (terms (a.curves hq)).map (fun m => m.left t) = a.first t := by
  change terms ((a.curves hq).map (fun m => m.left t)) = _
  rw [a.start hq,exact_terms]
  rfl

theorem last_eq (hq : a.q ≠ 0) (t : ℝ) :
    (terms (a.curves hq)).map (fun m => m.right t) = a.last t := by
  change terms ((a.curves hq).map (fun m => m.right t)) = _
  rw [a.finish hq,exact_terms]
  rfl

theorem tracks (hq : a.q ≠ 0) {f : ∀ {R : Type}, Terms R → R}
    (hz : ∀ (m : Terms (Motion a.e a.k)) (g : Motion a.e a.k → ℝ),
       f (m.map g) = g (f m))
    (hd : ∀ m : Terms (Motion a.e a.k), f (m.map Motion.data) = (f m).data) :
    (f a.result).Tracks (fun t => f (a.first t)) (fun t => f (a.last t)) := by
  simp_rw [← a.first_eq hq,← a.last_eq hq,← a.curves_data hq,hz,hd]
  exact (f (terms (a.curves hq))).sound

end Data
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
