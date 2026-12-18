-- Adapted from LOT o022, x0063 commit 96ecac0, Clifford__angularGaussian/Frame.lean
import Submission.Obl.Clifford__triangleSliceInner.Join
import Submission.Obl.Clifford__triangleSliceInner.Barrier

/-! # Polynomial witnesses for the angular inequalities

Each component is quartic in the local radial variable X and a polynomial
in Z = 2z²−1. The three components p,q,d carry one more factor 1−z².
The endpoint at z=1 is checked as a two by two quadratic form. -/

open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__triangleSliceInner.Road
open Submission.Obl.Clifford__triangleSliceInner.Road.Poly

structure Grid where
  u : Coeff
  v : Coeff
  w : Coeff
  x : Coeff
  y : Coeff

def Grid.val (f : Grid) (X Z : ℝ) : ℝ :=
  eval Z f.u + X*(eval Z f.v + X*(eval Z f.w + X*(eval Z f.x + X*eval Z f.y)))

def axis (c : Cell) (r : ℝ) := 2*(r-c.a)/(c.b-c.a)-1

def Grid.atZ (f : Grid) (X z : ℝ) := f.val X (2*z^2-1) / 100000000

structure Frame where
  P : Grid
  Q : Grid
  C : Grid
  D : Grid
  E : Grid
  J : Grid

def Frame.field (F : Frame) (X : ℝ) : Barrier.Field :=
  ⟨fun z => (1-z^2)*F.P.atZ X z, fun z => (1-z^2)*F.Q.atZ X z, F.C.atZ X,
    fun z => (1-z^2)*F.D.atZ X z, F.E.atZ X, F.J.atZ X⟩

theorem Grid.smooth (f : Grid) (X : ℝ) : Differentiable ℝ (f.atZ X) := by
  have he (a : Coeff) : Differentiable ℝ (fun z : ℝ => eval z a) :=
    fun z => (eval_diff z a).differentiableAt
  have hz (a : Coeff) : Differentiable ℝ (fun z : ℝ => eval (2*z^2-1) a) :=
    (he a).comp (show Differentiable ℝ (fun z : ℝ => 2*z^2-1) by fun_prop)
  unfold atZ val
  exact ((hz _).add ((differentiable_const X).mul ((hz _).add
    ((differentiable_const X).mul ((hz _).add ((differentiable_const X).mul ((hz _).add
    ((differentiable_const X).mul (hz _))))))))).div_const _

theorem Frame.good (f : Frame) (X : ℝ) : Barrier.Good (f.field X) := by
  have ha {g : ℝ → ℝ} (h : Differentiable ℝ g) : Barrier.Regular g :=
    ⟨h.continuous.continuousOn,fun _ _ => h _⟩
  have hb (f : Grid) : Barrier.Regular (fun z => (1-z^2)*f.atZ X z) :=
    ha (Differentiable.mul (show Differentiable ℝ (fun z : ℝ => 1-z^2) by fun_prop) (f.smooth X))
  exact ⟨hb _,hb _,ha (f.C.smooth X),hb _,ha (f.E.smooth X),ha (f.J.smooth X),
    by simp [field],by simp [field],by simp [field]⟩

def Grid.edge (f : Grid) : Coeff :=
  plus (scale f.u.sum [1,4,6,4,1]) (plus (scale f.v.sum [-1,-2,0,2,1])
    (plus (scale f.w.sum [1,0,-2,0,1]) (plus (scale f.x.sum [-1,2,0,-2,1])
      (scale f.y.sum [1,-4,6,-4,1]))))

theorem eval_one (p : Coeff) : eval 1 p = (p.sum : ℝ) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval,ih]

theorem Grid.edge_eq (f : Grid) {t : ℝ} (ht : 0 ≤ t) :
    eval t f.edge = (1+t)^4 * f.val ((t-1)/(1+t)) 1 := by
  simp only [edge,eval_plus,eval_scale,val,eval_one,eval]
  push_cast
  field_simp
  ring

def adjust (g : Grid) (q : Cubic) (s : ℤ) : Coeff :=
  plus g.edge (scale s (times [1,1] q.enc))

theorem adjust_eq (g : Grid) (q : Cubic) (s : ℤ) {c : Cell} {r : ℝ} (hr : r ∈ Ico c.a c.b) :
    eval (c.tau r) (adjust g q s) =
      (100000000*(1+c.tau r)^4) * (g.atZ (axis c r) 1 + s*c.read q r) := by
  have ht : 0 ≤ c.tau r := div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2.le)
  have hw := sub_pos.mpr (hr.1.trans_lt hr.2)
  have hy := sub_pos.mpr hr.2
  have he : axis c r = (c.tau r-1)/(1+c.tau r) := by
    rw [axis,eq_div_iff (by positivity)]
    unfold Cell.tau
    field_simp
    ring
  rw [adjust,eval_plus,Grid.edge_eq _ ht,eval_scale,eval_times,Grid.atZ,he,Cell.read_eq hr.2]
  have h : eval (c.tau r) [1,1] = 1+c.tau r := by simp [eval]
  rw [h,show 2*(1:ℝ)^2-1 = 1 by norm_num]
  field_simp

def Frame.check (f : Frame) (c : Cell) : Bool :=
  let u := adjust f.C c.W (-1)
  let v := adjust f.E c.G (-1)
  let w := adjust f.J c.J 1
  decide (0 < u.headD 0) && nonneg u && nonneg (plus (times u w) (scale (-1) (times v v)))

theorem pos_of_head {u : Coeff} (hu : 0 < u.headD 0) (hn : nonneg u) {t : ℝ} (ht : 0 ≤ t) :
    0 < eval t u := by
  cases u with
  | nil => simp at hu
  | cons a u =>
    simp only [List.headD_cons] at hu
    simp only [nonneg,List.all_cons,Bool.and_eq_true] at hn
    rw [eval]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hu) (mul_nonneg ht (eval_nonneg hn.2 ht))

private theorem quadratic {u v w k : ℝ} (hk : 0 < k) (hu : 0 < k*u)
    (he : 0 ≤ k*u*(k*w) + (-1:ℝ)*(k*v*(k*v))) (x y : ℝ) :
    0 ≤ u*x^2+2*v*x*y+w*y^2 := by
  have hh := add_nonneg (sq_nonneg ((k*u)*x+(k*v)*y)) (mul_nonneg he (sq_nonneg y))
  apply nonneg_of_mul_nonneg_left _ (mul_pos hu hk)
  linarith only [hh]

theorem Frame.bound {f : Frame} {c : Cell} (hf : f.check c) {r : ℝ}
    (hr : r ∈ Ico c.a c.b) (m t : ℝ) :
    let B := f.field (axis c r)
    c.read c.W r*m^2 + 2*c.read c.G r*m*t - c.read c.J r*t^2 ≤
      B.c 1*m^2 + 2*B.e 1*m*t + B.j 1*t^2 := by
  have ht : 0 ≤ c.tau r := div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2.le)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hf
  have h1 := pos_of_head hf.1.1 hf.1.2 ht
  have h2 := eval_nonneg hf.2 ht
  rw [adjust_eq _ _ _ hr] at h1
  rw [eval_plus,eval_scale,eval_times,eval_times,adjust_eq _ _ _ hr,adjust_eq _ _ _ hr,
    adjust_eq _ _ _ hr] at h2
  norm_num only [Int.cast_neg,Int.cast_one] at h1 h2
  have h3 := quadratic (by positivity) h1 h2 m t
  dsimp only [field]
  linarith only [h3]

theorem Frame.target {f : Frame} {c : Cell} {A : Function2} (ha : Triangle.Data A)
    (hw : Window A) (hf : f.check c) {r : ℝ} (hr : r ∈ Ico c.a c.b)
    (hu : r ∈ Icc (0:ℝ) 1) (hdom : ∀ z ∈ Ioo (0:ℝ) 1,
      Barrier.Dominates (f.field (axis c r)) r z (base A (r,z))) : Target A c r := by
  intro v n t hv hn
  have hi := Barrier.comparison ha hw hu (f.good _) hdom hv hn t
  have he : Barrier.flux (f.field (axis c r)) r t v 1 =
      (f.field (axis c r)).c 1*(moment r v)^2 +
      2*(f.field (axis c r)).e 1*moment r v*t + (f.field (axis c r)).j 1*t^2 := by
    have h := f.good (axis c r)
    rw [Barrier.flux,Barrier.part,Barrier.running_one,h.p1,h.q1,h.d1]
    ring
  rw [he] at hi
  have hh := f.bound hf hr (moment r v) t
  exact ⟨hh.trans hi.1,fun h => hi.2 (h.trans hh)⟩

end Submission.Obl.Clifford__triangleSliceInner.Road
