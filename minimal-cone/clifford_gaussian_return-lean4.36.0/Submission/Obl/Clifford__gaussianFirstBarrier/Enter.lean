import Submission.Obl.Clifford__gaussianFirstBarrier.Ground

/-! ## Entrywise verification at the two physical jets -/
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open N (dec)
open Row (E)
open scoped Angle.Step N

structure Inputs (z : Row) (a : Data) (c : ℝ) : Prop where
  line : Selected z a.r a.q a.b c
  start : Ground z a.q a.p a.z
  e : E.Has a.e
  k : z.κ.Has a.k
  v : z.v.Has a.v
  d : z.d.Has a.d
  tilt : z.tilt.Has a.tilt

theorem trim_rate {z : Row} {e k : ℝ} {p : Step E z.κ} {v : Step e k}
    (hp : Holds p v) (hr : |v.rate| ≤ 2000+7*z.grad.real) : Holds (z.trim p) v := by
  refine ⟨hp.start,hp.gap,?_,hp.cost⟩
  change |v.rate| ≤ (p.rate.smaller (2000+7*z.grad)).real
  rw [N.real_smaller]
  exact le_min hp.rate (hr.trans ((N.numeral 2000).add ((N.numeral 7).mul z.grad.includes)).upper)

theorem trim_bound {s g v w b : ℝ} (hs : |s| = 1) (hv : |v| ≤ g) (hw : |w| ≤ g)
    (hb : |b| ≤ 1000+2*g) : |v+s*(2*w+2*b)| ≤ 2000+7*g := by
  apply (abs_add_le ..).trans
  rw [abs_mul,hs,one_mul]
  apply (add_le_add hv (abs_add_le ..)).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hw,hb]

namespace Inputs
variable {z : Row} {a : Data} {c : ℝ} (h : Inputs z a c)
include h

theorem A : Holds z.A a.A :=
  ⟨h.start.amp,h.v,h.start.rate,(N.numeral 1).sub (h.k.mul h.v)⟩

theorem T : Holds z.T a.T :=
  ⟨(show |a.q| ≤ a.r from h.line.dom.1).trans h.line.high,N.numeral 0,N.numeral 1,N.numeral 0⟩

omit h in
private theorem tighten_start {B K : N} {e k : ℝ} {p : Step B K} {x : Step e k}
    (hp : Holds p x) (hx : (1:N).Has x.start) :
    Holds ({ p with start := 1 } : Step B K) x :=
  ⟨hx,hp.gap,hp.rate,hp.cost⟩

omit h in
private theorem start_gap {e k : ℝ} (t u : Step e k) :
    (1-(t*t)*(u*u*u*u)).start = Submission.Lib.CliffordDrivenTriangle.gap t.start u.start := by
  have mul (p q : Step e k) : (p*q).start = p.start*q.start := rfl
  have sub (p q : Step e k) : (p-q).start = p.start + -q.start := rfl
  have one : (1 : Step e k).start = 1 := rfl
  simp only [sub,one,mul,Submission.Lib.CliffordDrivenTriangle.gap]
  ring

theorem G : Holds z.G a.G := by
  have hu := h.A.mul h.A h.e h.k
  have hw := (hu.mul h.A h.e h.k).mul h.A h.e h.k
  have hy : Holds (1-(z.T*z.T)*(z.A*z.A*z.A*z.A)) a.G :=
    (Holds.lit 1).sub ((h.T.mul h.T h.e h.k).mul hw h.e h.k)
  refine tighten_start hy ?_
  rw [N.Has,one_real,Data.G,start_gap]
  exact h.start.gap0

theorem U : Holds z.values.U a.high := by
  have hu : Holds z.U a.U := ⟨h.start.grad.u,N.numeral 1,h.start.mixed.u,h.d.sub h.tilt⟩
  apply trim_rate (z := z) (h.A.add (((Holds.lit 2).mul h.T h.e h.k).mul hu h.e h.k))
  change |a.z.a+(2*a.q*a.z.u+(2*1+0*a.q)*a.p.u)| ≤ _
  rw [show 2*a.q*a.z.u+(2*1+0*a.q)*a.p.u = 1*(2*a.p.u+2*(a.q*a.z.u)) by ring]
  exact trim_bound (by norm_num) h.start.rate h.start.grad.u h.start.u

theorem V : Holds z.values.V a.low := by
  have hv : Holds z.V a.V := ⟨h.start.grad.v,h.line.other,h.start.mixed.v,h.d.add h.tilt⟩
  apply trim_rate (z := z) (h.A.sub (((Holds.lit 2).mul h.T h.e h.k).mul hv h.e h.k))
  change |a.z.a+ -(2*a.q*a.z.v+(2*1+0*a.q)*a.p.v)| ≤ _
  rw [show -(2*a.q*a.z.v+(2*1+0*a.q)*a.p.v) = -1*(2*a.p.v+2*(a.q*a.z.v)) by ring]
  exact trim_bound (by norm_num) h.start.rate h.start.grad.v h.start.v

theorem mean : z.mean.Has a.cb ∧ z.mean.Has a.cc := by
  have hh : (dec 5 1).Has 0.5 := by norm_num [N.Has,N.real,dec,N.scale]
  rw [show a.cb = 0.5*(1+a.b) by unfold Data.cb; ring,
      show a.cc = 0.5*(1-a.b) by unfold Data.cc; ring]
  exact ⟨hh.mul ((N.numeral 1).add h.line.other),hh.mul ((N.numeral 1).sub h.line.other)⟩

theorem w : z.w.Has (1-a.r) := by
  have hr := h.line.rle
  have hl := h.line.low
  rw [N.Has,Row.w,N.real_diff (by rw [one_real]; linarith),one_real,abs_of_nonneg (by linarith)]
  linarith

theorem w₂ : z.w₂.real ≤ (1-a.r)^2 := by
  have hu := h.line.cap
  have hb := h.line.high
  have hh : z.w₀.real ≤ 1-a.r := by
    rw [Row.w₀,N.real_diff (by rw [one_real]; linarith),one_real]
    linarith
  rw [sq]
  exact N.floor_le hh hh

theorem offset : (N.diff 2 z.lo).Has (a.r-2) := by
  have hr := h.line.rle
  have hl := h.line.low
  rw [N.Has,N.real_diff (by rw [two_real]; linarith),two_real,abs_of_nonpos (by linarith)]
  linarith

theorem entries : Covers z.values a.entries := by
  obtain ⟨hx,hy,he⟩ := halves h.line.dom
  have hr : z.hi.Has a.r := N.Has.of_nn (by linarith) h.line.high
  have hy' : z.hi.Has (y a.r a.q) :=
    N.Has.of_nn hy (le_trans (by linarith : y a.r a.q ≤ a.r) h.line.high)
  have hw : (z.w*z.w).Has ((1-a.r)^2) := by rw [sq]; exact h.w.mul h.w
  have hw' : (2*z.w).Has (-2*(1-a.r)) := (N.numeral 2).neg.mul h.w
  have h₀ := N.numeral 0
  have h₁ := N.numeral 1
  exact ⟨⟨hr,h₀,h₁,h₀⟩,h.T,⟨h.line.coord,h₀,h₁,h₀⟩,hy'.fixed _ _ _ _,
    ⟨hw,h₀,hw',h₀⟩,⟨h.offset,h₀,h₁,h₀⟩,h.A,
    ⟨h.start.grad.b,h.mean.1,h.start.mixed.b,h.d⟩,
    ⟨h.start.grad.c,h.mean.2,h.start.mixed.c,h.tilt.neg⟩,
    h.G,h.U,h.V,⟨h.start.second.i,h₀,h.start.third.i,h₀⟩,
    ⟨h.start.second.j,h₀,h.start.third.j,h₀⟩,⟨h.start.second.h,h₀,h.start.third.h,h₀⟩,
    ⟨h.start.axis.trans (by change 1e6 ≤ (1000000:N).real; rw [N.num 1000000]; norm_num),
      h₀,h.start.change.trans (by change 2e9 ≤ (2000000000:N).real; rw [N.num 2000000000]; norm_num),h₀⟩⟩

end Inputs
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
