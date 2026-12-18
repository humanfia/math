import Submission.Obl.Clifford__gaussianFirstBarrier.Numbers
import Submission.Obl.Clifford__gaussianFirstBarrier.Ratio

/-! ## Applying the integer bounds at a normalized contact point -/
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open scoped Angle.Step N
open N (dec)
open Row (E D₀)

theorem N.positive {n : N} (h : 0 < n.val) : 0 < n.real :=
  div_pos (Nat.cast_pos.mpr h) N.pos

theorem N.Has.abs {n : N} {x : ℝ} (h : n.Has x) : n.Has |x| := by
  rw [Has,abs_abs]
  exact h

theorem N.Has.of_nn {n : N} {x : ℝ} (h : 0 ≤ x) (j : x ≤ n.real) : n.Has x := by
  rw [Has,abs_of_nonneg h]
  exact j

theorem N.Has.weaken {m n : N} {x : ℝ} (h : n.Has x) (j : n.real ≤ m.real) :
    m.Has x := h.bound.trans j

theorem N.Has.fixed {n : N} {x : ℝ} (h : n.Has x) (E K : N) (e k : ℝ) :
    Holds (Step.fixed n : Step E K) (Step.fixed x : Step e k) :=
  ⟨h,N.numeral 0,N.numeral 0,N.numeral 0⟩

theorem N.includes (n : N) : n.Has n.real := N.Has.of_nn n.nn le_rfl

theorem D₀_eq : D₀.real = 0.0199 := by norm_num [Row.D₀,N.real,dec,N.scale]
theorem point14 : (dec 14 2).real = 0.14 := by norm_num [N.real,dec,N.scale]

structure Fit (z : Row) (a : Data) : Prop where
  ok : z.provision
  dom : (a.r,a.q) ∈ domain
  angle : a.q ≠ 0
  radius : a.r < 1
  gap : 0.0199 ≤ D a.r a.q a.after
  e : E.Has a.e
  k : z.κ.Has a.k
  neg : z.κ₀.real ≤ -a.k
  b : z.b.Has a.b
  d : z.d.Has a.d
  tilt : z.tilt.Has a.tilt
  points : 0 ≤ a.tilt/a.q
  ord : 0 ≤ a.cc ∧ a.cc ≤ 1.25
  mp : 0 < z.m.real
  mass : z.m.real ≤ |a.e|
  w : z.w.Has (1-a.r)
  w₂ : z.w₂.real ≤ (1-a.r)^2
  small : z.X₀.real ≤ X a.r a.q a.after
  slack : z.slack.real ≤ x a.r a.q+y a.r a.q*a.b^2
  cover : Covers z.values a.entries

namespace Fit
variable {z : Row} {a : Data} (h : Fit z a)
include h

theorem output : CoversOut z.result a.result := h.cover.result h.e h.k

theorem x : z.x.Has (Cartesian.x a.r a.q) := h.cover.x.start

theorem y : z.hi.Has (Cartesian.y a.r a.q) := h.cover.y.start

theorem r : z.hi.Has a.r := h.cover.r.start

theorem hH : Holds z.H a.H :=
  (h.output.K.mul h.cover.w h.e h.k).sub (h.output.O.mul h.cover.x h.e h.k)

theorem hJ : Holds z.J a.J :=
  (h.output.K.mul (b := (⟨z.w,0,1,0⟩ : Step E z.κ)) (y := a.root)
    ⟨h.w,N.numeral 0,by change (1:N).Has (-1); rw [N.Has,abs_neg]; exact N.numeral 1,
      N.numeral 0⟩ h.e h.k).mul h.cover.U h.e h.k

theorem Spos : 0 < z.S.real := N.positive h.ok.2.1
theorem ypos : 0 < z.y₀.real := N.positive h.ok.2.2.1
theorem wpos : 0 < z.w₂.real := N.positive h.ok.2.2.2.1
omit h in
theorem y₀ (z : Row) : z.y₀.real ≤ 0.0199*z.w₂.real :=
  (D₀.real_floor z.w₂).trans_eq (by rw [D₀_eq])

theorem g₁ : z.g₁.Has a.g := by
  have hu := (lower h.dom h.gap).2.2.1
  rw [← a.y_finish h.angle] at hu
  exact (h.output.Y.slope h.e h.k).div ((y₀ z).trans
    ((mul_le_mul h.gap h.w₂ h.wpos.le (by linarith [h.gap])).trans hu)) h.ypos

theorem g₂ : z.g₂.Has a.g := by
  have hd : 0.0199 ≤ a.result.D.finish := by rw [a.d_finish h.angle]; exact h.gap
  have h₁ := a.lower_H h.angle h.dom
  have h₂ := a.separate
  apply (ratio (halves h.dom).1 hd h.wpos (h.w₂.trans h₁.1) h₁.2 h₂.1 h₂.2).trans
  rw [Row.g₂,N.real_add,N.real_add,N.real_add]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact ((h.output.D.slope h.e h.k).abs.div D₀_eq.le (by rw [D₀_eq]; norm_num)).upper
  · exact ((h.hH.slope h.e h.k).abs.div le_rfl h.wpos).upper
  · have hj := (h.hJ.finish h.e).abs
    exact ((hj.mul hj).div (y₀ z) h.ypos).upper
  · exact ((h.hJ.slope h.e h.k).abs.div point14.le (by rw [point14]; norm_num)).upper

theorem g : z.g.Has a.g := by
  rw [N.Has,Row.g,N.real_smaller]
  exact le_min h.g₁ h.g₂

theorem g_abs : |a.g| ≤ 1e16 := by
  have hh := h.g.weaken (N.mono h.ok.2.2.2.2.1)
  exact hh.bound.trans ((N.num 10000000000000000).le.trans (by norm_num))

theorem L : z.L.Has (a.result.S.cost-a.g*a.result.S.gap) :=
  h.output.S.cost.sub (h.g.mul h.output.S.gap)

theorem R : z.R.Has (a.result.D.slope-a.g*a.result.D.finish) :=
  (h.output.D.slope h.e h.k).sub (h.g.mul (h.output.D.finish h.e))

theorem Z : z.Z.Has (form a.r a.q a.after 1 1 1) := by
  rw [form,mul_one,mul_one,mul_one,← a.x_finish h.angle,← a.y_finish h.angle,← a.b_finish h.angle]
  exact ((((N.numeral 4).mul h.x).mul (h.output.X.finish h.e)).add
    ((((N.numeral 8).mul h.x).mul h.y).mul (h.output.B.finish h.e))).add
      (((N.numeral 4).mul h.y).mul (h.output.Y.finish h.e))

end Fit
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
