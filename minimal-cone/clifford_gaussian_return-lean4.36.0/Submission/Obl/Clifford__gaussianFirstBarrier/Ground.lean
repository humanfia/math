import Submission.Obl.Clifford__gaussianFirstBarrier.GridBounds
import Submission.Obl.Clifford__gaussianFirstBarrier.Select

/-! ## The reference grid lies inside the selected numerical bounds -/
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordDrivenTriangle (gap)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open N (dec)
open scoped N
open Drive

structure Ground (z : Row) (q : ℝ) (p w : Grid) : Prop where
  amp : z.amp.Has p.a
  gap0 : |gap q p.a| ≤ 1
  grad : First p z.grad
  rate : z.grad.Has w.a
  second : Second p z.hess
  mixed : First w z.hess
  third : Second w 1000000000
  u : |q*w.u| ≤ 1000+2*z.grad.real
  v : |q*w.v| ≤ 1000+2*z.grad.real
  axis : |p.c / q| ≤ 1e6
  change : |(w.c-p.c/q)/q| ≤ 2e9

namespace Selected
variable {z : Row} {r q b c t : ℝ} {a f A : Function2} (h : Selected z r q b c)
include h

theorem middle_lo (hl : (dec 18 3).val ≤ z.lo.val) :
    0.018 ≤ z.lo.real ∧ 0.018 ≤ r := by
  have he : (dec 18 3).real = 0.018 := by norm_num [N.real,dec,N.scale]
  have hh := he.ge.trans (N.mono hl)
  exact ⟨hh,hh.trans h.low⟩

theorem grad (ha : Prepared a f A t) : ‖fderiv ℝ a (r,q)‖ ≤ z.grad.real := by
  rw [Row.grad]
  split
  · obtain ⟨hl,hr⟩ := h.middle_lo ‹_›
    have hp : 0 < z.lo.real := by linarith
    have he : (dec 166 2).Has 1.66 := by norm_num [N.Has,N.real,dec,N.scale]
    exact (Base.middle ha h.dom hr h.rle).2.trans (he.div h.low hp).upper
  · exact (Base.slope ha h.dom h.rle).trans (by rw [N.num 625]; norm_num)

theorem hess (ha : Prepared a f A t) : ‖iteratedFDeriv ℝ 2 a (r,q)‖ ≤ z.hess.real := by
  rw [Row.hess]
  split
  · obtain ⟨hp,hq⟩ := h.q_lower ‹_›
    have hj := Base.weighted ha.sharp h.dom
    have hl := ((N.numeral 1000).add ((N.numeral 2).mul z.grad.includes)).div hq hp
    refine le_trans ((le_div_iff₀ (hp.trans_le hq)).mpr ?_) hl.upper
    rw [mul_comm]
    exact hj.trans (by push_cast; linarith only [h.grad ha])
  · exact (Base.Hess ha.sharp h.dom).trans (by rw [N.num 1000000]; norm_num)

omit h in
theorem amp_square {s B w : ℝ} {l : N} (hs : 0 < s) (hb : s*w^2 ≤ B)
    (hp : B ≤ ((z.amp.floor z.amp).floor l).real) (hl : l.real ≤ s) : z.amp.Has w := by
  have hh := (hb.trans hp).trans (N.floor_le (N.real_floor z.amp z.amp) hl)
  rw [mul_comm s,← sq] at hh
  have he := le_of_mul_le_mul_right hh hs
  exact le_of_sq_le_sq (by rw [sq_abs]; exact he) z.amp.nn

theorem amp (ha : Prepared a f A t) (hq : q ≠ 0) : z.amp.Has (a (r,q)) := by
  rcases h.ok.1 with h₁|⟨hl,h₁⟩|h₁|⟨hcl,h₁⟩
  · apply (Base.value ha h.dom).trans
    exact le_trans (by rw [N.num 8]; norm_num) (N.mono h₁)
  · have hm := Base.middle ha h.dom (h.middle_lo hl).2 h.rle
    exact hm.1.trans (le_trans (by rw [N.num 6]; norm_num) (N.mono h₁))
  · have hr : 0 < r := (abs_pos.mpr hq).trans_le h.dom.1
    have hh := (Base.coarse (Base.trial_room ha).1.window h.dom hr).2
    exact amp_square hr hh (le_trans (by norm_num [N.real,dec,N.scale]) (N.mono h₁)) h.low
  · have hh : |q| * a (r,q)^2 ≤ 1 := (ha.sharp.upper _ h.dom).trans (by norm_num)
    exact amp_square (abs_pos.mpr hq) hh (one_real.ge.trans (N.mono h₁)) (h.q_lower hcl).2

theorem ground (ha : Prepared a f A t) (hq : q ≠ 0) :
    Ground z q (read a (r,q)) (read (dx a) (r,q)) := by
  have hu := Base.first (h.grad ha)
  have hw := Base.scaled_derivatives ha.sharp h.dom _ (h.grad ha)
  have he := Base.quotient ha.sharp h.dom hq
  refine ⟨h.amp ha hq,?_,hu,hu.u,Base.second ha.sharp.amplitude.1 (h.hess ha),
    Base.next ha.sharp.amplitude.1 (h.hess ha),Base.last ha.sharp h.dom,hw.1,hw.2,he.1,he.2⟩
  have hb : |q| * a (r,q)^2 ≤ 1 := (ha.sharp.upper _ h.dom).trans (by norm_num)
  have h₁ := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,sq_abs,← pow_mul] at h₁
  change |1-q^2*a (r,q)^4| ≤ 1
  exact abs_le.mpr ⟨by norm_num at h₁; linarith,sub_le_self _ (by positivity)⟩

end Selected
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
