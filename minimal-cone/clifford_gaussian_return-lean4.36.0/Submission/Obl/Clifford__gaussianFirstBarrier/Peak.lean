import Submission.Obl.Clifford__gaussianFirstBarrier.Enter
import Submission.Obl.Clifford__gaussianFirstBarrier.Represent

/-! ## Ruling out a peak on the inner comparison patches -/
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripDrive (Reference)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Drive
open scoped N
variable {a A f : Function2} {σ s c r q t : ℝ} {z : Row}

namespace Summit
variable (h : Summit (A-a) (r,q) σ s c)
include h

theorem input (ha : Prepared a f A t) (hz : Selected z r q
    (dy (A-a) (r,q)/dx (A-a) (r,q)) c) :
    Inputs z (data a (A-a) r q σ s c) c := by
  obtain ⟨hv,hd,ht⟩ := h.coeff hz ha.small
  have hn := narrow ha.fits h.mem
  rw [norm_eq,max_le_iff] at hn
  exact ⟨hz,hz.ground ha h.angle,hn.1.trans (by
    change 5e-7 ≤ Row.E.real; norm_num [Row.E,N.real,N.dec,N.scale]),
    (hz.price_bound ha.small h.sign).1,hv,hd,ht⟩

theorem fits (ha : Prepared a f A t) (hz : Selected z r q
    (dy (A-a) (r,q)/dx (A-a) (r,q)) c) :
    Fit z (data a (A-a) r q σ s c) := by
  let d := data a (A-a) r q σ s c
  obtain ⟨i,j,hp,_⟩ := h.matches ha
  have hg := gap_lower h.mem ha.margin
  rw [← hp] at hg
  have hd : 0.0199 ≤ D r q d.after := hg
  have hi := h.input ha hz
  have hm : 0 < z.m.real := hz.level_eq.symm ▸ level_pos c
  exact ⟨hz.ok,h.mem,h.angle,hz.rle.trans_lt (by norm_num),hd,hi.e,hi.k,
    (hz.price_bound ha.small h.sign).2,hz.other,hi.d,hi.tilt,h.points_ratio,h.ordered_ratio,
    hm,h.m_le hz,hi.w,hi.w₂,hz.x_lower hd,hz.extra,hi.entries⟩

theorem safety (ha : Prepared a f A t) :
    Safe r q (read a (r,q)) (read (dx a) (r,q)) ∧
    Safe r q (read A (r,q)) (read (dx A) (r,q)) := by
  have hr : r ≤ 0.95 := h.radius.2.le
  have hh := Base.slope ha h.mem hr
  rw [norm_eq,max_le_iff] at hh
  have hb := Base.value ha h.mem
  have hu := ha.small.inner _ h.mem (show r ≤ 0.98 by linarith)
  have hn := narrow ha.fits h.mem
  rw [norm_eq,max_le_iff] at hn
  have hm : |A (r,q)| ≤ 9 := by
    have he := abs_sub_abs_le_abs_sub (A (r,q)) (a (r,q))
    exact le_trans (by rw [Pi.sub_apply]; linarith only [he] : |A (r,q)| ≤ |(A-a) (r,q)| + |a (r,q)|)
      ((add_le_add hu hb).trans (by norm_num))
  have hd : |dx A (r,q)| ≤ 1000 := by
    have h₁ := ha.amp.1.differentiable (by simp) (r,q)
    have h₂ := ha.seed.amplitude.1.differentiable (by simp) (r,q)
    have he : dx (A-a) (r,q) = dx A (r,q)-dx a (r,q) := by
      simp only [dx,Submission.Lib.CliffordAngular.Angular.dr,Submission.Lib.CliffordAngular.Angular.dt,
        fderiv_sub h₁ h₂,sub_apply]
      ring
    rw [he] at hn
    linarith only [hh.1,hn.1,abs_sub_abs_le_abs_sub (dx A (r,q)) (dx a (r,q))]
  exact ⟨safe h.mem (Base.trial_room ha).1 (hb.trans (by norm_num)) (hh.1.trans (by norm_num)),
    safe h.mem ha.margin hm hd⟩

end Summit

theorem Safe.remove {p u L : Grid} {i j w k : ℝ}
    (h : Safe r q (shift p i j w) (raise u i j w k L)) : Safe r q p u :=
  ⟨h.base,h.rate,h.support,h.positive⟩

theorem Fit.peak {d : Data} {W H P Z : Grid}
    (h : Fit z d) (hf : Reference 1 a f) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|) (ht : |t| ≤ 1)
    (hu : Safe d.r d.q d.p d.z) (hv : Safe d.r d.q P Z)
    (hs : σ*d.e = |d.e|) (hσ : |σ| = 1)
    (hp : Critical f 1 d.r d.q d.p d.z) (hq : Critical f t d.r d.q P Z)
    (hm : Matches d W H P Z σ s c) (hmax : MaxTest d.r d.q P (contact W H σ c s d.r d.q))
    (hk : price σ c W.a = d.k) (hμ : z.μ.real = μ c)
    (he : d.e = W.u) (hb : d.e*d.b = W.v) : False := by
  obtain ⟨i,j,h₁,h₂,h₃,h₄⟩ := hm
  subst P Z
  have hn : σ ≠ 0 := abs_ne_zero.mp (hσ.trans_ne one_ne_zero)
  have hx := hmax.xu.imp_right (fun hu => (mul_eq_zero.mp (h₃.trans hu)).resolve_left hn)
  have hy := hmax.yv.imp_right (fun hu => (mul_eq_zero.mp (h₄.trans hu)).resolve_left hn)
  have hi := h₃.le.trans hmax.u
  have hj := h₄.le.trans hmax.v
  refine h.reject hf hh ht hu hv.remove hs hσ hp hq hx hy hi hj ?_
  have hg := MaxTest.estimate h.dom (a := shift d.after i j W.h) h.gap hmax
  dsimp only at hg
  rw [hk] at hg
  rw [hμ,hb,he]
  exact hg

theorem no_peak (ha : Prepared a f A t) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|)
    (h : Summit (A-a) (r,q) σ s c) : False := by
  obtain ⟨z,hz⟩ := h.selected
  have ht : |t| ≤ 1 := by rw [abs_of_pos ha.param.1]; exact ha.param.2
  have hd := h.fits ha hz
  have hv := Band.difference ha.seed.amplitude ha.amp
  have hf := reference ha.seed
  have hf' := hf.smooth.differentiable (by simp)
  have hp := critical hf' hf.amplitude (Base.trial_room ha).1 hf.start h.mem hd.radius h.angle
  have hq := critical hf' ha.amp ha.margin ha.eqn h.mem hd.radius h.angle
  obtain ⟨hu,hw⟩ := h.safety ha
  exact hd.peak hf hh ht hu hw h.sign_eq h.sign hp hq (h.matches ha)
    (h.test hv ha.margin) rfl hz.mu_eq rfl (mul_div_cancel₀ _ h.ne)

theorem core (ha : Prepared a f A t) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|) : Central (A-a) :=
  central ha hh fun ⟨_,_⟩ _ _ _ h => no_peak ha hh h

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
