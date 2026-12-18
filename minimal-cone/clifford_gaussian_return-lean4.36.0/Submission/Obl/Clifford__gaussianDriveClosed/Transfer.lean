import Submission.Lib.CliffordAngularProfile
import Submission.Lib.CliffordInteriorJets.Equation
import Submission.Obl.Clifford__stripDrivenStep.Graph
import Submission.Obl.Clifford__stripCompactness.Cutoff
import Submission.Lib.CliffordTransport

open Filter Set
open CliffordGaussianReturn (dot)
open scoped ContDiff Topology
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 dt surface)
open Submission.Lib.CliffordTriangle.Triangle (Data time chart target)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordAngularProfile
open Submission.Lib.CliffordProfile (scale normalSq)
open Submission.Lib.CliffordPolynomial (embed lift)
open Submission.Lib.CliffordJacobi (Q)
open Submission.Lib.CliffordSupport.Quadratic (T D data)
open Submission.Obl.Clifford__stripDrivenStep (invs)
open Submission.Obl.Clifford__stripDrivenStep.Graph (ratio scalar_eq speed)

noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveClosed

variable {G A f : Function2} {p z : ℝ × ℝ} {t : ℝ}

/-- On the normalized section the two squared lengths coincide, even on the rim. -/
theorem normal_eq (hg : ContDiff ℝ ∞ G) (hz : z ∈ CliffordGraph.domain (change G)) :
    normalSq 0 (lift (surface G)) (embed (CliffordGraph.chart (change G) z).1) =
      Q (CliffordGraph.profile (change G)) (CliffordGraph.chart (change G) z) := by
  let g := change G
  let x := (CliffordGraph.chart g z).1
  have hr : CliffordAngular.Mode.radius x = z.1 + z.2^2 := by
    change dot x x = _
    rw [CliffordGraph.dot_q,(CliffordGraph.chart_q hz).1]
    rfl
  have hL : CliffordAngular.BlockGraph.bX x = -g z := (CliffordGraph.chart_q hz).2
  have hw : CliffordAngular.Angular.coordinates x = (z.1 + z.2^2,z.2) := Prod.ext hr rfl
  have hj := CliffordInteriorJets.jet_angular (smooth_change hg) z
  rw [change_angular] at hj
  have h := (CliffordAngular.Angular.fields hg x).1
  rw [hw, hr, hL, show x 4 = z.2 from rfl, hj] at h
  rw [CliffordInteriorJets.Q_chart (smooth_change hg) hz, normalSq, mul_zero, zero_mul,
    zero_mul, add_zero]
  exact h

/-- A local chart identity suffices. In particular the amplitude used to construct
the global graph can be replaced by the original amplitude in the equation. -/
theorem defect_eq (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G) (hp : p ∈ domain)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hs : 0 < dt (time A) p)
    (hz : z ∈ CliffordGraph.domain (change G)) (hw : total z = chart A p)
    (f : Function2) (t : ℝ) :
    defect 1 f t A p =
      -(ratio A p)^3 * CliffordGraph.defect (change f) t (change G) z := by
  let y := CliffordGraph.chart (change G) z
  have hr : dot y.1 y.1 = z.1 + z.2^2 := by
    rw [CliffordGraph.dot_q, (CliffordGraph.chart_q hz).1]
    rfl
  have hxy : embed y.1 = y := Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hr)
  have hx : invs y.1 = data A p := by
    refine Prod.ext (hr.trans (congrArg Prod.fst hw)) (Prod.ext (congrArg Prod.snd hw) ?_)
    change CliffordGraph.L y.1 = D A p
    rw [(CliffordGraph.chart_q hz).2, change, neg_neg, hw]
    exact he.eq_of_nhds
  have hq := speed ha hg he hp hx 0
  rw [normal_eq hg hz] at hq
  have hu := scalar_eq ha hg he hp hx 0
  rw [hxy] at hu
  have hr' := CliffordGraph.equation_lift (smooth_change hg) (CliffordGraph.chart_nonneg hz)
    (CliffordGraph.chart_ne hz) (CliffordGraph.chart_mass hz)
  rw [CliffordGraph.residual_eq (smooth_change hg) hz, change_angular] at hr'
  have hs' : 0 < ratio A p := by
    have h := (abs_nonneg _).trans hp.1
    exact div_pos hs (by positivity)
  have hf : change f z = -f (p.1,T A p) := by rw [change, hw]; rfl
  rw [defect, show scale 1 = 0 by simp [scale], hu, hq, CliffordGraph.defect, hr', hf,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs'.le]
  change _ * CliffordProfile.equation _ _ y - _ =
    _ * (-CliffordProfile.equation _ _ y - _)
  ring


/-- Global angular coordinates with control only on the closed triangle. -/
structure Sheet where
  A : Function2
  G : Function2
  Y : (ℝ × ℝ) → ℝ × ℝ
  reg : Data A
  signed : CliffordStrip.Signed G
  eqn : ∀ p, G (chart A p) = target A p
  invSm : ContDiff ℝ ∞ Y
  inv : ∀ p, Y (chart A p) = p
  bound : Bound A (10^9)
  slope : ∀ p ∈ domain, 1 / 100 ≤ dt (time A) p
  upper : ∀ p ∈ domain, |p.2| * A p ^ 2 ≤ 1 - 1 / 100

namespace Sheet

open CliffordTriangle.Triangle (chart_surjective)
open CliffordStrip (strip)
variable (s : Sheet)

theorem chart_mem (hp : p ∈ domain) : chart s.A p ∈ strip s.G :=
  ⟨hp.2, (CliffordTriangle.Triangle.domain s.reg s.eqn _ _ hp.2).mpr hp.1⟩

theorem covers (hz : z ∈ strip s.G) :
    ∃ p ∈ domain, chart s.A p = z := by
  obtain ⟨⟨r,q⟩,rfl⟩ := chart_surjective s.reg z
  exact ⟨(r,q), ⟨(CliffordTriangle.Triangle.domain s.reg s.eqn r q hz.1).mp hz.2, hz.1⟩, rfl⟩

theorem smoothOdd : CliffordGraph.SmoothOdd (change s.G) :=
  ⟨smooth_change s.signed.smooth, change_turn s.signed⟩

theorem of_witness (ha : Amplitude A) (hm : Margins (1/100) A) (hb : Bound A (10^9))
    (hs : Solves 1 f t A) :
    ∃ s : Sheet, (∀ p ∈ domain, s.A =ᶠ[𝓝 p] A) ∧
      CliffordGraph.Prescribed (change f) t (change s.G) := by
  have hc : CliffordWindowChart.LocalChart A := ⟨fun _ _ =>
    Eventually.of_forall fun _ => ha.1.contDiffAt, ha.2,
    fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hB,hBA⟩ := hc.extend fun r q hq hr =>
    (hm.upper (r,q) ⟨hq,hr⟩).trans_lt (by norm_num)
  obtain ⟨G,hG,hmatch⟩ := CliffordTriangle.Triangle.exists_G hB
  obtain ⟨Y,hY,hinv⟩ := CliffordTriangle.Triangle.inverse_chart hB
  have htime (p) (hp : p ∈ domain) : time B =ᶠ[𝓝 p] time A := by
    filter_upwards [hBA p hp] with y hy using congrArg (y.2 * ·) hy
  have hsl (p) (hp : p ∈ domain) : 1 / 100 ≤ dt (time B) p := by
    rw [dt, (htime p hp).fderiv_eq]
    exact hm.slope p hp
  have hbd : Bound B (10^9) := by
    intro j hj p hp
    rw [((hBA p hp).iteratedFDeriv ℝ j).eq_of_nhds]
    exact hb j hj p hp
  have hu (p) (hp : p ∈ domain) : |p.2| * B p ^ 2 ≤ 1 - 1 / 100 := by
    rw [(hBA p hp).eq_of_nhds]
    exact hm.upper p hp
  let S : Sheet := ⟨B,G,Y,hB,⟨hG,CliffordTriangle.Triangle.odd hB hmatch⟩,hmatch,
    hY,hinv,hbd,hsl,hu⟩
  refine ⟨S,hBA,fun z hz => ?_⟩
  obtain ⟨p,hp,hw⟩ := S.covers ((change_domain G z).mp hz)
  have hw' : total z = chart A p :=
    hw.symm.trans (Prod.ext rfl (htime p hp).eq_of_nhds)
  have he : G ∘ chart A =ᶠ[𝓝 p] D A := by
    filter_upwards [hBA p hp] with y hy
    simpa only [Function.comp_apply, chart,time,D,target,hy] using hmatch y
  have ht : 0 < dt (time A) p := lt_of_lt_of_le (by norm_num) (hm.slope p hp)
  have hh := hs p hp
  rw [defect_eq ha.1 hG hp he ht hz hw' f t] at hh
  have hr : 0 < ratio A p := by
    have h := (abs_nonneg _).trans hp.1
    exact div_pos ht (by positivity)
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hr.ne'))

theorem abs_A (hp : p ∈ domain) : |s.A p| ≤ 10^9 := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using s.bound 0 (by decide) p hp

theorem slope_upper (hp : p ∈ domain) : dt (time s.A) p ≤ 2 * 10^9 := by
  have hb := s.bound 1 (by decide) p hp
  rw [norm_iteratedFDeriv_one] at hb
  have hd : |dt s.A p| ≤ 10^9 := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ s.A p).le_of_opNorm_le hb _).trans
      (by simp [Prod.norm_def])
  have hq : |p.2 * dt s.A p| ≤ 1 * 10^9 := by
    rw [abs_mul]
    exact mul_le_mul (hp.1.trans hp.2) hd (abs_nonneg _) zero_le_one
  rw [Submission.Obl.Clifford__stripCompactness.dt_time (s.reg.smooth.differentiable (by simp) p)]
  linarith [(le_abs_self _).trans (s.abs_A hp),(le_abs_self _).trans hq]

theorem root_lower (hp : p ∈ domain) :
    1 / (2 * 10^9) ≤ dt s.G (chart s.A p) + 2*p.1*s.A p := by
  have h := CliffordTriangle.Triangle.slope_eq s.reg s.eqn s.signed.smooth p.1 p.2
  rw [Prod.mk.eta] at h
  have hr := (abs_nonneg _).trans hp.1
  apply le_of_mul_le_mul_right _ (s.reg.slope p)
  rw [add_mul,h]
  linarith [s.slope_upper hp, mul_nonneg hr (sq_nonneg (s.A p))]


/-- The distance to a face controls the error incurred by replacing the
derivative at that face by the derivative in the implicit equation. -/
theorem guard : CliffordTransport.Guard (change s.G) (1 / 10^24) := by
  intro z hz
  obtain ⟨p,hp,hw⟩ := s.covers ((change_domain _ _).mp hz)
  have ht : z.2 = p.2 * s.A p := congrArg Prod.snd hw.symm
  have hr : z.1 = p.1 - (p.2 * s.A p)^2 := by
    have hr' : z.1 + z.2^2 = p.1 := congrArg Prod.fst hw.symm
    rw [← ht, ← hr', add_sub_cancel_right]
  constructor
  · have hq := hp.1
    have hm := mul_le_mul_of_nonneg_left (s.upper p hp) (abs_nonneg p.2)
    rw [← mul_assoc, ← pow_two, sq_abs] at hm
    have hA := mul_le_mul_of_nonneg_left (s.abs_A hp) (abs_nonneg p.2)
    rw [ht, hr, abs_mul, mul_pow]
    linarith [abs_nonneg p.2]
  intro σ hσ
  have hσ2 : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have he : change s.G z - σ*z.1 = -((p.1+σ*p.2)*(σ-p.2*s.A p^2)) := by
    rw [change, ← hw, s.eqn, target, hr]
    linear_combination p.2 * hσ2
  have he₁ : 1 / 100 ≤ |σ-p.2*s.A p^2| := by
    apply le_trans _ (abs_sub_abs_le_abs_sub σ _)
    rw [hσ,abs_mul,abs_of_nonneg (sq_nonneg (s.A p))]
    linarith [s.upper p hp]
  have he₂ : |p.1+σ*p.2| * (1 / 100) ≤ |change s.G z - σ*z.1| := by
    rw [he,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_left he₁ (abs_nonneg _)
  have he₃ : (p.1+σ*p.2)*s.A p ≤ |p.1+σ*p.2| * 10^9 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (s.abs_A hp) (abs_nonneg _)
  have hv := change_velocity s.signed.smooth z 1
  rw [mul_one,one_mul,← hw] at hv
  have hd : dt s.G (chart s.A p) + 2*p.1*s.A p =
      -CliffordTransport.slope (change s.G) z σ + 2*((p.1+σ*p.2)*s.A p) := by
    rw [CliffordTransport.slope, hv, ht]
    ring
  have hl := s.root_lower hp
  rw [hd] at hl
  linarith [neg_le_abs (CliffordTransport.slope (change s.G) z σ),
    abs_nonneg (CliffordTransport.slope (change s.G) z σ), abs_nonneg (p.1 + σ*p.2)]

end Sheet
end Submission.Obl.Clifford__gaussianDriveClosed
