import Submission.Obl.Clifford__stripDrivenStep.Symmetry
import Submission.Obl.Clifford__interiorJetBounds.ChartEqn.Equation

/-! Transfer the sphere equation, with its nonzero multiplier, to every
point of the fixed physical triangle for a smooth family of traces. -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordRound hiding frame
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordWindowChart (compact)
open Submission.Lib.CliffordStripDrive (defect Amplitude)
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Obl.Clifford__roundOperator (Geo)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn (fd_param)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep
variable {k : ℕ} {A f B : Shape} {U : ℝ × Pair → ℝ} {p z : Pair} {t e : ℝ}

namespace Tube
variable (C : Tube A)

structure Fit (e : ℝ) (U : ℝ × Pair → ℝ) (z : Pair) (B : Shape) (p : Pair) : Prop where
  upper : |p.2| * B p ^ 2 < 1
  slope : 0 < dt (T B) p
  back : frame A (C.pin (data B p)) = data B p
  bend_lt : |bend A (C.point (data B p)) (C.height (data B p))| < 1
  positive : 0 < normalSlope (C.trial e U z) p (B p)
  level : ∀ᶠ q in 𝓝 p, C.trial e U z (data B q) = 0

theorem pull (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hp : p ∈ domain)
    (hb : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ U) (hz : |z.1| < 1) (fit : C.Fit e U z B p)
    {u : Fn k} (hv : UnitBall u) (hr : Reads u (fun x => U (z.2,x))) (r : ℝ) :
    ∃ P ∈ shell k, applyOp (C.op k e f t) r (z.1 • u) P =
      normalSlope (C.trial e U z) p (B p) ^ 3 * defect k f (t+r) B p := by
  let x := data B p
  let w := C.height x
  let q := C.point x
  have hf : frame A (pack q w) = data B p := fit.back
  have hq := triangle_of_frame hp fit.upper fit.bend_lt hf
  obtain ⟨P,hP,hc⟩ := Trace.onto hk hq
  have hw : -e * (z.1 • u) P = w := by
    have h₁ : w + e*z.1*T (fun p => U (z.2,p)) q = 0 := fit.level.self_of_nhds
    rw [Pi.smul_apply,smul_eq_mul,hr P hP,hc]
    change -e * (z.1 * T _ q) = _
    linear_combination -h₁
  have h₀ : |bend A (coord P) w| < 1 := by rw [hc]; exact fit.bend_lt
  have hx := sect_frame h₀
  rw [hc,hf] at hx
  have hs : ContDiff ℝ ∞ (C.trial e U z) :=
    (C.trial_sm e hu).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨P,hP,?_⟩
  rw [C.eval h he hk hP hv.1 hr (Geo.small_smul hv hz hP),hw]
  exact law_eq hk _ hb fit.slope hp hs fit.level fit.positive (sect_orbit hk hP h₀) hx

variable {Z : Family}

def weight (e : ℝ) (U : ℝ × Pair → ℝ) (Z : Family) (z p : Pair) :=
  normalSlope (C.trial e U z) p (moved A Z z p)

theorem weight_sm (h : Center A) (hu : ContDiff ℝ ∞ U) (hZ : ContDiff ℝ ∞ (Function.uncurry Z)) :
    ContDiff ℝ ∞ (Function.uncurry (C.weight e U Z)) := by
  let L := fun x : Pair × Pair => (x.1,x.2,moved A Z x.1 x.2)
  have hl : ContDiff ℝ ∞ L := contDiff_fst.prodMk (contDiff_snd.prodMk (moved_sm h.amp.1 hZ))
  let F := fun x : Pair × Pair × ℝ => normalSlope (C.trial e U x.1) x.2.1 x.2.2
  have he : Function.uncurry (C.weight e U Z) = F ∘ L := by ext x; rfl
  rw [he]
  exact (slope_sm (C.trial_sm e hu)).comp hl

theorem weight_zero (h : Center A) (hp : p ∈ domain) :
    C.weight e U Z 0 p = 1 := by
  rw [weight,C.trial_zero,moved_zero]
  exact C.height_deriv h hp

theorem eventually_fit (h : Center A) (hu : ContDiff ℝ ∞ U)
    (hZ : ContDiff ℝ ∞ (Function.uncurry Z))
    (hz : ∀ p ∈ domain, ∀ᶠ x in 𝓝 ((0:Pair),p),
        C.trial e U x.1 (data (moved A Z x.1) x.2) = 0) :
    ∀ᶠ z in 𝓝 (0:Pair), ∀ p ∈ domain, C.Fit e U z (moved A Z z) p := by
  have ha := moved_sm h.amp.1 hZ
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun z => T (moved A Z z))) :=
    contDiff_snd.snd.mul ha
  have hs : Continuous (fun x : Pair × Pair => dt (T (moved A Z x.1)) x.2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((fd_param (p := x) ht.contDiffAt).clm_apply contDiffAt_const).continuousAt
  have hd : Continuous (fun x : Pair × Pair => data (moved A Z x.1) x.2) :=
    (contDiff_snd.fst.prodMk (ht.prodMk (contDiff_snd.snd.mul
      (contDiff_const.sub (contDiff_snd.fst.mul (ha.pow 2)))))).continuous
  have hb : Continuous (fun x => |bend A (C.point x) (C.height x)|) :=
    ((bend_sm h).continuous.comp (C.point_sm.prodMk C.height_sm).continuous).abs
  have hc : Continuous (fun x : Pair × Pair => |x.2.2| * (moved A Z x.1 x.2)^2) :=
    continuous_snd.snd.abs.mul (ha.continuous.pow 2)
  apply compact.eventually_forall_of_forall_eventually
  intro p hp
  have h₁ : |p.2| * (moved A Z 0 p)^2 < 1 := by rw [moved_zero]; exact h.upper hp
  have h₂ : 0 < dt (T (moved A Z 0)) p := by rw [moved_zero]; exact h.slope hp
  have h₃ : 0 < C.weight e U Z 0 p := by rw [C.weight_zero h hp]; norm_num
  have h₄ : |bend A (C.point (data A p)) (C.height (data A p))| < 1 := by
    rw [point,height,C.center hp]
    exact center_bend h hp
  have h₅ := hd.tendsto (0,p)
  rw [moved_zero] at h₅
  filter_upwards [(hc.tendsto (0,p)).eventually (gt_mem_nhds h₁),
    (hs.tendsto (0,p)).eventually (lt_mem_nhds h₂),h₅.eventually (C.rightInv h hp),
    h₅.eventually ((hb.tendsto _).eventually (gt_mem_nhds h₄)),
    ((C.weight_sm h hu hZ).continuous.tendsto (0,p)).eventually (lt_mem_nhds h₃),
    (hz p hp).eventually_nhds] with x hx h₁ h₂ h₃ h₄ h₅
  refine ⟨hx,h₁,h₂,h₃,h₄,?_⟩
  exact (show Continuous (fun y : Pair => (x.1,y)) from continuous_const.prodMk continuous_id).continuousAt.eventually h₅

end Tube
end Submission.Obl.Clifford__stripDrivenStep
