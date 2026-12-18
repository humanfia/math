-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Band.lean.
import Submission.Obl.Clifford__trialComplexBound.Inverse
import Submission.Obl.Clifford__trialComplexBound.Physical
import Submission.Obl.Clifford__trialComplexBound.Scalar

/-! ## The identity of the two numerators extends across the tip -/
open Real Set Filter Submission.Lib.CliffordTrialChart
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordSupport.Quadratic (scalar)
open scoped ContDiff Topology
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.RadialChart
open ExtensionBound
open Repair (Deg)

theorem band_convex : Convex ℝ band := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ a b ha hb he
  change |a*p.2+b*q.2| ≤ a*p.1+b*q.1+13/100000 ∧ a*p.1+b*q.1 ≤ 1+6/100000
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [he,mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb]
  · linarith only [he,mul_le_mul_of_nonneg_left hp' ha,mul_le_mul_of_nonneg_left hq' hb]

variable {n : ℕ} {u a : Plane → ℝ} {G P : Space → ℂ}

theorem analytic_numerator (hu : Deg n u) (ha : Model u a)
    (he : Agrees G (triangle u)) (hb : ∀ z ∈ tube (7/20), ‖G z‖ ≤ 32) :
    AnalyticOnNhd ℝ (numerator a) (interior band) := by
  intro p hp
  have h := interior_subset hp
  have hX := analytic_X h
  have hA := analytic_amplitude hu ha hp
  have hc := (analytic_scalar hA (denom_nonzero ha h he hb)).fun_comp hX
  have hx := analyticAt_fst.fun_comp hX
  have hw : AnalyticAt ℝ (fun q : Plane => w q.1) p := by unfold w; apply ContDiffAt.analyticAt; fun_prop
  have hf := hw.fun_mul ((analyticAt_const (v := (1:ℝ))).fun_add
    (hx.fun_mul ((hA.fun_comp hX).pow 2)))
  exact ((hf.pow 3).fun_mul hc).fun_div (analytic_root h) (sqrt_pos.mpr (K_pos h)).ne'

theorem analytic_restriction (hP : Residual n u P) (p : Plane) :
    AnalyticAt ℝ (restrict P) p := by
  obtain ⟨r,hr,er⟩ := hP.real
  have eq : restrict P = fun x => -x.2*r (x.1,x.2^2) := by
    funext ⟨s,y⟩
    change (P (s,y)).re = -y*r (s,y^2)
    rw [er,Complex.ofReal_re]
  rw [eq]
  exact analyticAt_snd.neg.fun_mul ((analytic_deg hr (p.1,p.2^2)).fun_comp
    (f := fun v : Plane => (v.1,v.2^2)) (analyticAt_fst.prod (analyticAt_snd.pow 2)))

theorem band_eq (hu : Deg n u) (ha : Model u a)
    (he : Agrees G (triangle u)) (hb : ∀ z ∈ tube (7/20), ‖G z‖ ≤ 32)
    (hP : Residual n u P) : EqOn (restrict P) (numerator a) (interior band) := by
  have hp : ((1/2,0) : Plane) ∈ interior band := in_band _ (by norm_num) (by norm_num)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun p _ => analytic_restriction hP p) (analytic_numerator hu ha he hb)
    band_convex.interior.isPreconnected hp ?_
  have hm : Ioo (0:ℝ) 1 ∈ 𝓝 (1/2) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [isOpen_interior.mem_nhds hp,continuousAt_fst (p := ((1/2,0) : Plane)) hm]
    with ⟨s,y⟩ h hs
  change s ∈ Ioo (0:ℝ) 1 at hs
  obtain ⟨z,rfl⟩ : ∃ z, y = s*z := ⟨y/s,(mul_div_cancel₀ _ hs.1.ne').symm⟩
  rw [physical hu.smooth ha h hs]
  change (P (s,((s*z:ℝ):ℂ))).re = _
  rw [hP.square,Complex.ofReal_re]
  rfl

end Submission.Obl.Clifford__trialComplexBound.RadialChart
