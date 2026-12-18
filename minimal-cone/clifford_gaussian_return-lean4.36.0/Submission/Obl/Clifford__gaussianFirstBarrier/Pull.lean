import Submission.Obl.Clifford__gaussianFirstBarrier.Levels
import Submission.Obl.Clifford__gaussianFirstBarrier.TransferRim

/-! ## Recover the jet of the angular derivative from the analytic model -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dt dt_smooth)
open Submission.Lib.CliffordAngularCenter (axis_dt)
open Submission.Lib.CliffordTrialChart (Model in_band K_pos)
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)
open Submission.Lib.CliffordStripCommute (dt_at)
open Submission.Lib.CliffordStripVariation (jet_const)
open Submission.Lib.CliffordFixed (U F)
open Submission.Obl.Clifford__trialComplexBound.RadialChart
open Submission.Obl.Clifford__trialComplexBound.ExtensionBound (triangle adjusted jet_triangle)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Rim

variable {s z : ℝ} {a : Function2}

theorem dt_height (ha : Model U a) (hp : (s,s*z) ∈ interior band) (hs : 0 < s) :
    dt (shape a) (radius s,z) = 2*z*(√s * dt F (s,z^2)) := by
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s :=
    K_pos (p := (s,s*z)) (interior_subset hp)
  have hr : 0 < radius s := div_pos hs hk
  have hh := shape_regular ha.amplitude.1 hr z
  have hd : HasDerivAt (fun u => shape a (radius s,u)) (dt (shape a) (radius s,z)) z :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z (radius s)).prodMk (hasDerivAt_id' z))
  have he : (fun u => shape a (radius s,u)) =ᶠ[𝓝 z] fun u => √s * F (s,u^2) :=
    by
      have hc : ContinuousAt (fun u : ℝ => (s,u)) z := by fun_prop
      filter_upwards [hc (height_formula ha hp hs)] with u hu
      exact hu
  have h := (axis_dt fixed_smooth.2.2 s (z^2)).comp z
    (h := fun u => u^2) ((hasDerivAt_id' z).fun_pow 2)
  have e := (hd.congr_of_eventuallyEq he.symm).unique (h.const_mul (√s))
  rw [e]
  norm_num
  ring

def translateSlope (v z : ℝ) (J : Jet) :=
  Submission.Lib.CliffordTriangle.Cylinder.prod ⟨2*z,0,2,0,0,0⟩ (translate v z J)

theorem slope_height (ha : Model U a) (hs : s ∈ Icc (0.93:ℝ) 1)
    (hz : z ∈ Ioc (0:ℝ) 1) :
    composeR (deriv radius s) (deriv (deriv radius) s)
      (jet (dt (shape a)) (radius s,z)) = translateSlope (√s) z (jet (dt F) (s,z^2)) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hp : (s,s*z) ∈ interior band := by
    apply in_band
    · change |s*z| < s + _
      rw [abs_of_pos (mul_pos hs0 hz.1)]
      linarith [mul_le_of_le_one_right hs0.le hz.2]
    · exact hs.2.trans_lt (by norm_num)
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.1*p.2)) (s,z) := by fun_prop
  have he : (fun p => dt (shape a) (radius p.1,p.2)) =ᶠ[𝓝 ((s,z) : ℝ × ℝ)]
      (fun p => 2*p.2 * (rootCoord p*triangle (dt F) p)) := by
    filter_upwards [hc (isOpen_interior.mem_nhds hp),
      continuousAt_fst (p := (s,z)) (Ioi_mem_nhds hs0)] with p hb hs
    exact dt_height ha hb hs
  have hh := interior_subset hp
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s := K_pos (p := (s,s*z)) hh
  have hr : 0 < radius s := div_pos hs0 hk
  have hg : AnalyticAt ℝ radius s := analytic (p := (s,s*z)) hh
  have hb : ContDiffAt ℝ ∞ rootCoord (s,z) := contDiffAt_fst.sqrt hs0.ne'
  have ht : ContDiff ℝ ∞ (triangle (dt F)) :=
    (dt_smooth fixed_smooth.2.2).comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  have hsnd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 2*p.2) (s,z) := by fun_prop
  rw [← pulled_jet hg (dt_at (shape_regular ha.amplitude.1 hr z)),jet_congr he,
    jet_prod hsnd (hb.mul ht.contDiffAt),jet_prod hb ht.contDiffAt,
    jet_triangle (dt_smooth fixed_smooth.2.2)]
  have hu := jet_root (T := z) (Real.sqrt_pos.mpr hs0)
  rw [Real.sq_sqrt hs0.le] at hu
  rw [hu,jet_prod (f := fun _ => (2:ℝ)) (g := Prod.snd) contDiffAt_const contDiffAt_snd,
    jet_const,jet_snd]
  simp only [Submission.Lib.CliffordTriangle.Cylinder.prod,translate,translateSlope,
    zero_mul,mul_zero,mul_one,zero_add,add_zero]

end Submission.Obl.Clifford__gaussianFirstBarrier.Rim
