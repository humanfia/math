import Submission.Lib.CliffordSecantHardy
import Submission.Obl.Clifford__gaussianProfile.Integral

/-! # The finite displacement of two actual solutions

Use the first variation with the prescription left on the right hand side.
This makes the comparison vanish at the starting parameter. -/

open Set MeasureTheory
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular hiding Data gradient
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSecant
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive.Finite

open Submission.Lib
open Submission.Lib.CliffordReflection (Represents force height)
open Submission.Lib.CliffordGaussianGap (density component)
open Submission.Lib.CliffordStripDrive (Amplitude Solves Reference)
open Submission.Lib.CliffordStripTrials (Margins)
open Submission.Lib.CliffordWindowChart (LocalChart)
open Submission.Obl.Clifford__gaussianDriveEnergy
open Submission.Obl.Clifford__stripRegularity (Two)
open Submission.Obl.Clifford__stripDriveClosed (defect_congr)

-- Adapted from o050, Submission/Obl/Clifford__stripCoincidence/Stationary.lean.
-- The flux coefficients there are private. The inhomogeneous term below uses o090.
open Submission.Obl.Clifford__triangleKernelEnergy

variable {A B V : Function2} {P : Space → ℝ}

private def coeff (A V : Function2) (P : Space → ℝ) (p : Point) :=
  Euler.weight p.1 * P (base A p) * variation V p

private theorem coeff_cont (ha : Data A) (hv : ContDiff ℝ ∞ V)
    (h : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ P x) :
    ContinuousOn (coeff A V P) closedStrip := by
  have hw : ContinuousOn (fun p : Point => Euler.weight p.1) closedStrip := by
    refine (continuous_fst.mul (weight_cont.comp continuous_fst)).continuousOn.congr ?_
    intro p hp
    change Euler.weight p.1 = p.1 * weight p.1
    rcases hp.1.2.eq_or_lt with e|e
    · simp [Euler.weight,rho,weight,e]
    rw [weight_eq e]
    rfl
  intro p hp
  have hc := (h _ (mass_pos ha hp)).continuousAt.comp (base_cont ha).continuousAt
  exact ((hw p hp).mul hc.continuousWithinAt).mul
    (continuous_fst.sqrt.mul hv.continuous).continuousWithinAt

private theorem coeff_smooth (ha : Data A) (hv : ContDiff ℝ ∞ V)
    (h : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ P x) (p : Point) (hp : p ∈ strip) :
    ContDiffAt ℝ 1 (coeff A V P) p :=
  ((Euler.weight_smooth hp).mul
    ((h _ (mass_pos ha (strip_subset hp))).comp p (Euler.base_smooth ha hp)) |>.mul
    (Euler.var_smooth hv hp)).of_le (by simp)

private theorem frame_eq (ha : Data A) {p : Point} (hp : p ∈ strip) :
    Euler.frame (shape A) p = base A p := by
  simpa only [Euler.bend,zero_smul, add_zero,Euler.line_zero] using
    Euler.frame_bend ha (amp_smooth ha) hp 0

variable {a f : Function2} {t : ℝ}

theorem represents (ha : Data A) (hf : ContDiff ℝ ∞ f) (hs : Solves 1 f t A) :
    Represents A (force f t A) := by
  intro V hV
  have hv := hV.1
  let H : Point → ℝ := fun p => density p * force f t A p * component V p
  have hI : IntegrableOn H strip := by
    have hc : Continuous (force f t A) := by
      have h := (amp_smooth ha).continuous
      have hx : Continuous (height A) := (continuous_fst.mul continuous_snd).mul h
      have hy : Continuous (variation (amp A)) := continuous_fst.sqrt.mul h
      exact ((continuous_fst.sqrt.mul continuous_const).mul
        (hf.continuous.comp (continuous_fst.prodMk hx))).mul (continuous_const.add (hy.pow 2))
    have hj : Continuous (fun p : Point =>
        p.1 * weight p.1 * force f t A p * component V p) :=
      ((continuous_fst.mul (weight_cont.comp continuous_fst)).mul hc).mul
        (Force.component_continuous hv.continuous)
    have hi := hj.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc.prod isCompact_Icc : IsCompact closedStrip)
    apply (hi.mono_set strip_subset).congr_fun _ strip_measurable
    intro p hp
    simp only [H,CliffordGaussianGap.density_eq p hp]
  refine ⟨hI,?_⟩
  change (∫ p in strip, gradient A V p) = ∫ p in strip, H p
  rw [← sub_eq_zero,← integral_sub (gradient_int ha hv) hI]
  have hr : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ Euler.posR x :=
    fun _ h => (Euler.regularity h).1
  have hz : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ Euler.posZ x :=
    fun _ h => (Euler.regularity h).2
  refine Euler.integrate (coeff_smooth ha hv hr) (coeff_smooth ha hv hz)
    (coeff_cont ha hv hr) (coeff_cont ha hv hz) ((gradient_int ha hv).sub hI) ?_
  intro p hp
  have hR : Euler.radialFlux (coeff A V Euler.posR) =ᶠ[𝓝 p]
      Euler.fluxR (shape A) * variation V := by
    filter_upwards [Euler.region.openSet.eventually_mem hp] with q hq
    rw [Pi.mul_apply,(Euler.flux_eq _ _).1,frame_eq ha hq, mul_assoc]
    rfl
  have hZ : Euler.angularFlux (coeff A V Euler.posZ) =ᶠ[𝓝 p]
      Euler.fluxZ (shape A) * variation V := by
    filter_upwards [Euler.region.openSet.eventually_mem hp] with q hq
    rw [Pi.mul_apply,(Euler.flux_eq _ _).2,frame_eq ha hq, mul_assoc]
    rfl
  have hm : 0 < Euler.M (shape A) p := by
    rw [← Euler.mass_eq,frame_eq ha hp]
    exact mass_pos ha (strip_subset hp)
  have hpde : Euler.defect (shape A) p * variation V p = H p := by
    have h₀ : Amplitude A := ⟨ha.smooth,ha.even⟩
    have he := (Force.euler_eq h₀ ha h₀ (fun _ _ => .refl _ _) hp t 0 f).self_of_nhds
    simp only [Force.rest_zero hs 0 A A hp,Euler.bend,zero_smul,add_zero,Force.load,
      Force.track_eq,zero_mul] at he
    rw [he]
    simp only [H,force,height,component,CliffordGaussianGap.density,Euler.weight,variation,shape,amp]
    ring
  have hv' : Euler.vector (variation V) p = vel V p := (vel_eq hv hp.1.1).symm
  have hx := Euler.product hp.1.2 (shape_smooth ha p.1 p.2 hp.1.1) hm
    ((Euler.var_smooth hv hp).differentiableAt (by simp))
  rw [hpde,Euler.first_eq _ _ hm,frame_eq ha hp,hv'] at hx
  delta dr dt at hx ⊢
  rw [hR.fderiv_eq,hZ.fderiv_eq,hx,Submission.Lib.CliffordSecant.gradient,weight_eq hp.1.2]
  rfl

theorem global (ha : Amplitude A) (hm : Margins (1/100) A) (hf : ContDiff ℝ ∞ f)
    (hs : Solves 1 f t A) :
    ∃ B, Data B ∧ Margins (1/100) B ∧ Represents B (force f t B) ∧ EqOn B A domain := by
  have hc : LocalChart A := ⟨fun _ _ => .of_forall fun _ => ha.1.contDiffAt,ha.2,
    fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hb,hw,he⟩ := hc.with_window hm.window
  have heq : EqOn B A domain := fun p hp => (he p hp).self_of_nhds
  refine ⟨B,hb,⟨hb.even,?_,?_,?_,hw⟩,represents hb hf ?_,heq⟩
  · intro p hp
    rw [heq hp]
    exact hm.lower p hp
  · intro p hp
    have hh : time B =ᶠ[𝓝 p] time A :=
      (he p hp).mono fun q hq => congrArg (q.2 * ·) hq
    rw [dt,hh.fderiv_eq]
    exact hm.slope p hp
  · intro p hp
    rw [heq hp]
    exact hm.upper p hp
  intro p hp
  have h₂ := (Two.refl (ha.1.contDiffAt (x := p) |>.of_le (by simp))).congr (he p hp).symm
  exact (defect_congr h₂ 1 f t).trans (hs _ hp)

open Submission.Lib.CliffordAxisHardy (plain)

/-- The reflected test bounds the usual mass. The integrated angular
divergence also bounds the integral with the angular square removed. -/
theorem bounds (hr : Reference 1 a f)
    (hf : ∀ x ∈ domain, |f (chart a x)| ≤ 4/10^45)
    (ht : t ∈ Ioc (0:ℝ) 1) (ha : Amplitude A) (hm : Margins (1/100) A)
    (hs : Solves 1 f t A) :
    CliffordStripDrive.mass (A-a) ≤ (1100*(4/10^45)*(1-t))^2 ∧
    plain (A-a) ≤ 1.2e12*(4/10^45*(t-1))^2 ∧ (t = 1 → EqOn A a domain) := by
  have ma := (hr.room a hr.amplitude fun j _ y _ => by
    simp only [sub_self,norm_zero,CliffordStripDrive.allowance]; positivity).1
  obtain ⟨b,hb,mb,hi,eb⟩ := global hr.amplitude ma hr.smooth hr.start
  obtain ⟨B,hB,mB,hj,eB⟩ := global ha hm hr.smooth hs
  have he : EqOn (A-a) (B-b) domain := fun x hx => by simp only [Pi.sub_apply,eB hx,eb hx]
  have ht' : |t| ≤ 1 := (abs_of_pos ht.1).trans_le ht.2
  have h₀ (p : Point) (hp : p ∈ strip) : |f (p.1,height b p)| ≤ 4/10^45 := by
    rw [height,amp,eb (Cost.cone p hp)]
    exact hf _ (Cost.cone p hp)
  obtain ⟨_,hR⟩ := CliffordReflection.exists_reflection
  rw [Cost.agree he,CliffordSecantHardy.plain_congr he]
  refine ⟨?_,CliffordSecantHardy.path hr hb hB mb mB hi hj ht' h₀,?_⟩
  · have hu := hR.path hr hb hB mb.window mB.window hi hj ht' h₀
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hu
  · rintro rfl p hp
    exact (eB hp).symm.trans
      (((hR.unique hr hb hB mb.window mB.window hi hj ht' hp).symm).trans (eb hp))

end Submission.Obl.Clifford__gaussianProfile.Drive.Finite
