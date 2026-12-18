import Submission.Lib.CliffordReflection.Prescription
import Submission.Obl.Clifford__gaussianDriveEnergy.Weak

/-! # The first variation with a nonzero prescribed curvature

Use the Euler product rule and integrate the two fluxes with their vanishing
normal factors. This extends the flux argument of o050 (stripCoincidence/Stationary).
The pointwise source is the value at zero of the family
in the driven energy formula.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow (strip variation rho)
open Submission.Lib.CliffordWindowChart (LocalChart)
open Submission.Lib.CliffordTriangle.Triangle (Data shape shape_smooth time)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude Solves)
open Submission.Lib.CliffordGaussianGap (density component drive)
open Submission.Lib.CliffordReflection (Represents force height)
open Submission.Lib.CliffordSecant (gradient gradient_int)
open Submission.Obl.Clifford__triangleKernelEnergy
open Submission.Obl.Clifford__gaussianDriveEnergy

namespace Submission.Obl.Clifford__gaussianSecantValues

variable {A B V f : Function2} {t : ℝ}

/-- Integration by parts with an integrable right hand side. -/
theorem first_variation (hb : Data B) (hv : ContDiff ℝ ∞ V)
    {g : Function2} (hi : IntegrableOn g strip)
    (hg : ∀ p ∈ strip, Euler.defect (shape B) p * variation V p = g p) :
    (∫ p in strip, gradient B V p) = ∫ p in strip, g p := by
  let flux (P : Space → ℝ) (p : Point) :=
    Euler.weight p.1 * P (base B p) * variation V p
  have reg (P : Space → ℝ) (hP : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ P x) :
      (∀ p ∈ strip, ContDiffAt ℝ 1 (flux P) p) ∧ ContinuousOn (flux P) closedStrip := by
    constructor
    · intro p hp
      have h := (hP _ (mass_pos hb (strip_subset hp))).comp p (Euler.base_smooth hb hp)
      exact (((Euler.weight_smooth hp).mul h).mul (Euler.var_smooth hv hp)).of_le (by simp)
    have hw : ContinuousOn (fun p : Point => Euler.weight p.1) closedStrip := by
      apply (continuous_fst.mul (weight_cont.comp continuous_fst)).continuousOn.congr
      intro p hp
      change Euler.weight p.1 = p.1 * weight p.1
      rcases hp.1.2.lt_or_eq with h|h
      · rw [weight_eq h]; rfl
      · simp [Euler.weight,h,weight,rho]
    have hc : ContinuousOn (fun p => P (base B p)) closedStrip := fun p hp =>
      ((hP _ (mass_pos hb hp)).continuousAt.comp (base_cont hb).continuousAt).continuousWithinAt
    exact (hw.mul hc).mul (continuous_fst.sqrt.mul hv.continuous).continuousOn
  obtain ⟨hr,cr⟩ := reg Euler.posR fun _ hx => (Euler.regularity hx).1
  obtain ⟨hz,cz⟩ := reg Euler.posZ fun _ hx => (Euler.regularity hx).2
  have hframe (p : Point) (hp : p ∈ strip) : Euler.frame (shape B) p = base B p := by
    rw [base,vel_eq (amp_smooth hb) hp.1.1]
    rfl
  rw [← sub_eq_zero,← integral_sub (gradient_int hb hv) hi]
  refine Euler.integrate hr hz cr cz ((gradient_int hb hv).sub hi) ?_
  intro p hp
  have hR : Euler.radialFlux (flux Euler.posR) =ᶠ[𝓝 p] Euler.fluxR (shape B) * variation V := by
    filter_upwards [Euler.region.openSet.mem_nhds hp] with q hq
    rw [Pi.mul_apply,(Euler.flux_eq _ _).1,hframe _ hq,mul_assoc]
    rfl
  have hZ : Euler.angularFlux (flux Euler.posZ) =ᶠ[𝓝 p] Euler.fluxZ (shape B) * variation V := by
    filter_upwards [Euler.region.openSet.mem_nhds hp] with q hq
    rw [Pi.mul_apply,(Euler.flux_eq _ _).2,hframe _ hq,mul_assoc]
    rfl
  have hm : 0 < Euler.M (shape B) p := by
    rw [← Euler.mass_eq,hframe p hp]
    exact mass_pos hb (strip_subset hp)
  have hprod := Euler.product hp.1.2 (shape_smooth hb p.1 p.2 hp.1.1) hm
    ((Euler.var_smooth hv hp).differentiableAt (by simp))
  have hfirst : Euler.first (shape B) (variation V) p = gradient B V p := by
    rw [Euler.first_eq _ _ hm,hframe p hp,Submission.Lib.CliffordSecant.gradient,weight_eq hp.1.2,vel_eq hv hp.1.1]
    rfl
  rw [hfirst,hg p hp] at hprod
  unfold dr dt
  rw [hR.fderiv_eq,hZ.fderiv_eq]
  exact hprod

/-- The prescription gives the weak equation for any extension which agrees
with the solution in a neighborhood of each point of the triangle. -/
theorem prescribed (hf : ContDiff ℝ ∞ f) (ha : Amplitude A) (hs : Solves 1 f t A)
    (hb : Data B) (he : ∀ q ∈ domain, B =ᶠ[𝓝 q] A) : Represents B (force f t B) := by
  intro V hv
  have hi : IntegrableOn (fun p => density p * force f t B p * component V p) strip := by
    have hB : Amplitude B := ⟨hb.smooth,hb.even⟩
    refine (Force.source_integrable hf hB hB hv.1 t 0).congr_fun ?_ strip_measurable
    intro p _
    simp only [drive,force,height,zero_mul,add_zero]
    ring
  refine ⟨hi,first_variation hb hv.1 hi ?_⟩
  intro p hp
  have h := (Force.euler_eq ha hb ha he hp t 0 f).self_of_nhds
  simp only [Euler.bend,zero_smul,add_zero,Force.rest_zero hs 0 B A hp,
    Force.load,Force.track_eq,zero_mul] at h
  have hval : amp B p = amp A p := (he _ (Force.physical_mem hp)).self_of_nhds
  rw [h]
  change Euler.weight p.1 * p.2 * (1 + variation (amp B) p ^ 2) *
    (t * √p.1 * f (p.1,p.1*p.2*amp A p)) * variation V p = _
  simp only [force,height,← hval,component,variation,Euler.weight,density]
  ring

theorem extend_solution (hf : ContDiff ℝ ∞ f) (ha : Amplitude A)
    (hm : Margins (1/100) A) (hs : Solves 1 f t A) :
    ∃ B, Data B ∧ Margins (1/100) B ∧ Represents B (force f t B) ∧ EqOn B A domain := by
  have hc : LocalChart A :=
    ⟨fun _ _ => Eventually.of_forall fun _ => ha.1.contDiffAt,ha.2,
      fun p hp => lt_of_lt_of_le (by norm_num) (hm.slope p hp)⟩
  obtain ⟨B,hb,hw,he⟩ := hc.with_window hm.window
  have eq : EqOn B A domain := fun _ hp => (he _ hp).self_of_nhds
  refine ⟨B,hb,⟨hb.even,?_,?_,?_,hw⟩,prescribed hf ha hs hb he,eq⟩
  · intro p hp
    rw [eq hp]
    exact hm.lower p hp
  · intro p hp
    have ht : time B =ᶠ[𝓝 p] time A := by
      filter_upwards [he p hp] with q hq using congrArg (q.2 * ·) hq
    rw [dt,ht.fderiv_eq]
    exact hm.slope p hp
  · intro p hp
    rw [eq hp]
    exact hm.upper p hp

end Submission.Obl.Clifford__gaussianSecantValues
