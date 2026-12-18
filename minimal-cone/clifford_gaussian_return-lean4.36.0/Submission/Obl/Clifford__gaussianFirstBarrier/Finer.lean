import Submission.Obl.Clifford__gaussianFirstBarrier.Exterior
import Submission.Obl.Clifford__gaussianFirstBarrier.Diminish

/-! # Pointwise precision of the prescribed graphs -/
open Set
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 jet dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape chart)
open Submission.Lib.CliffordTrialChart (Model X K in_band raw_eq)
open Submission.Lib.CliffordFixed (U F)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordAxisHardy (plain)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive

variable {a f A V : Function2} {t : ℝ} {p : Pair}

def thin : Band where
  R := fun _ => 4e-7
  Q := fun _ => 1e-7
  rad := continuous_const
  ang := continuous_const
  size := by
    intro q hq
    have hp : 0 ≤ q.1 := (abs_nonneg _).trans hq.1
    rw [abs_of_nonpos (sub_nonpos.mpr hq.2)]
    norm_num
    linarith

theorem narrow (h : thin.Fits V) (hp : p ∈ domain) : ‖fderiv ℝ V p‖ ≤ 5e-7 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  rw [show fderiv ℝ V p u = _ from CliffordTriangle.Cylinder.D_split V u p,Real.norm_eq_abs]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have h₁ : |u.1| ≤ ‖u‖ := by simp [← Real.norm_eq_abs,Prod.norm_def]
  have h₂ : |u.2| ≤ ‖u‖ := by simp [← Real.norm_eq_abs,Prod.norm_def]
  obtain ⟨hr,hq⟩ := h p hp
  apply (add_le_add (mul_le_mul h₁ hr (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul h₂ hq (abs_nonneg _) (norm_nonneg _))).trans_eq
  change ‖u‖ * 4e-7 + ‖u‖ * 1e-7 = _
  ring

structure Control (V : Function2) : Prop where
  inner : ∀ p ∈ domain, p.1 ≤ 0.98 → |V p| ≤ 8e-19
  middle : ∀ p ∈ domain, p.1 ∈ Icc 0.001 0.97 → |V p| ≤ 2.8e-21
  outer : ∀ p ∈ domain, p.1 ∈ Icc 0.9 0.98 → |V p| ≤ 2/10^20

theorem control (hV : Amplitude V) (hg : thin.Fits V) (hb : plain ((1/2:ℝ) • V) ≤ 4.8e-78) :
    Control V := by
  have hs : ContDiff ℝ ∞ ((1/2:ℝ) • V) := contDiff_const.smul hV.1
  have hd (q : Pair) (hq : q ∈ domain) : ‖fderiv ℝ ((1/2:ℝ) • V) q‖ ≤ 5e-7 := by
    rw [fderiv_const_smul (hV.1.differentiable (by simp) _),norm_smul,Real.norm_eq_abs]
    norm_num
    linarith [narrow hg hq]
  have he (q : Pair) : ‖((1/2:ℝ) • V) q‖ = (1/2:ℝ) * |V q| := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  constructor
  · intro q hq hr
    have hi := CliffordSecantHardy.core hs hq hd hb hr
    rw [he] at hi
    linarith
  · rintro ⟨r,q⟩ hq hr
    have hi := CliffordSecantHardy.middle hs hq hd hb hr
    rw [he] at hi
    linarith
  · rintro ⟨r,q⟩ hq hr
    have hi := CliffordSecantHardy.outer hs hq hd hb hr
    rw [he] at hi
    linarith

structure Prepared (a f A : Function2) (t : ℝ) : Prop where
  sharp : Sharp a
  seed : Seed a f
  model : Model U a
  param : t ∈ Ioc (0:ℝ) 1
  amp : Amplitude A
  margin : Margins (1/100) A
  eqn : Solves 1 f t A
  fits : thin.Fits (A-a)
  small : Control (A-a)
  shape_error : ∀ r ∈ Icc (0.9:ℝ) 1, ∀ z ∈ Icc (-1:ℝ) 1,
    |(shape A-shape a) (r,z)| ≤ 5e-18

theorem prepare (h : ∀ p ∈ domain, |f (chart a p)| ≤ 4/10^45) (hk : Sharp a) (ha : Seed a f) (hm : Model U a)
    (ht : t ∈ Ioc (0:ℝ) 1) (hA : Amplitude A) (hg : thin.Fits (A-a)) (hs : Solves 1 f t A)
    (hmass : mass (A-a) ≤ 7/10^68) : Prepared a f A t := by
  have hV := Band.difference ha.amplitude hA
  have hv (q : Pair) (hq : q ∈ domain) := (thin.value hV hg hmass hq).le
  have he : Meets (thin.tube a) A := by
    intro q hq
    have ef := hg q hq
    rw [dr,dt,fderiv_sub (hA.1.differentiable (by simp) _) (ha.amplitude.1.differentiable (by simp) _)]
      at ef
    exact ⟨hv q hq,ef⟩
  have h₀ := (thin.range hk ha.amplitude (thin.initial a)).1
  have h₁ := (thin.range hk hA he).1
  have hb := Secant.half (reference ha) (fun p hp =>
    (h _ (Submission.Obl.Clifford__gaussianDriveEnergy.Force.physical_mem hp)).trans (by norm_num)) h₀ hA hs h₁ ht
  have hc := control hV hg hb
  refine ⟨hk,ha,hm,ht,hA,h₁,hs,hg,hc,fun r hr z hz => ?_⟩
  exact (Outer.diminish hk ha (Rim.verified hm) ht hA h₁ hs hv hc.outer hr hz).trans (by norm_num)

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive
