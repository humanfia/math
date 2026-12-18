import Submission.Obl.Clifford__gaussianProfile.Residual
import Submission.Lib.CliffordTrialSlope

/-! # Assemble the sharp model from the radial chart and the trial estimates -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 jet dr dt)
open Submission.Lib.CliffordStripSeed (raw)
open Submission.Lib.CliffordStripDrive (Bound)
open Submission.Lib.CliffordThinTrial (Sharp collar around)
open Submission.Lib.CliffordEllipse.Ellipse (OnTriangle restrict)
open Submission.Lib.CliffordTrialChart (Model X Charts weight raw_eq)
open Submission.Lib.CliffordFixed (U F)
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
open Submission.Lib.CliffordTriangle.Triangle (time)
open Submission.Clifford (trialComplexBound trialGrowth trialWeight)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth)
open Submission.Obl.Clifford__trialComplexBound.RadialChart (height_formula)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

theorem trial_sharp (h : ∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 →
    |z * polynomial s (z^2) (jet F (s,z^2))| ≤ 2/10^46)
    (hc : Charts) {a : Function2} (ha : Model U a)
    (ht : (∀ p ∈ collar, 1 + |dr (time a) p| ≤ 2 * dt (time a) p) ∧
      (∀ p ∈ collar, ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
        ‖iteratedFDeriv ℝ (j+1) (time a) p‖ ≤ 1000^j) ∧ Bound a (10^9-100)) :
    Sharp a := by
  have hm : CliffordJetWindow.Matches a F := by
    intro s hs z hz
    rw [CliffordTrialSlope.radius_eq hs]
    exact (height_formula ha (CliffordTrialSlope.Slope.inside ⟨hs.1.le,hs.2⟩ hz)
      hs.1).self_of_nhds
  obtain ⟨hv,hu⟩ := CliffordJetWindow.estimates ha.amplitude
    (fixed_smooth.2.2.differentiable (by simp)) trialGrowth.1 hm
  obtain ⟨hs,hw⟩ := trialWeight trialGrowth a ha
  refine ⟨ha.amplitude,ht.1,ht.2.1,hu,ht.2.2,hv,hs,?_⟩
  obtain ⟨L,hL,P,hd,hP,he,hn⟩ := trialComplexBound trialGrowth.2
  have hr : OnTriangle P (2/10^46) := by
    intro s y hy h₁
    have h₀ := (abs_nonneg _).trans hy
    obtain ⟨z,hz,rfl⟩ := angular_parameter hy
    exact (he s z h₀ h₁ hz).trans_le (h s z h₀ h₁ hz)
  intro x hx
  obtain ⟨p,hp,rfl,hX,Y,hY,hXY,hj⟩ := hc x hx
  have hf : ∀ᶠ z in 𝓝 (X p), ContDiffAt ℝ ∞ (fun q => raw a (0,q)) z :=
    by filter_upwards [around.mem_nhds hx] with z hz using hs z hz
  have hfX : (fun q => raw a (0,q)) ∘ X =ᶠ[𝓝 p] fun z => restrict P z * weight a z := by
    filter_upwards [isOpen_interior.mem_nhds hp] with z hz
    rw [Function.comp_apply,hn a ha _ hz,raw_eq (a := a) (interior_subset hz) (hw _ hz).1]
  refine CliffordJetTransport.transport (interior_subset hp) hL (by norm_num)
    (N := 1700/3) (by norm_num) hd hr hP hX hY hXY hj (hw p hp).2.1
    (hw p hp).2.2 hf hfX (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  rw [show (1700:ℝ)/3*(3/100) = (↑(17:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  linarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 17]

end Submission.Obl.Clifford__gaussianProfile.Drive
