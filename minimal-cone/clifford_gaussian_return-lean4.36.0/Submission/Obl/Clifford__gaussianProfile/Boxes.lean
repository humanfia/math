import Submission.Obl.Clifford__gaussianProfile.First
import Submission.Obl.Clifford__gaussianProfile.Finite

/-! # Bounds on three regions from the integral without the angular weight -/
open Set
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordAxisHardy (plain)
open Submission.Lib.CliffordAngular.Angular (Function2)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive.Samples

variable {V : Function2} {b : Band} {t : ℝ}

/-- The derivative cap for V/22 is the one in the Hardy rectangle estimates. -/
theorem values (hv : Amplitude V) (hf : b.Fits V) (ht : t ∈ Ioc (0:ℝ) 1)
    (hd : plain V ≤ 1.2e12*(4/10^45*(t-1))^2) (p) (hp : p ∈ domain) :
    (p.1 ≤ 0.98 → |V p| ≤ 9/10^18) ∧
    (p.1 ∈ Icc 0.001 0.97 → |V p| ≤ 31/10^21) ∧
    (p.1 ∈ Icc 0.9 0.98 → |V p| ≤ 22/10^20) := by
  let U := (1/22:ℝ) • V
  have hU : ContDiff ℝ ∞ U := contDiff_const.smul hv.1
  have hD (x) (hx : x ∈ domain) : ‖fderiv ℝ U x‖ ≤ 5e-7 := by
    unfold U
    rw [fderiv_const_smul (hv.1.differentiable (by simp) x),norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/22)]
    linarith only [b.gradient hf hx]
  have hP : plain U ≤ 4.8e-78 := by
    rw [CliffordSecantHardy.plain_smul]
    have h : (t-1)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    linarith only [hd,h]
  have he : ‖U p‖ = (1/22:ℝ) * |V p| := by
    rw [show U p = (1/22:ℝ) * V p from rfl,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 1/22)]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · linarith only [he,CliffordSecantHardy.core hU hp hD hP h]
  · linarith only [he,CliffordSecantHardy.middle hU hp hD hP h]
  · linarith only [he,CliffordSecantHardy.outer hU hp hD hP h]

end Submission.Obl.Clifford__gaussianProfile.Drive.Samples
