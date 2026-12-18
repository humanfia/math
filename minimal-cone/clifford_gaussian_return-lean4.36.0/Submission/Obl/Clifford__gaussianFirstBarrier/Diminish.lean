import Submission.Lib.CliffordSecantHardy
import Submission.Obl.Clifford__gaussianSecantValues.Weak

/-! # A secant estimate directly on two classical prescribed graphs

Use the weak formulations on smooth extensions of both graphs. The prescribed
values on the trial strip then bound the squared norm of half the difference.
-/
open Set
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude Solves Reference)
open Submission.Lib.CliffordWindow (strip)
open Submission.Lib.CliffordEnergy (amp)
open Submission.Lib.CliffordReflection (height)
open Submission.Lib.CliffordAxisHardy (plain)
open Submission.Lib.CliffordSecantHardy (path plain_congr)
open Submission.Obl.Clifford__gaussianDriveEnergy.Force (physical_mem)
open Submission.Obl.Clifford__gaussianSecantValues (extend_solution)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Secant

variable {A a f : Function2} {t : ℝ}

def Precise (a f : Function2) : Prop := ∀ p ∈ strip, |f (p.1,height a p)| ≤ 4e-45

theorem half (h : Reference 1 a f) (h₀ : Precise a f) (ma : Margins (1/100) a)
    (hA : Amplitude A) (hs : Solves 1 f t A) (hm : Margins (1/100) A)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    plain ((1/2:ℝ) • (A-a)) ≤ 4.8e-78 := by
  obtain ⟨b,hb,mb,hi,eb⟩ := extend_solution h.smooth h.amplitude ma h.start
  obtain ⟨B,hB,mB,hj,eB⟩ := extend_solution h.smooth hA hm hs
  have hp : Precise b f := by
    intro q hq
    have e : amp b q = amp a q := eb (physical_mem hq)
    rw [height,e]
    exact h₀ q hq
  have ee : EqOn (B-b) (A-a) domain := fun q hq => congrArg₂ (·-·) (eB hq) (eb hq)
  rw [CliffordSecantHardy.plain_smul,← plain_congr ee]
  have hh := path h hb hB mb mB hi hj (by rw [abs_of_pos ht.1]; exact ht.2) hp
  have ht' : (t-1)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  rw [mul_pow] at hh
  linarith

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Secant
