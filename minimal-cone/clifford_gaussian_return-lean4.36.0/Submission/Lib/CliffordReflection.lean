import Submission.Lib.CliffordReflection.Prescription
import Submission.Lib.CliffordReflection.Core
import Submission.Lib.CliffordGaussianLower
import Submission.Lib.CliffordWindowSeed

/-! # One test transformation along every Gaussian secant

The common constraints supply a fixed positive subspace, complementary to
the fixed negative plane. Reflecting in this splitting gives a single
coercive test throughout the window. See `Reflects.path` for a finite
difference bound along the prescribed family and `Core` for conversion
to derivative bounds. -/

open MeasureTheory
open Submission.Lib.CliffordWindow (strip rho)
open Submission.Lib.CliffordGaussianGap (N density)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordReflection

theorem exists_reflection : ∃ R, Reflects R := by
  obtain ⟨A,ha,hw⟩ := Submission.Lib.CliffordWindowSeed.compatible
  obtain ⟨obs,h⟩ := Submission.Lib.CliffordGaussianLower.Margin.constrained
  apply reflects_of_common ha hw (obs := obs)
  intro B hb wb F hf ho
  have e : N F = ∫ p in strip, p.1^2*rho p.1*(p.2*F p)^2 := by
    delta N density
    apply setIntegral_congr_fun Submission.Lib.CliffordEnergy.strip_measurable
    intro p _
    dsimp only
    ring
  rw [e]
  exact h B hb wb F hf.1 hf.2 ho

end Submission.Lib.CliffordReflection
