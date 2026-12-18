import Submission.Lib.CliffordSecant
import Submission.Lib.CliffordGaussianLower.Margin.Lower

/-! # Gaussian energy after two fixed angular observations

Adapted from: here:o022

Theorem `Margin.constrained` controls the full weighted strip norm uniformly
in all smooth profiles in the window. The proof retains a quantitative
margin on every cell of the angular flux calculation. -/

open MeasureTheory
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordWindow (strip rho energy Window)
open Submission.Lib.CliffordSecant (Test)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower

/-- Same estimate with the Gaussian density factored out. -/
theorem lower {A : Function2} (ha : Data A) (hw : Window A) :
    ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ F, Test F → obs F = 0 →
      1/100 * (∫ p in strip, (p.1*rho p.1)*p.1*(p.2*F p)^2) ≤ energy A F := by
  obtain ⟨obs,h⟩ := Margin.constrained
  refine ⟨obs,fun F hf ho => ?_⟩
  have he (p : ℝ × ℝ) : p.1*rho p.1*p.1 = p.1^2*rho p.1 := by ring
  simp only [he,one_div,inv_mul_eq_div]
  exact h A ha hw F hf.1 hf.2 ho

end Submission.Lib.CliffordGaussianLower
