-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Potential/DensityInverse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

set_option maxSynthPendingDepth 3


set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {M : Type*}

theorem potential_density (n : ℕ) {tau : ℝ} (htau : 0 < tau) (f : M → ℝ) :
    perelmanPotential n tau (perelmanDensity n tau f) = f := by
  funext x
  have hpref := (prefactor_pos n htau).ne'
  simp only [perelmanPotential, perelmanDensity]
  rw [mul_div_cancel_left₀ _ hpref, Real.log_exp, neg_neg]

theorem perelmanDensity_injective (n : ℕ) {tau : ℝ} (htau : 0 < tau) :
    Function.Injective (perelmanDensity (M := M) n tau) := by
  intro f g h
  have hh := congrArg (perelmanPotential n tau) h
  simpa only [potential_density n htau] using hh

end DifferentialGeometry.PDE.RicciFlow.Entropy
