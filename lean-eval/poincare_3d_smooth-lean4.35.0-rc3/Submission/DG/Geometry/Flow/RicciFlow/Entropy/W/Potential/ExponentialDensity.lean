-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Potential/ExponentialDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

set_option maxSynthPendingDepth 3


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {M : Type*}

theorem perelmanDensity_eq_exp_log (n : ℕ) {t : ℝ} (ht : 0 < t) (f : M → ℝ) :
    perelmanDensity n t f = fun x =>
      Real.exp (-f x - (n : ℝ) / 2 * Real.log t - (n : ℝ) / 2 * Real.log (4 * Real.pi)) := by
  funext x
  change perelmanDensityPrefactor n t * Real.exp (-f x) = _
  rw [← Real.exp_log (prefactor_pos n ht), ← Real.exp_add, log_prefactor n ht,
    Real.log_mul (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht.ne']
  congr 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
