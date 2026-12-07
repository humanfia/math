-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.External.DeGiorgi.SobolevSpace.WeakDerivatives
import Submission.DG.Analysis.Integration.Integral.LocalIntegrationByParts

set_option maxSynthPendingDepth 3


noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasWeakPartialDeriv_of_contDiffOn
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) f Ω := by
  intro φ hφ hφc hφs
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hΩ hf
    (hφ.of_le (by simp)) hφc hφs (EuclideanSpace.single i 1)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
