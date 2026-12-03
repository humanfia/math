/- Adapted from: here:o267
   Actual chart and strip interfaces, independent of a frozen path problem.
   Boolean rules/floor formats and affine preimages are imported from accepted
   K4ScalarCoreTools and K4ChartLifting, rather than copied from obligations. -/
import Submission.Lib.K4PotentialPlaneMenus
import Submission.Lib.K4ScalarCoreTools.Finalization.Format
import Submission.Lib.K4ScalarSwitching.PolynomialDegree
import Submission.Lib.K4XInterface.Outputs

namespace Submission.Lib.K4PotentialStripAtlas

noncomputable section

abbrev Line := Submission.Lib.K4PotentialPlaneMenus.Line
abbrev Event := Submission.Lib.K4PotentialPlaneMenus.Event
abbrev Plane := Submission.Lib.K4PotentialPlaneMenus.Plane
abbrev Base := Submission.Lib.K4PotentialPlaneMenus.Base
abbrev Quad := Submission.Lib.K4PotentialPlaneMenus.Quad
abbrev Observation := Submission.Lib.K4PotentialPlaneMenus.Observation
abbrev point := Submission.Lib.K4PotentialPlaneMenus.point
abbrev observe := Submission.Lib.K4PotentialPlaneMenus.observe
abbrev horizontal := fun (l : Line) (t : ℝ) =>
  (WithLp.toLp 2 ![(point l t) 1, (point l t) 2] : Plane)

open Set MvPolynomial
open Submission.Lib.K4XInterface

/-- The accepted affine format preimage, in the exact legacy degree form. -/
theorem affine_format_preimage {n m D : ℕ} {H : ℝ} {S : Set (Fin n → ℝ)}
    (hS : gfmt n H D S) (f : Fin n → MvPolynomial (Fin m) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) :
    gfmt m H (1 * D) ((fun x i => MvPolynomial.eval x (f i)) ⁻¹' S) := by
  simpa only [one_mul, Submission.Lib.K4ChartLifting.Fmt, gfmt, Set.preimage]
    using Submission.Lib.K4ChartLifting.Fmt.preimage hS f hf

end
end Submission.Lib.K4PotentialStripAtlas
