-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Cell/Coordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.NormedBall
import Submission.DG.Topology.Attachment.Basic

set_option maxSynthPendingDepth 3


set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Topology
open Convexity.StdSimplex

namespace DifferentialGeometry.Cell


def stdSimplexClosedCellHomeomorph (n : ℕ) : coordinateSet ℝ (Fin (n + 1)) ≃ₜ ClosedCell n :=
  (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).symm).trans
    (Homeomorph.setCongr (t := {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1})
      (by ext x; change dist x 0 ≤ 1 ↔ ‖x‖ ≤ 1; rw [dist_zero_right]))


def stdSimplexCellBoundaryHomeomorph (n : ℕ) :
    DifferentialGeometry.Simplex.boundary (Fin (n + 1)) ≃ₜ CellBoundary n :=
  (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).symm).trans
    (Homeomorph.setCongr (t := {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1})
      (by ext x; change dist x 0 = 1 ↔ ‖x‖ = 1; rw [dist_zero_right]))


@[simp]
theorem stdSimplexCellBoundaryHomeomorph_inclusion (n : ℕ)
    (x : DifferentialGeometry.Simplex.boundary (Fin (n + 1))) :
    cellBoundaryInclusion n (stdSimplexCellBoundaryHomeomorph n x) =
      stdSimplexClosedCellHomeomorph n x.val := rfl

end DifferentialGeometry.Cell
