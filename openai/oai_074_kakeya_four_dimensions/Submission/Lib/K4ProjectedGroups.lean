import Submission.Lib.K4ProjectedGroups.LineSignal
import Submission.Lib.K4ProjectedGroups.ScalarOnSet
import Submission.Lib.K4ProjectedGroups.BandCover
import Submission.Lib.K4ProjectedGroups.GroupCaps
import Submission.Lib.K4ProjectedGroups.FrozenGroupCap
import Submission.Lib.K4ProjectedGroups.SheetElimination
import Submission.Lib.K4ProjectedGroups.BinCrossings
import Submission.Lib.K4ProjectedGroups.RootPerturbation
import Submission.Lib.K4ProjectedGroups.BadWindows
import Submission.Lib.K4ProjectedGroups.SheetBranches
import Submission.Lib.K4ProjectedGroups.PiecewiseWindows

/-!
# Projected groups (paper Section 8.2)

Tools for applying the scalar mesh projection to the projected groups of a prepared
finite-narrowness parent (the frozen candidate model of o107's children):
* `LineSignal`: the native signal `sig P b t = eval (point b t) P` is an explicit quadratic in
  time with continuous coefficients `sc0, sc1, sc2`, bounded by the sup of the signal.
* `ScalarOnSet`: `ScalarMeshProjection` (verbatim frozen statement) applied to a measurable set
  of lines with the prior conditioned on it; masses unnormalized.
* `BandCover`: a moving band of the base meets few cap cells (`band_measure_le`).
* `GroupCaps`: groups (`InGroup`: bins of `b 3, b 0` at `χ`, of `b 1, b 4` at `g`), the
  normalized transverse coordinate `groupY`, `group_cap`, `groupCellCount_le`.
* `FrozenGroupCap`: `frozen_group_cap`, the group cap from the frozen joint cap.
* `SheetElimination`: eliminating the hidden variable between two sheet polynomials
  `A + B W + C W²` along a line (degree ≤ 4 eliminants, both for `C ≠ 0` and `C = 0`).
* `BinCrossings`: (cell, bin) pairs met by a continuous function on an interval ≤ #cells +
  m · #bins when each bin boundary is hit ≤ m times.
* `RootPerturbation`: approximate root of a hidden quadratic → exact root nearby on the same
  branch (low curvature) or near the vertex `-B/(2C)` (high curvature).
* `BadWindows`: points whose w-window oscillates by more than `a` lie within `w` of level hits;
  their measure is ≤ 2w per hit.
* `SheetBranches`: the root branches `W± = (-B ± √Δ)/(2C)` of a hidden quadratic along a line,
  their hidden derivatives `±√Δ`, identification of a root by its derivative sign, and a second
  sheet polynomial on a branch as `U ± V √Δ`.
* `PiecewiseWindows`: oscillating windows of a function cut into finitely many pieces lie near
  the cuts or inside a piece's own oscillating set; cut neighbourhoods have measure ≤ 2w each.
These are the pieces of the support count of Scalar for projected groups (see x0701's notes
on o200: per-label regularity of the native signal on the hidden sheet).

Adapted from: here:o200 (session x0701's files on branch x0701 of o200).
-/
