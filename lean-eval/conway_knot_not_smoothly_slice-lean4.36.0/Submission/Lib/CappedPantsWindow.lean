-- Adapted from: here:o086
import Submission.Lib.KnotTrace

/-! Parameter sets for a thickened annulus after capping the stationary pants cuff. -/

namespace Submission.Lib.CappedPantsWindow

open Submission.Lib.KnotTrace

/-- Planar position, transverse height in the pants chart, and inward floor depth. -/
abbrev Point := (Plane × ℝ) × ℝ

/-- The filled planar region, thickened in both transverse coordinates. -/
def domain : Set Point :=
  {p | |p.1.2| < 1 / 4 ∧ p.2 ∈ Set.Ioo 0 2 ∧
    radius p.1.1 < 9 / 2 ∧ 1 / 2 < radius (p.1.1 - (-2, 0))}

/-- Closed bounds for the support of the cuff motion, including the depth-zero face. -/
def box : Set Point :=
  {p | |p.1.2| ≤ 1 / 8 ∧ |p.2| ≤ 3 / 2 ∧
    radius p.1.1 ≤ 17 / 4 ∧ 3 / 4 ≤ radius (p.1.1 - (-2, 0))}

end Submission.Lib.CappedPantsWindow
