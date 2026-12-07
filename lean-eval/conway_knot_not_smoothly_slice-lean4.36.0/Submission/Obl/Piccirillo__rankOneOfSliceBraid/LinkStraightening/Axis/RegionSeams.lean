-- Adapted from this LOT tree, o154 at 3c63de7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RegionSeams.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileBodies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

/-- Every common point of distinct selected tiles belongs to a closed seam
joining exactly those two tiles. -/
def intersectsAlongSeams (r : D.Region) : Prop :=
  ∀ u v, D.region u = r → D.region v = r → u ≠ v → ∀ x ∈ D.tileBody u ∩ D.tileBody v,
    ∃ g : D.GluedSeam, s(D.side g false,D.side g true) = s(u,v) ∧ x ∈ D.closedSeam g.1.val g.2

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
