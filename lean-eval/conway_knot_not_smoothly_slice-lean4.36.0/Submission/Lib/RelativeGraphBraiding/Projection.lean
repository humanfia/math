-- Adapted from: here:o004
import Submission.Lib.KnotTrace

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory
open Submission.Lib.KnotTrace (Plane)

/-- Cartesian projection onto the first two coordinates, as in this tree's
o074 file Submission/Obl/Piccirillo__axialMarkingOfPiercedTriangle/Triangle.lean. -/
noncomputable def horizontal : R3 →L[ℝ] Plane :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

end Submission.Lib.RelativeGraphBraiding
