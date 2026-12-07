import Mathlib.Topology.Path

/-! # The based path model of a homotopy fiber -/

namespace Submission.Lib.PathFiber

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point of the domain and a path from its image to the chosen target point.
The subtype inherits the product topology, with the compact-open topology on paths. -/
abbrev Space (f : C(X, Y)) (y : Y) :=
  {z : X × C(unitInterval, Y) // z.2 0 = f z.1 ∧ z.2 1 = y}

/-- The constant path gives a basepoint in the homotopy fiber over the image of `x`. -/
def basepoint (f : C(X, Y)) (x : X) : Space f (f x) :=
  ⟨(x, ContinuousMap.const _ (f x)), rfl, rfl⟩

end Submission.Lib.PathFiber
