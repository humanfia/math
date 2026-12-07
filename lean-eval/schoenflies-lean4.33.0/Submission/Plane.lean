import Mathlib

namespace Submission

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev UnitSphere := Metric.sphere (0 : Plane) 1

abbrev ClosedUnitDisk := Metric.closedBall (0 : Plane) 1

abbrev ClosedUnitExterior := (Metric.ball (0 : Plane) 1)ᶜ

end Submission
