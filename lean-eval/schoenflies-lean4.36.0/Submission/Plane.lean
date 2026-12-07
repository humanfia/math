import Mathlib

noncomputable section

namespace Submission

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev UnitSphere := Metric.sphere (0 : Plane) 1

noncomputable abbrev ClosedUnitDisk := Metric.closedBall (0 : Plane) 1

noncomputable abbrev ClosedUnitExterior := (Metric.ball (0 : Plane) 1)ᶜ

end Submission
