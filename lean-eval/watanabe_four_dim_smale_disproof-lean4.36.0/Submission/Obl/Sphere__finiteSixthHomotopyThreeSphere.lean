import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Tower

/-- The sixth homotopy group of the unit three-sphere is finite at every basepoint. -/
theorem Submission.Sphere.finiteSixthHomotopyThreeSphere :
    ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Finite (HomotopyGroup.Pi 6 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) :=
  Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.finite_sixth_by_tower
