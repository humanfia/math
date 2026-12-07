import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal

namespace Geometry.Equichordal

/-- The point with Cartesian coordinates `(x, 0)`. -/
noncomputable def axisPoint (x : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, 0]

/-- Domain for successive unit-chord flips about `(b,0)` and `(-b,0)`. -/
def dynDomain (b : ℝ) : Set Plane :=
  {X | X ∈ flipDomain (axisPoint b) ∧
    endpointFlip (axisPoint b) X ∈ flipDomain (axisPoint (-b))}

/-- The two-center unit-chord endpoint map, with the right flip performed first. -/
noncomputable def tdynFormula (b : ℝ) (X : Plane) : Plane :=
  endpointFlip (axisPoint (-b)) (endpointFlip (axisPoint b) X)

end Geometry.Equichordal
