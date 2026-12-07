import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal

/-- The complex two-center map, with the right-center flip performed first. -/
noncomputable def complexTdyn (b : ℝ) (z : AffinePoint) : AffinePoint :=
  complexEndpointFlip (axisPoint (-b)) (complexEndpointFlip (axisPoint b) z)

/-- The reverse-order complex two-center map. -/
noncomputable def complexTdynInv (b : ℝ) : AffinePoint → AffinePoint :=
  complexTdyn (-b)

/-- The real domain of the reverse-order two-center map. -/
def inverseDynDomain (b : ℝ) : Set Plane := dynDomain (-b)

end Geometry.Equichordal
