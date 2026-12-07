import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering

namespace Geometry.Equichordal

/-- Homogeneous target of an affine source with its signed radial root. -/
def affineProjectiveRootVector (b : ℂ) (p : ℂ × ℂ) (r : ℂ) : Fin 3 → ℂ :=
  ![(p.1 - b) - p.1 * r, p.2 * (1 - r), r]

end Geometry.Equichordal
