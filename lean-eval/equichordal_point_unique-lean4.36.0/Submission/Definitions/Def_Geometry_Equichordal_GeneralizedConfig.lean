import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal Metric Set

noncomputable def planeComplexIso : Plane ≃ₗᵢ[ℝ] ℂ :=
  (Complex.orthonormalBasisOneI.repr).symm

structure GeneralizedConfig where
  K : Set Plane
  b : ℝ
  b_pos : 0 < b
  b_lt_half : b < 1 / 2
  compact_K : IsCompact K
  convex_K : Convex ℝ K
  interior_nonempty : (interior K).Nonempty
  chord_left : HasChordLength K (axisPoint (-b)) 1
  chord_right : HasChordLength K (axisPoint b) 1
  frontierEquiv : sphere (0 : Plane) 1 ≃ₜ frontier K

end Geometry.Equichordal
