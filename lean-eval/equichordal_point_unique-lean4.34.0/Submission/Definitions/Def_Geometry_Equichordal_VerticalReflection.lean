import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal

namespace Geometry.Equichordal

/-- Orthogonal reflection in the vertical coordinate axis. -/
noncomputable def verticalReflection : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The underlying map of vertical reflection: `(x,y) ↦ (-x,y)`. -/
noncomputable def reflectVertical (p : Plane) : Plane := verticalReflection p

end Geometry.Equichordal
