import ChallengeDeps

open LeanEval.Geometry.Equichordal

namespace Geometry.Equichordal

/-- The punctured open unit ball on which a unit chord can be reversed. -/
def flipDomain (O : Plane) : Set Plane :=
  {X | 0 < ‖X - O‖ ∧ ‖X - O‖ < 1}

/-- The point one unit from `X` on the ray from `X` toward `O`. -/
noncomputable def endpointFlip (O X : Plane) : Plane :=
  X - ‖X - O‖⁻¹ • (X - O)

/-- The candidate derivative of the unit-chord endpoint flip. -/
noncomputable def endpointFlipDerivative (O X : Plane) : Plane →L[ℝ] Plane :=
  ContinuousLinearMap.id ℝ Plane -
    (‖X - O‖⁻¹ • ContinuousLinearMap.id ℝ Plane) +
    ((‖X - O‖ ^ 3)⁻¹ • ((innerSL ℝ (X - O)).smulRight (X - O)))

end Geometry.Equichordal
