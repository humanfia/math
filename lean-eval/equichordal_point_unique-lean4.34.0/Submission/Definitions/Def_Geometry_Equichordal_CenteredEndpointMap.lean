import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal

namespace Geometry.Equichordal

/-- The endpoint flip followed by central inversion about the origin. -/
noncomputable def centeredEndpointMap (O X : Plane) : Plane :=
  -endpointFlip O X

/-- The principal-square-root complexification of the centered endpoint map. -/
noncomputable def complexCenteredEndpointMap (O : Plane) (z : AffinePoint) : AffinePoint :=
  -complexEndpointFlip O z

/-- An analytic chart for the centered endpoint map, with its explicit inverse. -/
structure ComplexCenteredEndpointChart (O : Plane) where
  equiv : OpenPartialHomeomorph AffinePoint AffinePoint
  source_eq : equiv.source = complexEndpointFlipDomain O
  target_eq : equiv.target = complexEndpointFlipDomain (-O)
  formula : ∀ z, equiv z = complexCenteredEndpointMap O z
  inverse_formula : ∀ z, equiv.symm z = complexEndpointFlip O (-z)
  analytic : AnalyticOnNhd ℂ equiv equiv.source
  analytic_symm : AnalyticOnNhd ℂ equiv.symm equiv.target
  real_source : ∀ p ∈ flipDomain O, complexifyPoint p ∈ equiv.source
  real_agrees : ∀ p ∈ flipDomain O,
    equiv (complexifyPoint p) = complexifyPoint (centeredEndpointMap O p)

end Geometry.Equichordal
