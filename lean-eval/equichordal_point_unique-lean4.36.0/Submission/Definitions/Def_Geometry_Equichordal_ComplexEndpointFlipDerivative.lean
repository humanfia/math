import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal

namespace Geometry.Equichordal

noncomputable def complexRadialLinearForm (O : Plane) (z : AffinePoint) :
    AffinePoint →L[ℂ] ℂ :=
  (z.1 - (O 0 : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (z.2 - (O 1 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ

noncomputable def complexEndpointFlipDerivative (O : Plane) (z : AffinePoint) :
    AffinePoint →L[ℂ] AffinePoint :=
  let r := Complex.sqrt (complexSquaredRadius O z)
  ContinuousLinearMap.id ℂ AffinePoint -
    r⁻¹ • ContinuousLinearMap.id ℂ AffinePoint +
    (r ^ 3)⁻¹ • ((complexRadialLinearForm O z).smulRight (z - complexifyPoint O))

end Geometry.Equichordal
