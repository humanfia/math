import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches

namespace Geometry.Equichordal

open Set Metric

/-- Constant-product spectrum in the uncountable-incidence formulation.
A value belongs when some fixed history length has uncountably many actual
principal horizontal endpoint pairs with that rescaled product. -/
def boundaryHorizontalConstantProductSpectrum {cfg : GeneralizedConfig}
    (D : BoundaryFanData cfg) : Set ℂ :=
  ⋃ n : ℕ, {c : ℂ | ¬ {w ∈ boundaryHorizontalEndpointMatches D n |
    w.1.val * w.2.val / (D.B.μ : ℂ) ^ n = c}.Countable}

end Geometry.Equichordal
