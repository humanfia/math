import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Set.Card.Arithmetic

open Set

namespace Geometry.Equichordal

/-- The order of a curve map in the chosen centered complex charts. For a
nonconstant holomorphic germ this is its positive local mapping degree. -/
noncomputable def curveLocalDegree {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] (f : M → N) (a : M) : ℕ :=
  (analyticOrderAt (fun z => (chartAt ℂ (f a)) (f ((chartAt ℂ a).symm z)) -
    (chartAt ℂ (f a)) (f a)) ((chartAt ℂ a) a)).toNat

/-- The sum of local mapping degrees over a fiber. The intended use is for
holomorphic maps with finite fibers. -/
noncomputable def curveFiberDegree {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] (f : M → N) (y : N) : ℕ :=
  ∑ᶠ a ∈ f ⁻¹' {y}, curveLocalDegree f a

end Geometry.Equichordal
