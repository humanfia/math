import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
import Mathlib.Data.Quot
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open Filter Topology
open scoped Manifold

namespace Geometry.Equichordal

/-- The ratio of two homogeneous coordinates, with value zero when the denominator
coordinate vanishes. Independence of the representative is a separate theorem. -/
noncomputable def projectiveCoordinateRatio (n : ℕ) (i j : Fin (n + 1))
    (p : CP n) : ℂ :=
  p.out.val i / p.out.val j

/-- A map from a complex curve has local holomorphic projective representatives
in every source chart. The representatives are nonzero at the chart center. -/
def HasLocalHolomorphicProjectiveLifts {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] (n : ℕ) (p : M → CP n) : Prop :=
  ∀ a : M, ∃ V : ℂ → Fin (n + 1) → ℂ,
    AnalyticAt ℂ V (extChartAt 𝓘(ℂ, ℂ) a a) ∧
    V (extChartAt 𝓘(ℂ, ℂ) a a) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) a a), ∃ hz : V z ≠ 0,
      p ((extChartAt 𝓘(ℂ, ℂ) a).symm z) = projectivizeVector n (V z) hz

end Geometry.Equichordal
