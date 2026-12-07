-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Variation.MovingMetric
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open scoped Manifold ContDiff

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

def IsLAdaptedAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (s : Real) : Prop :=
  covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha P s =
    (-2 * s) •
      ricciSharp (I := I) (S.base.metric (T - s ^ 2)) (alpha s) (P s)

def IsLAdapted
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (J : Set Real) : Prop :=
  ∀ s ∈ J, IsLAdaptedAt S T alpha P s

end DifferentialGeometry.PDE.RicciFlow.Perelman
