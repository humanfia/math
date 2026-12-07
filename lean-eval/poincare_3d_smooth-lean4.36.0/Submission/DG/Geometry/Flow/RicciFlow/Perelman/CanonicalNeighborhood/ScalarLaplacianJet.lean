-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ShiUniformConstant.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ScalarLaplacianJet.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.ScalarLaplacian
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessBallCapture
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ShiUniformConstant.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]

theorem localShiUniformConstant (I : ModelWithCorners ℝ E H) [I.Boundaryless] :
    LocalShiUniformConstant.{u, uE, uH} I :=
  fun m _ _ _ hT hK hR => shi_local_all_orders_uniform_constant I m hT hK hR

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ShiUniformConstant.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ScalarLaplacianJet.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M]

variable [NeZero (Module.finrank ℝ E)]

theorem scalarLaplacianCurvatureJetBound :
    ScalarLaplacianCurvatureJetBound.{u, uE, uH} I ((Module.finrank ℝ E : ℝ) ^ 6) := by
  intro M _ _ _ _ _ _ _ D S _ t _ x
  exact abs_laplacian_scalar_le_second_curvature S t x

theorem goodPointBoundsOn_of_modelBound [I.Boundaryless] {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, uE, uH} I kappa) :
    ∃ CStar : ℝ, 0 ≤ CStar ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M]
        [VectorBundle ℝ E (TangentSpace I : M → Type _)]
        {T : ℝ} {hT : (0 : ℝ) < T}
        (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
        IsSolutionOn (I := I) S → ∀ (x : M) (t eps : ℝ), 0 < eps → eps ≤ 1 / 4 →
          IsGoodPoint.{u, uE, uH} (I := I) eps kappa S x t →
            (∀ v : TangentSpace I x,
                |scalarDifferential (I := I) S t x v| ≤
                  2 * CStar * (S.scalar t x * Real.sqrt (S.scalar t x)) *
                    Real.sqrt ((S.base.metric t).inner x v v)) ∧
              |deriv (fun tau : ℝ => S.scalar tau x) t| ≤ CStar * S.scalar t x ^ 2 :=
  goodPointBoundsOn_of_modelCurvatureBound I (by positivity) hmod
    witnessSourceBallCapture (localShiUniformConstant I) scalarLaplacianCurvatureJetBound

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ScalarLaplacianJet.lean ======
