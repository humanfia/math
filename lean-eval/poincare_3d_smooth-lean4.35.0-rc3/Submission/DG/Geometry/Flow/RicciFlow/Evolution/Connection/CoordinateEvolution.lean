-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/CoordinateEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.CoordinateRegularity

set_option maxSynthPendingDepth 3


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem christoffel_hasDerivAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (x₀ : M) (t : D.RegularTime)
    {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i j k : CoordinateIdx (𝕜 := ℝ) E) :
    HasDerivAt
      (fun s : ℝ => christoffelSymbolInFrame
        (S.family.connection s) (coordinateFrameAt (I := I) x₀)
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x i j k)
      (-(∑ l : CoordinateIdx (𝕜 := ℝ) E,
        coordInv S x₀ t x k l *
          (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l +
            nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l -
            nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j))) t := by
  have h := coordGammaEvolution S hS x₀
    (coordMetricMix S hS x₀ (coordMetricDeriv S hS x₀)) t x hx i j k
  refine (h.hasDerivAt (D.regular_mem_nhds t.2)).congr_deriv ?_
  simp only [christoffelEvolutionRHSInFrame, christoffelVariationLoweredRHSInFrame,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

end DifferentialGeometry.PDE.RicciFlow
