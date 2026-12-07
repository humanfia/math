-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/PrincipalCoefficientBackgroundJetBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.UniformBound
import Submission.DG.Analysis.Integration.L2.SmoothSections.PreHilbert

set_option maxSynthPendingDepth 3


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_cometricDoubleTraceCoefficient_self_fibre_jetL2_bound
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ Λ Γ : ℝ, 0 ≤ Λ ∧ 0 ≤ Γ ∧
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀).toSection x) ≤ Λ ^ 2) ∧
      (∑ i ∈ Finset.range (a + 1),
          ‖iteratedCovGrad (I := I) g₀ 4 2 i
            (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤ Γ ^ 2 := by
  obtain ⟨K, hK_nn, hK⟩ := exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
    g₀ 4 2 (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
  refine ⟨Real.sqrt K, Real.sqrt (∑ i ∈ Finset.range (a + 1),
      ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro x
    rw [Real.sq_sqrt hK_nn]
    exact hK x
  · rw [Real.sq_sqrt (by positivity)]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
