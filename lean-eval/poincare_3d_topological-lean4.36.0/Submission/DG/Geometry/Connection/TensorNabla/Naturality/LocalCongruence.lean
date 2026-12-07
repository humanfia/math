-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/Naturality/LocalCongruence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Connection.TensorNabla.TensorRS.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Defs

set_option maxSynthPendingDepth 3

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle CovariantDerivative Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorRSCovariantDerivative_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {σ σ' : Π b : M, TensorRSSpace r s I b}
    {x : M} (hagree : ∀ᶠ y in 𝓝 x, σ y = σ' y)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
            (fun y : M =>
              TotalSpace.mk' (TensorRSModel r s ℝ E) y (σ y)) x)
    (hσ' : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
            (fun y : M =>
              TotalSpace.mk' (TensorRSModel r s ℝ E) y (σ' y)) x) :
    (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun σ x =
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun σ' x := by
  set cov := TensorRSNabla.tensorRSCovariantDerivative I M r s
    (LeviCivita (I := I) g) with hcov_def
  exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (σ := σ) (σ' := σ') (x := x)
    hσ hσ' Filter.univ_mem hagree

end Connection
end Geometry
end DifferentialGeometry

end
