-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/SecondDerivativeChartHessian.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/MetricPerturbationPath/LinearizedChristoffel.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/CovariantJetDecomposition/CorrectionFields/ChristoffelCoefficients.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/SlotPermutations.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/FibrePointwise.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/JointSmoothness.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/Coefficients.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.ChartIdentity
import Submission.DG.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartRicciDerivative
import Submission.DG.Analysis.Parabolic.RicciLinearization.Variation.Christoffel
import Submission.DG.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import Submission.DG.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol.Remainder
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Parametric.CoefficientIntegral
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Algebra
import Submission.DG.Analysis.Sobolev.Embedding.Tensor.ConvexPerturbationC2
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.CurvatureJetBounds
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.MetricGramDifference
import Submission.DG.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/SecondDerivativeChartHessian.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartCovariantSecondGrad_eq
    (g : SmoothRiemannianMetric I M) (h : SmoothCcTensor g 0 2) (α : M)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin (2 + 2) → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g 0 (2 + 2)
        (iteratedCovGrad (I := I) g 0 2 2 h) α Idx Jdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      euclidPartial (E := E) (Jdx 0)
          (chartPushedRaw I α (tensorChartComponentRaw (I := I) (M := M) g 0 3
            (covGrad (I := I) (M := M) g 0 2 h) α Idx (Matrix.vecTail Jdx))) y
        + covDerivLowerOrderTerm (I := I) (M := M) g 0 3
            (covGrad (I := I) (M := M) g 0 2 h) α (Jdx 0) Idx
            (Matrix.vecTail Jdx) y := by
  have hrec : iteratedCovGrad (I := I) g 0 2 2 h =
      covGrad (I := I) (M := M) g 0 3 (covGrad (I := I) (M := M) g 0 2 h) := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [hrec]
  exact tensorChartComponentRaw_covGrad (I := I) (M := M) g 0 3
    (covGrad (I := I) (M := M) g 0 2 h) α Idx Jdx hy

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartCovariantSecondGrad_inner
    (g : SmoothRiemannianMetric I M) (h : SmoothCcTensor g 0 2) (α : M)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Kdx : Fin 3 → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g 0 3
        (covGrad (I := I) (M := M) g 0 2 h) α Idx Kdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      euclidPartial (E := E) (Kdx 0)
          (chartPushedRaw I α (tensorChartComponentRaw (I := I) (M := M) g 0 2
            h α Idx (Matrix.vecTail Kdx))) y
        + covDerivLowerOrderTerm (I := I) (M := M) g 0 2 h α (Kdx 0) Idx
            (Matrix.vecTail Kdx) y :=
  tensorChartComponentRaw_covGrad (I := I) (M := M) g 0 2 h α Idx Kdx hy

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartCovariantSecondGrad_chartHessian_sub_correction
    (g : SmoothRiemannianMetric I M) (h : SmoothCcTensor g 0 2) (α : M)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin (2 + 2) → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g 0 (2 + 2)
        (iteratedCovGrad (I := I) g 0 2 2 h) α Idx Jdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      euclidPartial (E := E) (Jdx 0)
          (fun y' =>
            euclidPartial (E := E) ((Matrix.vecTail Jdx) 0)
                (chartPushedRaw I α (tensorChartComponentRaw (I := I) (M := M) g 0 2
                  h α Idx (Matrix.vecTail (Matrix.vecTail Jdx)))) y'
              + covDerivLowerOrderTerm (I := I) (M := M) g 0 2 h α
                  ((Matrix.vecTail Jdx) 0) Idx
                  (Matrix.vecTail (Matrix.vecTail Jdx)) y') y
        + covDerivLowerOrderTerm (I := I) (M := M) g 0 3
            (covGrad (I := I) (M := M) g 0 2 h) α (Jdx 0) Idx
            (Matrix.vecTail Jdx) y := by
  rw [chartCovariantSecondGrad_eq (I := I) (M := M) g h α Idx Jdx hy]
  have hEqOn : Set.EqOn
      (chartPushedRaw I α (tensorChartComponentRaw (I := I) (M := M) g 0 3
        (covGrad (I := I) (M := M) g 0 2 h) α Idx (Matrix.vecTail Jdx)))
      (fun y' =>
        euclidPartial (E := E) ((Matrix.vecTail Jdx) 0)
            (chartPushedRaw I α (tensorChartComponentRaw (I := I) (M := M) g 0 2
              h α Idx (Matrix.vecTail (Matrix.vecTail Jdx)))) y'
          + covDerivLowerOrderTerm (I := I) (M := M) g 0 2 h α
              ((Matrix.vecTail Jdx) 0) Idx
              (Matrix.vecTail (Matrix.vecTail Jdx)) y')
      (chartTargetEuclid (I := I) (M := M) α) := by
    intro y' hy'
    rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy']
    exact chartCovariantSecondGrad_inner (I := I) (M := M) g h α Idx
      (Matrix.vecTail Jdx) hy'
  have hEv := Filter.eventuallyEq_of_mem
    ((chartTargetEuclid_isOpen (I := I) (M := M) α).mem_nhds hy) hEqOn
  congr 1
  rw [euclidPartial_def, euclidPartial_def, hEv.fderiv_eq]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/EigenvectorWeakSolution/CovariantDerivative/SecondDerivativeChartHessian.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/MetricPerturbationPath/LinearizedChristoffel.lean ======
section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace RicciLinearization

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def realizedLinearizedChristoffelPrincipal (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j k : Fin (Module.finrank ℝ E)) (y : E) (s₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k l y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l j) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l i) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) y)

def realizedChristoffelNonPrincipal (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j k : Fin (Module.finrank ℝ E)) (y : E) (s₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k p y *
          realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q y *
          chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x q l y)) *
      chartChristoffelBracket (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x i j l y

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem linearizedChristoffel_eq_principal_add_nonPrincipal
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    deriv (fun s : ℝ =>
        chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k y) s₀ =
      realizedLinearizedChristoffelPrincipal (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j k y s₀ +
        realizedChristoffelNonPrincipal (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j k y s₀ := by
  classical
  rw [(hasDerivAt_metricPerturbationPath_chartChristoffel
    (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j k hy hs₀).deriv]
  rw [realizedLinearizedChristoffelPrincipal, realizedChristoffelNonPrincipal]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (HMul.hMul (1 / 2 : ℝ)) (Finset.sum_congr rfl (fun l _ => ?_))
  ring

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem realizedLinearizedChristoffelPrincipal_eq_chartLinearizedPrincipal
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j k : Fin (Module.finrank ℝ E)) (y : E) (s₀ : ℝ)
    (h : ChartMetricPerturbation E)
    (hh : ∀ a b : Fin (Module.finrank ℝ E),
      Set.EqOn (h a b) (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b)
        (extChartAt I x).target)
    (hy : y ∈ (extChartAt I x).target) :
    realizedLinearizedChristoffelPrincipal (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j k y s₀ =
      chartLinearizedChristoffelPrincipal (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x h i j k y := by
  classical
  rw [realizedLinearizedChristoffelPrincipal, chartLinearizedChristoffelPrincipal_def]
  refine congrArg (HMul.hMul (1 / 2 : ℝ)) (Finset.sum_congr rfl (fun l _ => ?_))
  have hopen : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hpd : ∀ a b c : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h b c) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x b c)
          y := by
    intro a b c
    have hEv : (h b c) =ᶠ[nhds y]
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x b c) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) (hh b c)
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [hEv.fderiv_eq]
  rw [hpd i l j, hpd j l i, hpd l i j]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem realizedGramDeriv_self_eq_zero (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (α : M) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ α i j y = 0 := by
  rw [realizedGramDeriv, sub_self]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem realizedLinearizedChristoffelPrincipal_self_eq_zero
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) (i j k : Fin (Module.finrank ℝ E)) (y : E) (s₀ : ℝ) :
    realizedLinearizedChristoffelPrincipal (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x i j k y s₀ = 0 := by
  classical
  rw [realizedLinearizedChristoffelPrincipal]
  have hzero : ∀ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T hδ hδ s₀) x k l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x l j) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x l i) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x i j) y) = 0 := by
    intro l
    have h1 : (realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x l j) = fun _ : E
      => (0 : ℝ) := by
      funext z; exact realizedGramDeriv_self_eq_zero (I := I) g₀ T hδ_lt hδ x l j z
    have h2 : (realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x l i) = fun _ : E
      => (0 : ℝ) := by
      funext z; exact realizedGramDeriv_self_eq_zero (I := I) g₀ T hδ_lt hδ x l i z
    have h3 : (realizedGramDeriv (I := I) g₀ T T hδ_lt hδ hδ_lt hδ x i j) = fun _ : E
      => (0 : ℝ) := by
      funext z; exact realizedGramDeriv_self_eq_zero (I := I) g₀ T hδ_lt hδ x i j z
    rw [h1, h2, h3, partialDeriv_const, partialDeriv_const, partialDeriv_const]
    ring
  rw [Finset.sum_congr rfl (fun l _ => hzero l), Finset.sum_const_zero, mul_zero]

end RicciLinearization
end DeTurck
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/MetricPerturbationPath/LinearizedChristoffel.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/CovariantJetDecomposition/CorrectionFields/ChristoffelCoefficients.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem correctionField_metricPerturbationPath_chartRiemannTensor_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j k l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartRiemannTensor (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α i j k l (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartRiemannTensor_joint_contDiffAt (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ') α hG i j k l hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartRiemannTensor (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) α i j k l r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr
    (fun q _ => rfl) rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem correctionField_metricPerturbationPath_chartChristoffel_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartChristoffel (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α i j k (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartChristoffel_joint_contDiffAt (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ') α hG i j k hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartChristoffel (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) α i j k r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr
    (fun q _ => rfl) rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma correctionField_metricPerturbationPath_chartGramMatrix_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 i j)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := hG i j hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartGramOnE (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) α i j r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  refine (hentryM.comp_contMDiffWithinAt p hmoveAt).congr ?_ ?_
  · intro q hq
    have hqx : q.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hq.1
    rw [Function.comp_apply, chartGramOnE_def, (extChartAt I α).left_inv hqx]
  · rw [Function.comp_apply, chartGramOnE_def, (extChartAt I α).left_inv hxsrc]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma correctionField_chartChristoffel_g0_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (α : M) (i j k : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartChristoffel (I := I) g₀ α i j k (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
  classical
  have hG := chartGramFamilyJointSmoothOn_const (I := I) g₀ α S
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartChristoffel_joint_contDiffAt (I := I) (fun _ : ℝ => g₀) α hG i j k hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartChristoffel (I := I) g₀ α i j k r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr (fun q _ => rfl) rfl

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma correctionField_chartInvGramMatrix_g0_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartInvGramMatrix (I := I) g₀ α p.1 i j)
      ((chartAt H α).source ×ˢ S) := by
  classical
  have hG := chartGramFamilyJointSmoothOn_const (I := I) g₀ α S
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartInvGramOnE_joint_contDiffAt (I := I) (fun _ : ℝ => g₀) α hG i j hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartInvGramOnE (I := I) g₀ α i j r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  refine (hentryM.comp_contMDiffWithinAt p hmoveAt).congr ?_ ?_
  · intro q hq
    have hqx : q.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hq.1
    rw [Function.comp_apply, chartInvGramOnE_def, (extChartAt I α).left_inv hqx]
  · rw [Function.comp_apply, chartInvGramOnE_def, (extChartAt I α).left_inv hxsrc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma omAppChartBasisVec_jointContMDiffOn
    (om : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 1 ℝ E, fun x : M => Tensor0SBundle.Tensor0SSpace 1 I
      x⟯)
    (α : M) (p : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => (om q.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p q.1))
      ((chartAt H α).source ×ˢ S) := by
  classical
  intro p₀ hp₀
  have hOmon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) q.1 (om q.1))
      ((chartAt H α).source ×ˢ S) :=
    (om.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
  have hOmAt := hOmon p₀ hp₀
  have hvbasis : ∀ i : Fin 1, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
        (![fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b] i q.1))
      ((chartAt H α).source ×ˢ S) p₀ := by
    intro i
    fin_cases i
    exact (chartBasisVec_jointContMDiffOn (I := I) α p p₀
      ⟨hp₀.1, Set.mem_univ _⟩).mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have happly := TensorMultilinear.contMDiffWithinAt_section_apply_prod (I := I) 1
    (s := (chartAt H α).source ×ˢ S) (p₀ := p₀)
    (fun b : M => om b) hOmAt
    (![fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b]) hvbasis
  have hcoe : ∀ q : M × ℝ,
      Tensor0SBundle.Tensor0SSpace.toModel (om q.1)
          (fun i : Fin 1 => ![fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b] i q.1) =
        (om q.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p q.1) := by
    intro q
    rw [Tensor0SBundle.Tensor0SSpace.toModel]
    rw [tensor0SSpace_continuousLinearEquiv_apply]
    refine congrArg (fun w : Fin 1 → TangentSpace I q.1 => (om q.1) w) ?_
    funext i
    fin_cases i
    rfl
  refine happly.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q _
    exact (hcoe q).symm
  · exact (hcoe p₀).symm

private noncomputable def correctionField_outerPairBilinChartα (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        (chartInvGramMatrix (I := I) g α x k l * K X (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)) •
          (ContinuousLinearMap.flip Dd (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x))
      map_add' := fun X X' => by
        ext Y'
        simp only [add_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_add, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
      map_smul' := fun c X => by
        ext Y'
        simp only [smul_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma correctionField_outerPairBilinChartα_apply (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (X X' : TangentSpace I x) :
    correctionField_outerPairBilinChartα (I := I) g α K Dd X X' =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x k l *
          (K X (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) *
            Dd X' (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x)) := by
  rw [correctionField_outerPairBilinChartα, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma correctionField_double_frame_bilin_trace_chartα
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    ∑ a, ∑ b, K (B a) (B b) * Dd (B a) (B b) =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (K (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) *
            Dd (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x))) := by
  classical
  have hinner : ∀ a, ∑ b, K (B a) (B b) * Dd (B a) (B b) =
      correctionField_outerPairBilinChartα (I := I) g α K Dd (B a) (B a) := by
    intro a
    rw [correctionField_outerPairBilinChartα_apply]
    have h := orthonormal_basis_bilin_trace_chartα (I := I) g α hxbase
      (innerPairBilin (I := I) x K Dd (B a)) B hB
    simp only [innerPairBilin_apply, smul_eq_mul] at h
    rw [h]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  have hout := orthonormal_basis_bilin_trace_chartα (I := I) g α hxbase
    (correctionField_outerPairBilinChartα (I := I) g α K Dd) B hB
  simp only [smul_eq_mul] at hout
  rw [hout]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [correctionField_outerPairBilinChartα_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma correctionField_riemannBiContrFib_toModel_chartα
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (riemannBiContrFib (I := I) g x D) v =
      2 * ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (g.inner x (riemannOp (LeviCivita (I := I) g) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
            Tensor0SSpace.eval D
              ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n x,
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x])) := by
  classical
  set Bf : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun a => smoothOrthoFrame (I := I) g x a x with hBf
  have hBf_on : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (Bf i) (Bf j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  change Tensor0SSpace.eval (riemannBiContrFib (I := I) g x D)
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) = _
  rw [riemannBiContrFib, riemannBiContrFibFixedFrame_eval]
  refine congrArg (fun t => (2 : ℝ) * t) ?_
  let Dt : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ :=
    tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D
  have hDt (p q : TangentSpace I x) :
      (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel (TangentSpace I x)).symm Dt p q =
        Tensor0SSpace.eval D ![p, q] := by
    rw [DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel_symm_apply]
    rfl
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (riemannOp (LeviCivita (I := I) g) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (Bf a) (Bf b))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
          Tensor0SSpace.eval D ![Bf a, Bf b] =
        frameRiemannKernel (I := I) g x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) (Bf a) (Bf b) *
          (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel (TangentSpace I x)).symm Dt (Bf a) (Bf b) :=
    fun a b => by
      rw [frameRiemannKernel_apply, hDt]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsummand a b))]
  rw [correctionField_double_frame_bilin_trace_chartα (I := I) g α hxbase
    (frameRiemannKernel (I := I) g x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
    ((DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel (TangentSpace I x)).symm Dt) Bf hBf_on]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x m n * t) ?_
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [frameRiemannKernel_apply, hDt]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma correctionField_riemannChartLoweredScalar_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j k l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
        (riemannOp (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)) p.1
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.1)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p.1)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hRm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ m : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α k i j m
            (extChartAt I α p.1) *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 m l)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine contMDiffOn_finsetSum (fun m _ => ?_)
    have hriem := correctionField_metricPerturbationPath_chartRiemannTensor_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' α k i j m
    have hgram := correctionField_metricPerturbationPath_chartGramMatrix_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' α m l
    exact hriem.mul hgram
  refine hRm.congr (fun p hp => ?_)
  obtain ⟨hx, _hs⟩ := hp
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source (I := I)]
    exact hx
  set gs := metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2 with hgs
  rw [riemannOp_chartBasisVec_alpha_eq (I := I) gs α k i j hxgood]
  rw [map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [g_inner_eq_chartGramMatrix_basis (I := I) gs α p.1 m l, mul_comm]

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma correctionField_riemannBiContrFibAppY_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 2 ℝ E, fun x : M => Tensor0SBundle.Tensor0SSpace 2 I
      x⟯)
    (α : M) (σ : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.eval
        (riemannBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1))
        ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) p.1,
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) p.1])
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYbasis : ∀ n l : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.eval (Y p.1)
          ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n p.1, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l p.1])
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro n l p₀ hp₀
    have hYon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1 (Y p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hYmdiff := hYon p₀ hp₀
    have hvbasis : ∀ i : Fin 2, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
          (![fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n b,
              fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b] i p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p₀ := by
      intro i
      fin_cases i
      · exact (chartBasisVec_jointContMDiffOn (I := I) α n p₀
          ⟨hp₀.1, Set.mem_univ _⟩).mono
          (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
      · exact (chartBasisVec_jointContMDiffOn (I := I) α l p₀
          ⟨hp₀.1, Set.mem_univ _⟩).mono
          (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have happly := TensorMultilinear.contMDiffWithinAt_section_apply_prod (I := I) 2
      (s := (chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) (p₀ := p₀)
      (fun b : M => Y b) hYmdiff
      (![fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n b,
          fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b]) hvbasis
    refine happly.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      congr 1
      funext i; fin_cases i <;> rfl
    · congr 1; funext i; fin_cases i <;> rfl
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => 2 * ∑ m, ∑ n, chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 k l *
          ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
              (riemannOp (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)) p.1
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) p.1)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m p.1) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) p.1) *
            Tensor0SSpace.eval (Y p.1)
              ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n p.1,
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l p.1])))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine (contMDiffOn_const (c := (2 : ℝ))).mul ?_
    refine contMDiffOn_finsetSum (fun m _ => contMDiffOn_finsetSum (fun n _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free (I := I) g₀ T T' hδ hδ' α m n).mul
      ?_
    refine contMDiffOn_finsetSum (fun k _ => contMDiffOn_finsetSum (fun l _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free (I := I) g₀ T T' hδ hδ' α k l).mul
      ?_
    refine (correctionField_riemannChartLoweredScalar_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
      α (σ 0) m k (σ 1)).mul ?_
    exact hYbasis n l
  refine hcomb.congr (fun p hp => ?_)
  obtain ⟨hx, _hs⟩ := hp
  have hxbase : p.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hx
  let vT : Fin 2 → TangentSpace I p.1 :=
    ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) p.1,
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) p.1]
  let vE : Fin 2 → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (vT i)
  have h := correctionField_riemannBiContrFib_toModel_chartα (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxbase (Y p.1) vE
  simpa [vT, vE, Tensor0SSpace.toModel_apply_tangent] using h

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma correctionField_riemannBiContrFibAppY_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 2 ℝ E, fun x : M => Tensor0SBundle.Tensor0SSpace 2 I
      x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1
        (riemannBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set gfam : ℝ → SmoothRiemannianMetric I M := fun s => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
    with hgfam
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbaseT : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod metricPerturbationPathDomain_isOpen, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, riemannBiContrFib (I := I) (gfam p.2) p.1 (Y p.1)⟩).2 σ)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σ
    have hscal := correctionField_riemannBiContrFibAppY_chartCoord_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' Y α σ
    have hscalAt := (hscal p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)⟩).2 σ =
          Tensor0SSpace.eval (riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1))
            ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) q.1,
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) q.1] := by
      intro q hqbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1,
          riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)⟩).2 =
          (e.linearMapAt ℝ q.1) (riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have happly := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1 hqbase
        (Tensor0SSpace.toModel (riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)))
        (fun j => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ j))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply] at happly
      rw [happly]
      change Tensor0SSpace.eval (riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1))
          (fun j => (trivializationAt E (TangentSpace I) α).symmL ℝ q.1
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ j))) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      have hqbaseT : q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hq.1
      have hqbase : q.1 ∈ e.baseSet := by rw [he]; exact hqbaseT
      exact hcoordinates hqbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, riemannBiContrFib (I := I) (gfam p.2) p.1 (Y p.1)⟩).2 σ)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_space.mpr (fun σ => hcoordEach σ)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1,
        riemannBiContrFib (I := I) (gfam p.2) p.1 (Y p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, riemannBiContrFib (I := I) (gfam p₀.2) p₀.1 (Y p₀.1)⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma correctionField_raisedKoszulVec_metricPerturbationPath_chartα
    (g₀ : SmoothRiemannianMetric I M) (g₁ : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    raisedKoszulVec (I := I) g₀ g₁ x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      ∑ p : Fin (Module.finrank ℝ E),
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g₀ α x p l *
            (∑ q : Fin (Module.finrank ℝ E),
              (chartChristoffel (I := I) g₁ α k j q (extChartAt I α x) -
                chartChristoffel (I := I) g₀ α k j q (extChartAt I α x)) *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x q l)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  classical
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  set W : TangentSpace I x := PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) with hW
  set cvx : TangentSpace I x →ₗ[ℝ] ℝ := (g₁.inner x W).toLinearMap with hcvx
  have hraisedeq : raisedKoszulVec (I := I) g₀ g₁ x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₀ x cvx := by
    rw [raisedKoszulVec_apply, inverseMetricSharpFib_apply]
    refine congrArg
      (fun t => DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₀ x t) ?_
    ext w
    rw [cotangentToDualLinear_apply,
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.cotangentToDual_g0FlatCLM]
    rfl
  rw [hraisedeq, metricSharp_eq_chartBasis_sum (I := I) g₀ α cvx hxbase]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  congr 1
  show cvx (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x) = _
  rw [hcvx]
  change g₁.inner x W (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x) = _
  rw [hW, DifferentialGeometry.PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g₀ α hx j k]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [g_inner_eq_chartGramMatrix_basis (I := I) g₁ α x q l]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma correctionField_raisedKoszulFibAppOm_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (om : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 1 ℝ E, fun x : M => Tensor0SBundle.Tensor0SSpace 1 I
      x⟯)
    (α : M) (σ : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 =>
        raisedKoszulVec (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) p.1)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) p.1)))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ r : Fin (Module.finrank ℝ E),
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g₀ α p.1 r l *
            (∑ q : Fin (Module.finrank ℝ E),
              (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α (σ 1) (σ 0) q
                  (extChartAt I α p.1) -
                chartChristoffel (I := I) g₀ α (σ 1) (σ 0) q (extChartAt I α p.1)) *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 q l)) *
          Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α r p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine contMDiffOn_finsetSum (fun r _ => ?_)
    refine ContMDiffOn.mul ?_ (omAppChartBasisVec_jointContMDiffOn (I := I) om α r)
    refine contMDiffOn_finsetSum (t := Finset.univ) (f := fun l (p : M × ℝ) =>
      chartInvGramMatrix (I := I) g₀ α p.1 r l *
        (∑ q : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α (σ 1) (σ 0) q
              (extChartAt I α p.1) -
            chartChristoffel (I := I) g₀ α (σ 1) (σ 0) q (extChartAt I α p.1)) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 q l))
      (fun l _ => ?_)
    refine (correctionField_chartInvGramMatrix_g0_jointContMDiffOn (I := I) g₀ α r l).mul ?_
    refine contMDiffOn_finsetSum (fun q _ => ?_)
    refine ContMDiffOn.mul ?_
      (correctionField_metricPerturbationPath_chartGramMatrix_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α q l)
    refine ContMDiffOn.sub ?_ ?_
    · have hΓs := correctionField_metricPerturbationPath_chartChristoffel_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
        α (σ 1) (σ 0) q
      exact hΓs.mono (fun z hz => ⟨hz.1, hz.2⟩)
    · exact correctionField_chartChristoffel_g0_jointContMDiffOn (I := I) g₀ α (σ 1) (σ 0) q
  refine hcomb.congr (fun p hp => ?_)
  obtain ⟨hx, _hs⟩ := hp
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source (I := I)]
    exact hx
  rw [correctionField_raisedKoszulVec_metricPerturbationPath_chartα (I := I) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxgood (σ 0) (σ 1)]
  set φ : TangentSpace I p.1 →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (TangentSpace I p.1) ℝ
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 p.1 (om p.1)) with hφ
  have hφapply : ∀ v : TangentSpace I p.1,
      Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 => v) = φ v := by
    intro v; rw [hφ, continuousMultilinearCurryFin1_apply]; rfl
  rw [hφapply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_smul, smul_eq_mul, hφapply, mul_comm]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma correctionField_raisedKoszulFibAppOm_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (om : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 1 ℝ E, fun x : M => Tensor0SBundle.Tensor0SSpace 1 I
      x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1
        ((show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I p.1 from
            raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1) (om p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set gfam : ℝ → SmoothRiemannianMetric I M := fun s => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
    with hgfam
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbaseT : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod metricPerturbationPathDomain_isOpen, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
              Tensor0SBundle.Tensor0SSpace 2 I p.1 from
            raisedKoszulFib (I := I) g₀ (gfam p.2) p.1) (om p.1)⟩).2 σ)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σ
    have hscal := correctionField_raisedKoszulFibAppOm_chartCoord_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' om α σ
    have hscalAt := (hscal p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, (show Tensor0SBundle.Tensor0SSpace 1 I q.1 →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 2 I q.1 from
          raisedKoszulFib (I := I) g₀ (gfam q.2) q.1) (om q.1)⟩).2 σ =
          Tensor0SSpace.eval (om q.1) (fun _ : Fin 1 =>
            raisedKoszulVec (I := I) g₀ (gfam q.2) q.1
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) q.1)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) q.1)) := by
      intro q hqbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1, (show Tensor0SBundle.Tensor0SSpace 1 I q.1 →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 2 I q.1 from
          raisedKoszulFib (I := I) g₀ (gfam q.2) q.1) (om q.1)⟩).2 =
          (e.linearMapAt ℝ q.1) ((show Tensor0SBundle.Tensor0SSpace 1 I q.1 →L[ℝ]
              Tensor0SBundle.Tensor0SSpace 2 I q.1 from
            raisedKoszulFib (I := I) g₀ (gfam q.2) q.1) (om q.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have happly := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1 hqbase
        (Tensor0SSpace.toModel
          ((show Tensor0SBundle.Tensor0SSpace 1 I q.1 →L[ℝ]
              Tensor0SBundle.Tensor0SSpace 2 I q.1 from
            raisedKoszulFib (I := I) g₀ (gfam q.2) q.1) (om q.1)))
        (fun j => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ j))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply] at happly
      rw [happly]
      rw [raisedKoszulFib_apply]
      change Tensor0SSpace.eval (raisedKoszulPairing (I := I) g₀ (gfam q.2) q.1 (om q.1))
        (fun j => (trivializationAt E (TangentSpace I) α).symmL ℝ q.1
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ j))) = _
      rw [Tensor0SSpace.eval_eq, raisedKoszulPairing_apply]
      change Tensor0SSpace.eval (om q.1) (fun _ : Fin 1 =>
        raisedKoszulVec (I := I) g₀ (gfam q.2) q.1
          ((trivializationAt E (TangentSpace I) α).symmL ℝ q.1
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ 0)))
          ((trivializationAt E (TangentSpace I) α).symmL ℝ q.1
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ 1)))) = _
      rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      have hqbaseT : q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hq.1
      have hqbase : q.1 ∈ e.baseSet := by rw [he]; exact hqbaseT
      exact hcoordinates hqbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 2 I p.1 from
          raisedKoszulFib (I := I) g₀ (gfam p.2) p.1) (om p.1)⟩).2 σ)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_space.mpr (fun σ => hcoordEach σ)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1, (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I p.1 from
        raisedKoszulFib (I := I) g₀ (gfam p.2) p.1) (om p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, (show Tensor0SBundle.Tensor0SSpace 1 I p₀.1 →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 2 I p₀.1 from
          raisedKoszulFib (I := I) g₀ (gfam p₀.2) p₀.1) (om p₀.1)⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

noncomputable def correctionFieldChristoffelCoeff0Fib (g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  riemannBiContrFib (I := I) g₁ x

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem correctionFieldChristoffelCoeff0Fib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) x
        (Tensor0SBundle.TensorRSSpace.ofCLM (correctionFieldChristoffelCoeff0Fib (I := I) g₁ x))) :=
  riemannBiContrFib_contMDiff (I := I) g₁

noncomputable def correctionFieldChristoffelCoeff0 (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from
          Tensor0SBundle.TensorRSSpace.ofCLM (correctionFieldChristoffelCoeff0Fib (I := I) g₁ x))
      contMDiff_toFun := correctionFieldChristoffelCoeff0Fib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem correctionFieldChristoffelCoeff0_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (correctionFieldChristoffelCoeff0 (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        Tensor0SBundle.TensorRSSpace.ofCLM (correctionFieldChristoffelCoeff0Fib (I := I) g₁ x)) :=
  rfl

omit [SigmaCompactSpace M] in
theorem correctionFieldChristoffelCoeff0_metricPerturbationPath_jointSmooth (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) p.1
        ((correctionFieldChristoffelCoeff0 (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      correctionFieldChristoffelCoeff0Fib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun Y => correctionField_riemannBiContrFibAppY_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
      Y)
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) p.1 t) ?_
  rw [correctionFieldChristoffelCoeff0_toSection]
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 2 I z) p.1
        ((show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I p.1 from
          raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 1 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I p.1 from
        raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro om
  exact correctionField_raisedKoszulFibAppOm_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' om

noncomputable def correctionFieldChristoffelCoeff1Fib (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 3 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
      raisedKoszulFib (I := I) g₀ g₁ x).comp
    (cometricDoubleTraceFib (I := I) g₁ 1 x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem correctionFieldChristoffelCoeff1Fib_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 3 I x) :
    correctionFieldChristoffelCoeff1Fib (I := I) g₀ g₁ x D =
      (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          raisedKoszulFib (I := I) g₀ g₁ x)
        (cometricDoubleTraceFib (I := I) g₁ 1 x D) := by
  rw [correctionFieldChristoffelCoeff1Fib, ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem correctionFieldChristoffelCoeff1Fib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 2 I z) x
        (correctionFieldChristoffelCoeff1Fib (I := I) g₀ g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
      (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 3 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (φ := fun x : M => correctionFieldChristoffelCoeff1Fib (I := I) g₀ g₁ x)
  intro Y
  have hdt : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) x
        (cometricDoubleTraceFib (I := I) g₁ 1 x (Y x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (cometricDoubleTraceFib_contMDiff (I := I) g₁ 1) Y.contMDiff
  have hkos : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
            raisedKoszulFib (I := I) g₀ g₁ x)
          (cometricDoubleTraceFib (I := I) g₁ 1 x (Y x)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (raisedKoszulFib_contMDiff (I := I) g₀ g₁) hdt
  refine hkos.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x t) ?_
  rw [correctionFieldChristoffelCoeff1Fib, ContinuousLinearMap.comp_apply]

noncomputable def correctionFieldChristoffelCoeff1 (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 3 2 I x from correctionFieldChristoffelCoeff1Fib (I := I) g₀ g₁
          x)
      contMDiff_toFun := correctionFieldChristoffelCoeff1Fib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem correctionFieldChristoffelCoeff1_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (correctionFieldChristoffelCoeff1 (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 3 2 I x from
        correctionFieldChristoffelCoeff1Fib (I := I) g₀ g₁ x) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem correctionFieldChristoffelCoeff1_metricPerturbationPath_jointSmooth (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 2 I z) p.1
        ((correctionFieldChristoffelCoeff1 (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
      (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 3 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SBundle.Tensor0SSpace 3 I p.1 →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I p.1 from
        correctionFieldChristoffelCoeff1Fib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun Y => by
      have hZ := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 1) g₀ T T' hδ
        hδ'
        (fun q : M × ℝ => Y q.1) (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst)
      have hkos := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
        (correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hZ
      refine hkos.congr (fun q _ => ?_)
      refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) q.1 t) ?_
      rw [correctionFieldChristoffelCoeff1Fib_apply])
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 2 I z) p.1 t) ?_
  rw [correctionFieldChristoffelCoeff1_toSection]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/CovariantJetDecomposition/CorrectionFields/ChristoffelCoefficients.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/SlotPermutations.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def cdPerm210 : Equiv.Perm (Fin 2) :=
  ⟨![1, 0], ![1, 0], by decide, by decide⟩

def cdPerm3102 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

def cdPerm3120 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def cdPerm40312 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

def cdPerm40213 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

def cdPerm42301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

def cdPerm41302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

def cdPerm41203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

def cdPerm43012 : Equiv.Perm (Fin 4) :=
  ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

def cdPerm42013 : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

def cdPerm43201 : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

def cdPerm43102 : Equiv.Perm (Fin 4) :=
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩

def cdPerm42103 : Equiv.Perm (Fin 4) :=
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩

def cdPerm40231 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

def cdPerm40321 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/SlotPermutations.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/FibrePointwise.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric (coframeS coframeS_apply)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def tangentModel (x : M) : TangentSpace I x →L[ℝ] E :=
  tangentSpaceModelContinuousLinearEquiv (I := I) x

section UniformBound

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma flat_toModel_apply (g₀ : SmoothRiemannianMetric I M) (x : M)
    (uu : TangentSpace I x) (v : Fin 1 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x uu) v =
      g₀.inner x uu ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) := by
  have h1 : Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x uu) v =
      (g0FlatCLM (I := I) g₀ x uu)
        (fun j : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j)) := rfl
  rw [h1]
  have h2 : (fun j : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j)) =
      (fun _ : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) := by
    funext j
    fin_cases j
    rfl
  rw [h2]
  rw [show (g0FlatCLM (I := I) g₀ x uu)
        (fun _ : Fin 1 => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) =
      cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₀ x uu)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    from (cotangentToDual_apply (I := I) (x := x) _ _).symm]
  rw [cotangentToDual_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma dualPair_sum_swap (g₀ : SmoothRiemannianMetric I M) (x : M)
    (F : Tensor0SBundle.Tensor0SModel 1 ℝ E → E → ℝ)
    (hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z))
    (hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (_horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a) :
    (∑ i : Fin (Module.finrank ℝ E),
        F (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i)) ((Module.finBasis ℝ E) i)) =
      ∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (e a)) := by
  classical
  let ι := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have hcdual : ∀ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i) =
        LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i) := by
    intro i
    rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
    congr 1
    exact congrFun (Module.Basis.coe_dualBasis (Module.finBasis ℝ E)) i
  have hexp : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i) =
        ∑ a : Fin n, ((Module.finBasis ℝ E).coord i (ι (e a))) •
          Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)) := by
    intro i
    apply ContinuousMultilinearMap.ext
    intro v
    rw [Tensor0SBundle.model_covectorOfCLM_apply, hcdual i]
    have hRHS : (∑ a : Fin n, ((Module.finBasis ℝ E).coord i (ι (e a))) •
          Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))) v =
        ∑ a : Fin n, ((Module.finBasis ℝ E).coord i (ι (e a))) *
          g₀.inner x (e a) (ι.symm (v 0)) := by
      rw [sum_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [smul_apply, flat_toModel_apply, smul_eq_mul]
    rw [hRHS]
    have hv0 : v 0 =
        ∑ a : Fin n, g₀.inner x (e a) (ι.symm (v 0)) • ι (e a) := by
      have h := congrArg ι (hrepr (ι.symm (v 0)))
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_sum, map_smul] using h
    calc LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i) (v 0)
        = (Module.finBasis ℝ E).coord i (v 0) := rfl
      _ = (Module.finBasis ℝ E).coord i
            (∑ a : Fin n, g₀.inner x (e a) (ι.symm (v 0)) • ι (e a)) := by
          exact congrArg ((Module.finBasis ℝ E).coord i) hv0
      _ = ∑ a : Fin n, g₀.inner x (e a) (ι.symm (v 0)) *
            (Module.finBasis ℝ E).coord i (ι (e a)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [map_smul, smul_eq_mul]
      _ = ∑ a : Fin n, (Module.finBasis ℝ E).coord i (ι (e a)) *
            g₀.inner x (e a) (ι.symm (v 0)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          ring
  calc (∑ i : Fin (Module.finrank ℝ E),
        F (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i)) ((Module.finBasis ℝ E) i))
      = ∑ i : Fin (Module.finrank ℝ E), ∑ a : Fin n,
          ((Module.finBasis ℝ E).coord i (ι (e a))) *
            F (Tensor0SBundle.Tensor0SSpace.toModel
                (g0FlatCLM (I := I) g₀ x (e a))) ((Module.finBasis ℝ E) i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hexp i]
        set ℓ := IsLinearMap.mk' (fun β => F β ((Module.finBasis ℝ E) i))
          (hFβ ((Module.finBasis ℝ E) i)) with hℓ
        have hFℓ : ∀ β, F β ((Module.finBasis ℝ E) i) = ℓ β := fun β => rfl
        rw [hFℓ, map_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_smul, smul_eq_mul, ← hFℓ]
    _ = ∑ a : Fin n, ∑ i : Fin (Module.finrank ℝ E),
          ((Module.finBasis ℝ E).coord i ((e a : E))) *
            F (Tensor0SBundle.Tensor0SSpace.toModel
                (g0FlatCLM (I := I) g₀ x (e a))) ((Module.finBasis ℝ E) i) :=
        Finset.sum_comm
    _ = ∑ a : Fin n,
          F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))) ((e a : E)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        set ℓ := IsLinearMap.mk'
          (fun z : E => F (Tensor0SBundle.Tensor0SSpace.toModel
            (g0FlatCLM (I := I) g₀ x (e a))) z)
          (hFz (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))) with hℓ
        have hFℓ : ∀ z, F (Tensor0SBundle.Tensor0SSpace.toModel
            (g0FlatCLM (I := I) g₀ x (e a))) z = ℓ z := fun z => rfl
        calc (∑ i : Fin (Module.finrank ℝ E),
              ((Module.finBasis ℝ E).coord i (ι (e a))) *
                F (Tensor0SBundle.Tensor0SSpace.toModel
                    (g0FlatCLM (I := I) g₀ x (e a))) ((Module.finBasis ℝ E) i))
            = ∑ i : Fin (Module.finrank ℝ E),
                ℓ (((Module.finBasis ℝ E).coord i (ι (e a))) • (Module.finBasis ℝ E) i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [map_smul, smul_eq_mul, ← hFℓ]
          _ = ℓ (∑ i : Fin (Module.finrank ℝ E),
                ((Module.finBasis ℝ E).coord i (ι (e a))) • (Module.finBasis ℝ E) i) :=
              (map_sum ℓ _ _).symm
          _ = F (Tensor0SBundle.Tensor0SSpace.toModel
                (g0FlatCLM (I := I) g₀ x (e a))) (ι (e a)) := by
              rw [← hFℓ]
              congr 1
              have hbe := (Module.finBasis ℝ E).sum_repr (ι (e a))
              calc (∑ i : Fin (Module.finrank ℝ E),
                    ((Module.finBasis ℝ E).coord i (ι (e a))) • (Module.finBasis ℝ E) i)
                  = ∑ i : Fin (Module.finrank ℝ E),
                      ((Module.finBasis ℝ E).repr (ι (e a)) i) • (Module.finBasis ℝ E) i := by
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [Module.Basis.coord_apply]
                _ = ι (e a) := hbe

def fibPointwiseBound (g₀ : SmoothRiemannianMetric I M) (x : M) (d : ℕ) (c : ℝ)
    (Z : Tensor0SBundle.Tensor0SSpace d I x) : Prop :=
  0 ≤ c ∧ ∀ w : Fin d → TangentSpace I x,
    |Tensor0SBundle.Tensor0SSpace.toModel Z (fun j => tangentModel (I := I) x (w j))| ≤
      c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
lemma fibPointwiseBound_coframe (g₀ : SmoothRiemannianMetric I M) (x : M) (d : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin d → Fin n) :
    fibPointwiseBound (I := I) g₀ x d 1 (coframeS (I := I) (M := M) g₀ x d e K) := by
  refine ⟨zero_le_one, ?_⟩
  intro w
  have hval : Tensor0SBundle.Tensor0SSpace.toModel
      (coframeS (I := I) (M := M) g₀ x d e K)
        (fun j => tangentModel (I := I) x (w j)) =
      coframeS (I := I) (M := M) g₀ x d e K (fun j => w j) := rfl
  rw [hval, coframeS_apply, one_mul, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => ?_)
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x (e (K j)) (w j)
  have h1 : g₀.inner x (e (K j)) (e (K j)) = 1 := by rw [horth (K j) (K j)]; simp
  rw [h1, Real.sqrt_one, one_mul] at hcs
  exact hcs

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_slotPerm (g₀ : SmoothRiemannianMetric I M) (x : M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) {c : ℝ} {Z : Tensor0SBundle.Tensor0SSpace d I x}
    (hZ : fibPointwiseBound (I := I) g₀ x d c Z) :
    fibPointwiseBound (I := I) g₀ x d c (slotPermCLM (I := I) ρ x Z) := by
  refine ⟨hZ.1, ?_⟩
  intro w
  have hsp : Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) ρ x Z)
      (fun j => tangentModel (I := I) x (w j)) =
      (ContinuousMultilinearMap.domDomCongr ρ (Tensor0SBundle.Tensor0SSpace.toModel Z))
        (fun j => tangentModel (I := I) x (w j)) := by
    rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
  rw [hsp, ContinuousMultilinearMap.domDomCongr_apply]
  have hb := hZ.2 (fun j => w (ρ j))
  refine le_trans hb (le_of_eq ?_)
  congr 1
  exact Equiv.prod_comp ρ (fun j => Real.sqrt (g₀.inner x (w j) (w j)))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_prod_nonneg (g₀ : SmoothRiemannianMetric I M) (x : M) {d : ℕ}
    (w : Fin d → TangentSpace I x) :
    0 ≤ ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
  Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma connectionDifference_flat_factor_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    {CA : ℝ}
    (hpwA : ∀ v w : TangentSpace I x,
      Real.sqrt (g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w)
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        CA * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w))
    (a : Fin n) (v : Fin 2 → TangentSpace I x) :
    |(Tensor0SBundle.TensorRSSpace.toModel (connectionDifferenceFib (I := I) g₁ g₀ x)
        (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
        (fun j => (v j : E))| ≤
      CA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))) := by
  have h1 : Tensor0SBundle.TensorRSSpace.toModel (connectionDifferenceFib (I := I) g₁ g₀ x)
      (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))) =
      Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x) (g0FlatCLM (I := I) g₀ x (e a))) :=
    (toModel_tensorRS_apply (I := I) 1 2 x (connectionDifferenceFib (I := I) g₁ g₀ x)
      (g0FlatCLM (I := I) g₀ x (e a))).symm
  rw [h1]
  have h2 : Tensor0SBundle.Tensor0SSpace.toModel
      ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g₀ x) (g0FlatCLM (I := I) g₀ x (e a)))
      (fun j => (v j : E)) =
      ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        connectionDifferenceFib (I := I) g₁ g₀ x) (g0FlatCLM (I := I) g₀ x (e a))) (fun j => v j) := rfl
  rw [h2, connectionDifferenceFib_apply_eval]
  rw [show (g0FlatCLM (I := I) g₀ x (e a))
      (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1)) =
      cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₀ x (e a))
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1)) from
    (cotangentToDual_apply (I := I) (x := x) _ _).symm]
  rw [cotangentToDual_g0FlatCLM]
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x (e a)
    (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1))
  have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
  rw [h1a, Real.sqrt_one, one_mul] at hcs
  refine le_trans hcs (le_trans (hpwA (v 0) (v 1)) (le_of_eq ?_))
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_connContr21 (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (B : Tensor0SBundle.TensorRSSpace 1 2 I x) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel B
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => tangentModel (I := I) x (v j))| ≤
        CB * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    {c : ℝ} {D : Tensor0SBundle.Tensor0SSpace 3 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 3 c D) :
    fibPointwiseBound (I := I) g₀ x 4 ((n : ℝ) * CB * c) (connContrCLM (I := I) 2 1 x B D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCB) hD.1, ?_⟩
  intro w
  rw [connContrCLM_toModel_apply (I := I) 2 1 x B D
    (fun j => tangentModel (I := I) x (w j))]
  have hfirst : ∀ z : E,
      (Fin.cons z (fun j => tangentModel (I := I) x (w j)) ∘ Fin.castAdd 2 : Fin 3 → E) =
        ![z, tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  have hlast : ∀ z : E,
      (Fin.cons z (fun j => tangentModel (I := I) x (w j)) ∘ Fin.natAdd 3 : Fin 2 → E) =
        ![tangentModel (I := I) x (w 2), tangentModel (I := I) x (w 3)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hlast]
  set F : Tensor0SBundle.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    Tensor0SBundle.Tensor0SSpace.toModel D
        ![z, tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)] *
      (Tensor0SBundle.TensorRSSpace.toModel B β)
        ![tangentModel (I := I) x (w 2), tangentModel (I := I) x (w 3)] with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add, add_apply, mul_add]
    · intro cc β
      rw [hF]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [show (![z₁ + z₂, tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons (z₁ + z₂) ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)] from rfl]
      rw [show (![z₁, tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons z₁ ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)] from rfl]
      rw [show (![z₂, tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons z₂ ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)] from rfl]
      rw [show Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons (z₁ + z₂) ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)]) =
          Tensor0SBundle.Tensor0SSpace.toModel D
              (Fin.cons z₁ ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)]) +
            Tensor0SBundle.Tensor0SSpace.toModel D
              (Fin.cons z₂ ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)]) from
        (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap.cons_add _ z₁ z₂]
      ring
    · intro cc z
      rw [hF]
      simp only
      rw [show (![cc • z, tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons (cc • z) ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)] from rfl]
      rw [show (![z, tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          Fin.cons z ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)] from rfl]
      rw [show Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons (cc • z) ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)]) =
          cc • Tensor0SBundle.Tensor0SSpace.toModel D
            (Fin.cons z ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)]) from
        (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap.cons_smul _ cc z]
      rw [smul_eq_mul, smul_eq_mul]
      ring
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D ![((Module.finBasis ℝ E) i),
          tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)] *
        (Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          ![tangentModel (I := I) x (w 2), tangentModel (I := I) x (w 3)]) =
      ∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a)) from
    dualPair_sum_swap (I := I) g₀ x F hFβ hFz e horth hrepr]
  have hterm : ∀ a : Fin n,
      |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a))| ≤
        CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
    intro a
    rw [hF]
    simp only
    rw [abs_mul]
    have hDterm : |Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)]| ≤
        c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
      have harg : (![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0),
          tangentModel (I := I) x (w 1)] : Fin 3 → E) =
          (fun j => tangentModel (I := I) x
            ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      have hb := hD.2 ![e a, w 0, w 1]
      have hprod : (∏ j, Real.sqrt (g₀.inner x ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) j)
          ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) j))) =
          Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)) := by
        rw [Fin.prod_univ_three]
        have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
        rw [show ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) 0) = e a from rfl,
          show ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) 1) = w 0 from rfl,
          show ((![e a, w 0, w 1] : Fin 3 → TangentSpace I x) 2) = w 1 from rfl,
          h1a, Real.sqrt_one, one_mul]
      rw [hprod] at hb
      exact hb
    have hBterm : |(Tensor0SBundle.TensorRSSpace.toModel B
        (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
        ![tangentModel (I := I) x (w 2), tangentModel (I := I) x (w 3)]| ≤
        CB * (Real.sqrt (g₀.inner x (w 2) (w 2)) * Real.sqrt (g₀.inner x (w 3) (w 3))) := by
      have harg : (![tangentModel (I := I) x (w 2), tangentModel (I := I) x (w 3)] : Fin 2 → E) =
          (fun j => tangentModel (I := I) x ((![w 2, w 3] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      exact hB a ![w 2, w 3]
    calc |Tensor0SBundle.Tensor0SSpace.toModel D
          ![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)]| *
          |(Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
              ![tangentModel (I := I) x (w 2), tangentModel (I := I) x (w 3)]|
        ≤ (c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)))) *
            (CB * (Real.sqrt (g₀.inner x (w 2) (w 2)) * Real.sqrt (g₀.inner x (w 3) (w 3)))) :=
          mul_le_mul hDterm hBterm (abs_nonneg _)
            (mul_nonneg hD.1 (by positivity))
      _ = CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
          rw [Fin.prod_univ_four]
          ring
  calc |∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a))|
      ≤ ∑ a : Fin n,
          |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
            (tangentModel (I := I) x (e a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = (n : ℝ) * CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_connContr11 (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (B : Tensor0SBundle.TensorRSSpace 1 2 I x) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel B
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CB * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    {c : ℝ} {D : Tensor0SBundle.Tensor0SSpace 2 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 2 c D) :
    fibPointwiseBound (I := I) g₀ x 3 ((n : ℝ) * CB * c) (connContrCLM (I := I) 1 1 x B D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCB) hD.1, ?_⟩
  intro w
  rw [connContrCLM_toModel_apply (I := I) 1 1 x B D
    (fun j => tangentModel (I := I) x (w j))]
  have hfirst : ∀ z : E,
      (Fin.cons z (fun j => tangentModel (I := I) x (w j)) ∘ Fin.castAdd 2 : Fin 2 → E) =
        ![z, tangentModel (I := I) x (w 0)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  have hlast : ∀ z : E,
      (Fin.cons z (fun j => tangentModel (I := I) x (w j)) ∘ Fin.natAdd 2 : Fin 2 → E) =
        ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hlast]
  set F : Tensor0SBundle.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    Tensor0SBundle.Tensor0SSpace.toModel D ![z, tangentModel (I := I) x (w 0)] *
      (Tensor0SBundle.TensorRSSpace.toModel B β)
        ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2)] with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add, add_apply, mul_add]
    · intro cc β
      rw [hF]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [show (![z₁ + z₂, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (z₁ + z₂) ![tangentModel (I := I) x (w 0)] from rfl,
        show (![z₁, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₁ ![tangentModel (I := I) x (w 0)] from rfl,
        show (![z₂, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₂ ![tangentModel (I := I) x (w 0)] from rfl]
      rw [show Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons (z₁ + z₂) ![tangentModel (I := I) x (w 0)]) =
          Tensor0SBundle.Tensor0SSpace.toModel D
              (Fin.cons z₁ ![tangentModel (I := I) x (w 0)]) +
            Tensor0SBundle.Tensor0SSpace.toModel D
              (Fin.cons z₂ ![tangentModel (I := I) x (w 0)]) from
        (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap.cons_add _ z₁ z₂]
      ring
    · intro cc z
      rw [hF]
      simp only
      rw [show (![cc • z, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (cc • z) ![tangentModel (I := I) x (w 0)] from rfl,
        show (![z, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z ![tangentModel (I := I) x (w 0)] from rfl]
      rw [show Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons (cc • z) ![tangentModel (I := I) x (w 0)]) =
          cc • Tensor0SBundle.Tensor0SSpace.toModel D
            (Fin.cons z ![tangentModel (I := I) x (w 0)]) from
        (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap.cons_smul _ cc z]
      rw [smul_eq_mul, smul_eq_mul]
      ring
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
          ![((Module.finBasis ℝ E) i), tangentModel (I := I) x (w 0)] *
        (Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2)]) =
      ∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a)) from
    dualPair_sum_swap (I := I) g₀ x F hFβ hFz e horth hrepr]
  have hterm : ∀ a : Fin n,
      |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a))| ≤
        CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
    intro a
    rw [hF]
    simp only
    rw [abs_mul]
    have hDterm : |Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0)]| ≤
        c * Real.sqrt (g₀.inner x (w 0) (w 0)) := by
      have harg : (![tangentModel (I := I) x (e a),
          tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          (fun j => tangentModel (I := I) x
            ((![e a, w 0] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      have hb := hD.2 ![e a, w 0]
      have hprod : (∏ j, Real.sqrt (g₀.inner x ((![e a, w 0] : Fin 2 → TangentSpace I x) j)
          ((![e a, w 0] : Fin 2 → TangentSpace I x) j))) =
          Real.sqrt (g₀.inner x (w 0) (w 0)) := by
        rw [Fin.prod_univ_two]
        have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
        rw [show ((![e a, w 0] : Fin 2 → TangentSpace I x) 0) = e a from rfl,
          show ((![e a, w 0] : Fin 2 → TangentSpace I x) 1) = w 0 from rfl,
          h1a, Real.sqrt_one, one_mul]
      rw [hprod] at hb
      exact hb
    have hBterm : |(Tensor0SBundle.TensorRSSpace.toModel B
        (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
        ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2)]| ≤
        CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2))) := by
      have harg : (![tangentModel (I := I) x (w 1),
          tangentModel (I := I) x (w 2)] : Fin 2 → E) =
          (fun j => tangentModel (I := I) x
            ((![w 1, w 2] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      exact hB a ![w 1, w 2]
    calc |Tensor0SBundle.Tensor0SSpace.toModel D
          ![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0)]| *
          |(Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
              ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2)]|
        ≤ (c * Real.sqrt (g₀.inner x (w 0) (w 0))) *
            (CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2)))) :=
          mul_le_mul hDterm hBterm (abs_nonneg _)
            (mul_nonneg hD.1 (by positivity))
      _ = CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
          rw [Fin.prod_univ_three]
          ring
  calc |∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a))|
      ≤ ∑ a : Fin n,
          |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
            (tangentModel (I := I) x (e a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = (n : ℝ) * CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fibPointwiseBound_connContr12 (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (B : Tensor0SBundle.TensorRSSpace 1 3 I x) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : ∀ (a : Fin n) (v : Fin 3 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel B
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CB * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1)) *
          Real.sqrt (g₀.inner x (v 2) (v 2))))
    {c : ℝ} {D : Tensor0SBundle.Tensor0SSpace 2 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 2 c D) :
    fibPointwiseBound (I := I) g₀ x 4 ((n : ℝ) * CB * c) (connContrCLM (I := I) 1 2 x B D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCB) hD.1, ?_⟩
  intro w
  rw [connContrCLM_toModel_apply (I := I) 1 2 x B D
    (fun j => tangentModel (I := I) x (w j))]
  have hfirst : ∀ z : E,
      (Fin.cons z (fun j => tangentModel (I := I) x (w j)) ∘ Fin.castAdd 3 : Fin 2 → E) =
        ![z, tangentModel (I := I) x (w 0)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  have hlast : ∀ z : E,
      (Fin.cons z (fun j => tangentModel (I := I) x (w j)) ∘ Fin.natAdd 2 : Fin 3 → E) =
        ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2),
          tangentModel (I := I) x (w 3)] := by
    intro z
    funext j
    fin_cases j <;> rfl
  simp only [hfirst, hlast]
  set F : Tensor0SBundle.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    Tensor0SBundle.Tensor0SSpace.toModel D ![z, tangentModel (I := I) x (w 0)] *
      (Tensor0SBundle.TensorRSSpace.toModel B β)
        ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2),
          tangentModel (I := I) x (w 3)] with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add, add_apply, mul_add]
    · intro cc β
      rw [hF]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [show (![z₁ + z₂, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (z₁ + z₂) ![tangentModel (I := I) x (w 0)] from rfl,
        show (![z₁, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₁ ![tangentModel (I := I) x (w 0)] from rfl,
        show (![z₂, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z₂ ![tangentModel (I := I) x (w 0)] from rfl]
      rw [show Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons (z₁ + z₂) ![tangentModel (I := I) x (w 0)]) =
          Tensor0SBundle.Tensor0SSpace.toModel D
              (Fin.cons z₁ ![tangentModel (I := I) x (w 0)]) +
            Tensor0SBundle.Tensor0SSpace.toModel D
              (Fin.cons z₂ ![tangentModel (I := I) x (w 0)]) from
        (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap.cons_add _ z₁ z₂]
      ring
    · intro cc z
      rw [hF]
      simp only
      rw [show (![cc • z, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons (cc • z) ![tangentModel (I := I) x (w 0)] from rfl,
        show (![z, tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          Fin.cons z ![tangentModel (I := I) x (w 0)] from rfl]
      rw [show Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons (cc • z) ![tangentModel (I := I) x (w 0)]) =
          cc • Tensor0SBundle.Tensor0SSpace.toModel D
            (Fin.cons z ![tangentModel (I := I) x (w 0)]) from
        (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap.cons_smul _ cc z]
      rw [smul_eq_mul, smul_eq_mul]
      ring
  rw [show (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
          ![((Module.finBasis ℝ E) i), tangentModel (I := I) x (w 0)] *
        (Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2),
            tangentModel (I := I) x (w 3)]) =
      ∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a)) from
    dualPair_sum_swap (I := I) g₀ x F hFβ hFz e horth hrepr]
  have hterm : ∀ a : Fin n,
      |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a))| ≤
        CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
    intro a
    rw [hF]
    simp only
    rw [abs_mul]
    have hDterm : |Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0)]| ≤
        c * Real.sqrt (g₀.inner x (w 0) (w 0)) := by
      have harg : (![tangentModel (I := I) x (e a),
          tangentModel (I := I) x (w 0)] : Fin 2 → E) =
          (fun j => tangentModel (I := I) x
            ((![e a, w 0] : Fin 2 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      have hb := hD.2 ![e a, w 0]
      have hprod : (∏ j, Real.sqrt (g₀.inner x ((![e a, w 0] : Fin 2 → TangentSpace I x) j)
          ((![e a, w 0] : Fin 2 → TangentSpace I x) j))) =
          Real.sqrt (g₀.inner x (w 0) (w 0)) := by
        rw [Fin.prod_univ_two]
        have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
        rw [show ((![e a, w 0] : Fin 2 → TangentSpace I x) 0) = e a from rfl,
          show ((![e a, w 0] : Fin 2 → TangentSpace I x) 1) = w 0 from rfl,
          h1a, Real.sqrt_one, one_mul]
      rw [hprod] at hb
      exact hb
    have hBterm : |(Tensor0SBundle.TensorRSSpace.toModel B
        (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
        ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2),
          tangentModel (I := I) x (w 3)]| ≤
        CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2)) *
          Real.sqrt (g₀.inner x (w 3) (w 3))) := by
      have harg : (![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2),
          tangentModel (I := I) x (w 3)] : Fin 3 → E) =
          (fun j => tangentModel (I := I) x
            ((![w 1, w 2, w 3] : Fin 3 → TangentSpace I x) j)) := by
        funext j
        fin_cases j <;> rfl
      rw [harg]
      exact hB a ![w 1, w 2, w 3]
    calc |Tensor0SBundle.Tensor0SSpace.toModel D
          ![tangentModel (I := I) x (e a), tangentModel (I := I) x (w 0)]| *
          |(Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
              ![tangentModel (I := I) x (w 1), tangentModel (I := I) x (w 2),
                tangentModel (I := I) x (w 3)]|
        ≤ (c * Real.sqrt (g₀.inner x (w 0) (w 0))) *
            (CB * (Real.sqrt (g₀.inner x (w 1) (w 1)) * Real.sqrt (g₀.inner x (w 2) (w 2)) *
              Real.sqrt (g₀.inner x (w 3) (w 3)))) :=
          mul_le_mul hDterm hBterm (abs_nonneg _)
            (mul_nonneg hD.1 (by positivity))
      _ = CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
          rw [Fin.prod_univ_four]
          ring
  calc |∑ a : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
          (tangentModel (I := I) x (e a))|
      ≤ ∑ a : Fin n,
          |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a)))
            (tangentModel (I := I) x (e a))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = (n : ℝ) * CB * c * ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma cometricDoubleTrace_toModel_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    {q : ℝ} (_hq : 0 ≤ q)
    (hqb : ∀ b : Fin n,
      Real.sqrt (g₀.inner x
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)))
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)))) ≤ q)
    {c : ℝ} {Z : Tensor0SBundle.Tensor0SSpace 4 I x}
    (hZ : fibPointwiseBound (I := I) g₀ x 4 c Z)
    (w : Fin 2 → TangentSpace I x) :
    |Tensor0SBundle.Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₁ 2 x Z)
        (fun j => tangentModel (I := I) x (w j))| ≤
      (n : ℝ) * q * c *
        (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
  rw [cometricDoubleTraceFib_toModel, modelDoubleTrace_apply]
  set F : Tensor0SBundle.Tensor0SModel 1 ℝ E → E → ℝ := fun β z =>
    Tensor0SBundle.Tensor0SSpace.toModel Z
      (Fin.cons (cometricLmodel (I := I) g₁ x β)
        (Fin.cons z ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)])) with hF
  have hFβ : ∀ z : E, IsLinearMap ℝ (fun β => F β z) := by
    intro z
    constructor
    · intro β₁ β₂
      rw [hF]
      simp only [map_add]
      exact (Tensor0SBundle.Tensor0SSpace.toModel Z).toMultilinearMap.cons_add _ _ _
    · intro cc β
      rw [hF]
      simp only [map_smul]
      exact (Tensor0SBundle.Tensor0SSpace.toModel Z).toMultilinearMap.cons_smul _ _ _
  have hFz : ∀ β, IsLinearMap ℝ (fun z : E => F β z) := by
    intro β
    have hupd : ∀ z : E,
        (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons z ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)]) : Fin 4 → E) =
        Function.update (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons (0 : E) ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)])) 1 z := by
      intro z
      funext j
      fin_cases j <;> rfl
    constructor
    · intro z₁ z₂
      rw [hF]
      simp only
      rw [hupd (z₁ + z₂), hupd z₁, hupd z₂]
      exact (Tensor0SBundle.Tensor0SSpace.toModel Z).map_update_add _ 1 z₁ z₂
    · intro cc z
      rw [hF]
      simp only
      rw [hupd (cc • z), hupd z, smul_eq_mul]
      have := (Tensor0SBundle.Tensor0SSpace.toModel Z).map_update_smul
        (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons (0 : E) ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)])) 1 cc z
      rw [this, smul_eq_mul]
  have hswap : (∑ k : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel Z
        (Fin.cons (cometricLmodel (I := I) g₁ x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k)
            (fun j => tangentModel (I := I) x (w j))))) =
      ∑ b : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e b)))
          (tangentModel (I := I) x (e b)) := by
    have hargs : ∀ (z : E) (β : Tensor0SBundle.Tensor0SModel 1 ℝ E),
        (Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons z (fun j => tangentModel (I := I) x (w j))) :
          Fin 4 → E) =
        Fin.cons (cometricLmodel (I := I) g₁ x β)
          (Fin.cons z ![tangentModel (I := I) x (w 0),
            tangentModel (I := I) x (w 1)]) := by
      intro z β
      funext j
      fin_cases j <;> rfl
    have hpre : (∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel Z
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k)
              (fun j => tangentModel (I := I) x (w j))))) =
        ∑ k : Fin (Module.finrank ℝ E),
          F (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)) ((Module.finBasis ℝ E) k) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hF]
      simp only
      rw [hargs]
    rw [hpre]
    exact dualPair_sum_swap (I := I) g₀ x F hFβ hFz e horth hrepr
  rw [hswap]
  have hterm : ∀ b : Fin n,
      |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e b)))
          (tangentModel (I := I) x (e b))| ≤
        q * c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
    intro b
    rw [hF]
    simp only
    have hcml : cometricLmodel (I := I) g₁ x
        (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e b))) =
        tangentModel (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b))) := by
      with_unfolding_all
        change tangentModel (I := I) x
              (inverseMetricSharpFib (I := I) g₁ x
                (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x)
                  (Tensor0SBundle.Tensor0SSpace.toModel
                    (g0FlatCLM (I := I) g₀ x (e b))))) = _
      rw [Tensor0SBundle.Tensor0SSpace.ofModel_toModel]
    rw [hcml]
    set qb : TangentSpace I x :=
      inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)) with hqbdef
    have harg : (Fin.cons (tangentModel (I := I) x qb)
        (Fin.cons (tangentModel (I := I) x (e b))
          ![tangentModel (I := I) x (w 0), tangentModel (I := I) x (w 1)]) : Fin 4 → E) =
        (fun j => tangentModel (I := I) x
          ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) j)) := by
      funext j
      fin_cases j <;> rfl
    rw [harg]
    have hb := hZ.2 ![qb, e b, w 0, w 1]
    have hprod : (∏ j, Real.sqrt (g₀.inner x ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) j)
        ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) j))) =
        Real.sqrt (g₀.inner x qb qb) *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
      rw [Fin.prod_univ_four]
      have h1b : g₀.inner x (e b) (e b) = 1 := by rw [horth b b]; simp
      rw [show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 0) = qb from rfl,
        show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 1) = e b from rfl,
        show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 2) = w 0 from rfl,
        show ((![qb, e b, w 0, w 1] : Fin 4 → TangentSpace I x) 3) = w 1 from rfl,
        h1b, Real.sqrt_one]
      ring
    rw [hprod] at hb
    refine le_trans hb ?_
    have hqb_le := hqb b
    rw [← hqbdef] at hqb_le
    have hwprod : 0 ≤ Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc c * (Real.sqrt (g₀.inner x qb qb) *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))))
        ≤ c * (q * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hZ.1
          exact mul_le_mul_of_nonneg_right hqb_le hwprod
      _ = q * c * (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
          ring
  calc |∑ b : Fin n,
        F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e b)))
          (tangentModel (I := I) x (e b))|
      ≤ ∑ b : Fin n,
          |F (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e b)))
            (tangentModel (I := I) x (e b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, q * c *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) :=
        Finset.sum_le_sum (fun b _ => hterm b)
    _ = (n : ℝ) * q * c *
          (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma fourTrace_toModel_bound (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    {q : ℝ} (hq : 0 ≤ q)
    (hqb : ∀ b : Fin n,
      Real.sqrt (g₀.inner x
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)))
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)))) ≤ q)
    {c : ℝ} {Z : Tensor0SBundle.Tensor0SSpace 4 I x}
    (hZ : fibPointwiseBound (I := I) g₀ x 4 c Z)
    (w : Fin 2 → TangentSpace I x) :
    |Tensor0SBundle.Tensor0SSpace.toModel
        (ricciCometricFourTraceCLM (I := I) g₁ x Z)
          (fun j => tangentModel (I := I) x (w j))| ≤
      2 * (n : ℝ) * q * c *
        (Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1))) := by
  have hexpand : ricciCometricFourTraceCLM (I := I) g₁ x Z =
      ((1 : ℝ) / 2) •
        (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) cdPerm40231 x Z)
          + cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) cdPerm40321 x Z)
          - cometricDoubleTraceFib (I := I) g₁ 2 x Z
          - cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) cdPerm42301 x Z)) := rfl
  rw [hexpand, Tensor0SBundle.Tensor0SSpace.toModel_smul,
    Tensor0SBundle.Tensor0SSpace.toModel_sub, Tensor0SBundle.Tensor0SSpace.toModel_sub,
    Tensor0SBundle.Tensor0SSpace.toModel_add]
  rw [smul_apply, sub_apply, sub_apply, add_apply]
  set t₁ := Tensor0SBundle.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) cdPerm40231 x Z))
    (fun j => (w j : E)) with ht₁
  set t₂ := Tensor0SBundle.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) cdPerm40321 x Z))
    (fun j => (w j : E)) with ht₂
  set t₃ := Tensor0SBundle.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x Z) (fun j => (w j : E)) with ht₃
  set t₄ := Tensor0SBundle.Tensor0SSpace.toModel
    (cometricDoubleTraceFib (I := I) g₁ 2 x (slotPermCLM (I := I) cdPerm42301 x Z))
    (fun j => (w j : E)) with ht₄
  set W : ℝ := Real.sqrt (g₀.inner x (w 0) (w 0)) * Real.sqrt (g₀.inner x (w 1) (w 1)) with hW
  have hW_nn : 0 ≤ W := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb₁ : |t₁| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hq hqb
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm40231 hZ) w
  have hb₂ : |t₂| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hq hqb
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm40321 hZ) w
  have hb₃ : |t₃| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hq hqb hZ w
  have hb₄ : |t₄| ≤ (n : ℝ) * q * c * W :=
    cometricDoubleTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr hq hqb
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm42301 hZ) w
  have htotal : |t₁ + t₂ - t₃ - t₄| ≤ 4 * ((n : ℝ) * q * c * W) := by
    have h12 : |t₁ + t₂| ≤ |t₁| + |t₂| := abs_add_le t₁ t₂
    have h123 : |t₁ + t₂ - t₃| ≤ |t₁ + t₂| + |t₃| := by
      rw [sub_eq_add_neg]
      refine le_trans (abs_add_le _ _) (le_of_eq ?_)
      rw [abs_neg]
    have h1234 : |t₁ + t₂ - t₃ - t₄| ≤ |t₁ + t₂ - t₃| + |t₄| := by
      rw [sub_eq_add_neg (t₁ + t₂ - t₃) t₄]
      refine le_trans (abs_add_le _ _) (le_of_eq ?_)
      rw [abs_neg]
    linarith
  rw [smul_eq_mul, abs_mul, show |(1 : ℝ) / 2| = 1 / 2 from by norm_num]
  calc (1 / 2 : ℝ) * |t₁ + t₂ - t₃ - t₄| ≤ (1 / 2 : ℝ) * (4 * ((n : ℝ) * q * c * W)) :=
        mul_le_mul_of_nonneg_left htotal (by norm_num)
    _ = 2 * (n : ℝ) * q * c * W := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma fibPointwiseBound_order1CLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (A : Tensor0SBundle.TensorRSSpace 1 2 I x) {CA : ℝ} (hCA : 0 ≤ CA)
    (hAf : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel A
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    {c : ℝ} {D : Tensor0SBundle.Tensor0SSpace 3 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 3 c D) :
    fibPointwiseBound (I := I) g₀ x 4 (5 * ((n : ℝ) * CA * c))
      (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A D) := by
  have h₁ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm40312
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3102 hD))
  have h₂ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm40213
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3120 hD))
  have h₃ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm42301
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf hD)
  have h₄ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm41302
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3102 hD))
  have h₅ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm41203
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3120 hD))
  have hval : linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A D =
      -(slotPermCLM (I := I) cdPerm40312 x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3102 x D))
        + slotPermCLM (I := I) cdPerm40213 x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3120 x D))
        + slotPermCLM (I := I) cdPerm42301 x (connContrCLM (I := I) 2 1 x A D)
        + slotPermCLM (I := I) cdPerm41302 x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3102 x D))
        + slotPermCLM (I := I) cdPerm41203 x
          (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3120 x D))) := rfl
  refine ⟨mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCA) hD.1), ?_⟩
  intro w
  rw [hval, Tensor0SBundle.Tensor0SSpace.toModel_neg, Tensor0SBundle.Tensor0SSpace.toModel_add,
    Tensor0SBundle.Tensor0SSpace.toModel_add, Tensor0SBundle.Tensor0SSpace.toModel_add,
    Tensor0SBundle.Tensor0SSpace.toModel_add]
  rw [neg_apply, add_apply, add_apply, add_apply, add_apply, abs_neg]
  set P4 : ℝ := ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) with hP4
  have hP4nn : 0 ≤ P4 := fibPointwiseBound_prod_nonneg (I := I) g₀ x w
  have b₁ := h₁.2 w
  have b₂ := h₂.2 w
  have b₃ := h₃.2 w
  have b₄ := h₄.2 w
  have b₅ := h₅.2 w
  rw [← hP4] at b₁ b₂ b₃ b₄ b₅
  set v₁ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm40312 x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3102 x D)))
    (fun j => tangentModel (I := I) x (w j)) with hv₁
  set v₂ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm40213 x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3120 x D)))
    (fun j => tangentModel (I := I) x (w j)) with hv₂
  set v₃ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm42301 x (connContrCLM (I := I) 2 1 x A D))
    (fun j => tangentModel (I := I) x (w j)) with hv₃
  set v₄ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm41302 x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3102 x D)))
    (fun j => tangentModel (I := I) x (w j)) with hv₄
  set v₅ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm41203 x
      (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) cdPerm3120 x D)))
    (fun j => tangentModel (I := I) x (w j)) with hv₅
  have habs : |v₁ + v₂ + v₃ + v₄ + v₅| ≤ |v₁| + |v₂| + |v₃| + |v₄| + |v₅| := by
    have i1 : |v₁ + v₂| ≤ |v₁| + |v₂| := abs_add_le _ _
    have i2 : |v₁ + v₂ + v₃| ≤ |v₁ + v₂| + |v₃| := abs_add_le _ _
    have i3 : |v₁ + v₂ + v₃ + v₄| ≤ |v₁ + v₂ + v₃| + |v₄| := abs_add_le _ _
    have i4 : |v₁ + v₂ + v₃ + v₄ + v₅| ≤ |v₁ + v₂ + v₃ + v₄| + |v₅| := abs_add_le _ _
    linarith
  calc |v₁ + v₂ + v₃ + v₄ + v₅| ≤ |v₁| + |v₂| + |v₃| + |v₄| + |v₅| := habs
    _ ≤ 5 * ((n : ℝ) * CA * c) * P4 := by linarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma fibPointwiseBound_order0CLM (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (hrepr : ∀ v : TangentSpace I x, v = ∑ a : Fin n, g₀.inner x (e a) v • e a)
    (A : Tensor0SBundle.TensorRSSpace 1 2 I x) {CA : ℝ} (hCA : 0 ≤ CA)
    (hAf : ∀ (a : Fin n) (v : Fin 2 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel A
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1))))
    (DA : Tensor0SBundle.TensorRSSpace 1 3 I x) {CDA : ℝ} (hCDA : 0 ≤ CDA)
    (hDAf : ∀ (a : Fin n) (v : Fin 3 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel DA
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        CDA * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1)) *
          Real.sqrt (g₀.inner x (v 2) (v 2))))
    {c : ℝ} {D : Tensor0SBundle.Tensor0SSpace 2 I x}
    (hD : fibPointwiseBound (I := I) g₀ x 2 c D) :
    fibPointwiseBound (I := I) g₀ x 4
      (6 * ((n : ℝ) * CA * ((n : ℝ) * CA * c)) + 2 * ((n : ℝ) * CDA * c))
      (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DA D) := by
  have hDswap := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm210 hD
  have hinn := fibPointwiseBound_connContr11 (I := I) g₀ x e horth hrepr A hCA hAf hD
  have hinn' := fibPointwiseBound_connContr11 (I := I) g₀ x e horth hrepr A hCA hAf hDswap
  have hu₃ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm43201
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3102 hinn))
  have hu₄ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm42301
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3102 hinn'))
  have hu₅ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm43102
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3120 hinn))
  have hu₆ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm41302
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf hinn')
  have hu₇ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm41203
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf hinn)
  have hu₈ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm42103
    (fibPointwiseBound_connContr21 (I := I) g₀ x e horth hrepr A hCA hAf
      (fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm3120 hinn'))
  have hu₁ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm43012
    (fibPointwiseBound_connContr12 (I := I) g₀ x e horth hrepr DA hCDA hDAf hD)
  have hu₂ := fibPointwiseBound_slotPerm (I := I) g₀ x cdPerm42013
    (fibPointwiseBound_connContr12 (I := I) g₀ x e horth hrepr DA hCDA hDAf hDswap)
  have hval : linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DA D =
      (slotPermCLM (I := I) cdPerm43201 x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) cdPerm3102 x (connContrCLM (I := I) 1 1 x A D)))
        + slotPermCLM (I := I) cdPerm42301 x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) cdPerm3102 x
              (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) cdPerm210 x D))))
        + slotPermCLM (I := I) cdPerm43102 x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) cdPerm3120 x (connContrCLM (I := I) 1 1 x A D)))
        + slotPermCLM (I := I) cdPerm41302 x
          (connContrCLM (I := I) 2 1 x A
            (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) cdPerm210 x D)))
        + slotPermCLM (I := I) cdPerm41203 x
          (connContrCLM (I := I) 2 1 x A (connContrCLM (I := I) 1 1 x A D))
        + slotPermCLM (I := I) cdPerm42103 x
          (connContrCLM (I := I) 2 1 x A
            (slotPermCLM (I := I) cdPerm3120 x
              (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) cdPerm210 x D)))))
      - slotPermCLM (I := I) cdPerm43012 x (connContrCLM (I := I) 1 2 x DA D)
      - slotPermCLM (I := I) cdPerm42013 x
          (connContrCLM (I := I) 1 2 x DA (slotPermCLM (I := I) cdPerm210 x D)) := rfl
  refine ⟨add_nonneg
    (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCA)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCA) hD.1)))
    (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hCDA) hD.1)), ?_⟩
  intro w
  rw [hval, Tensor0SBundle.Tensor0SSpace.toModel_sub, Tensor0SBundle.Tensor0SSpace.toModel_sub,
    Tensor0SBundle.Tensor0SSpace.toModel_add, Tensor0SBundle.Tensor0SSpace.toModel_add,
    Tensor0SBundle.Tensor0SSpace.toModel_add, Tensor0SBundle.Tensor0SSpace.toModel_add,
    Tensor0SBundle.Tensor0SSpace.toModel_add]
  rw [sub_apply, sub_apply, add_apply, add_apply, add_apply, add_apply, add_apply]
  set P4 : ℝ := ∏ j, Real.sqrt (g₀.inner x (w j) (w j)) with hP4
  have hP4nn : 0 ≤ P4 := fibPointwiseBound_prod_nonneg (I := I) g₀ x w
  have b₃ := hu₃.2 w
  have b₄ := hu₄.2 w
  have b₅ := hu₅.2 w
  have b₆ := hu₆.2 w
  have b₇ := hu₇.2 w
  have b₈ := hu₈.2 w
  have b₁ := hu₁.2 w
  have b₂ := hu₂.2 w
  rw [← hP4] at b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  set y₃ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm43201 x
      (connContrCLM (I := I) 2 1 x A
        (slotPermCLM (I := I) cdPerm3102 x (connContrCLM (I := I) 1 1 x A D))))
    (fun j => tangentModel (I := I) x (w j)) with hy₃
  set y₄ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm42301 x
      (connContrCLM (I := I) 2 1 x A
        (slotPermCLM (I := I) cdPerm3102 x
          (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) cdPerm210 x D)))))
    (fun j => tangentModel (I := I) x (w j)) with hy₄
  set y₅ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm43102 x
      (connContrCLM (I := I) 2 1 x A
        (slotPermCLM (I := I) cdPerm3120 x (connContrCLM (I := I) 1 1 x A D))))
    (fun j => tangentModel (I := I) x (w j)) with hy₅
  set y₆ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm41302 x
      (connContrCLM (I := I) 2 1 x A
        (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) cdPerm210 x D))))
    (fun j => tangentModel (I := I) x (w j)) with hy₆
  set y₇ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm41203 x
      (connContrCLM (I := I) 2 1 x A (connContrCLM (I := I) 1 1 x A D)))
    (fun j => tangentModel (I := I) x (w j)) with hy₇
  set y₈ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm42103 x
      (connContrCLM (I := I) 2 1 x A
        (slotPermCLM (I := I) cdPerm3120 x
          (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) cdPerm210 x D)))))
    (fun j => tangentModel (I := I) x (w j)) with hy₈
  set y₁ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm43012 x (connContrCLM (I := I) 1 2 x DA D))
    (fun j => tangentModel (I := I) x (w j)) with hy₁
  set y₂ := Tensor0SBundle.Tensor0SSpace.toModel
    (slotPermCLM (I := I) cdPerm42013 x
      (connContrCLM (I := I) 1 2 x DA (slotPermCLM (I := I) cdPerm210 x D)))
    (fun j => tangentModel (I := I) x (w j)) with hy₂
  have habs : |y₃ + y₄ + y₅ + y₆ + y₇ + y₈ - y₁ - y₂| ≤
      |y₃| + |y₄| + |y₅| + |y₆| + |y₇| + |y₈| + |y₁| + |y₂| := by
    have i1 : |y₃ + y₄| ≤ |y₃| + |y₄| := abs_add_le _ _
    have i2 : |y₃ + y₄ + y₅| ≤ |y₃ + y₄| + |y₅| := abs_add_le _ _
    have i3 : |y₃ + y₄ + y₅ + y₆| ≤ |y₃ + y₄ + y₅| + |y₆| := abs_add_le _ _
    have i4 : |y₃ + y₄ + y₅ + y₆ + y₇| ≤ |y₃ + y₄ + y₅ + y₆| + |y₇| := abs_add_le _ _
    have i5 : |y₃ + y₄ + y₅ + y₆ + y₇ + y₈| ≤ |y₃ + y₄ + y₅ + y₆ + y₇| + |y₈| := abs_add_le _ _
    have i6 : |y₃ + y₄ + y₅ + y₆ + y₇ + y₈ - y₁| ≤ |y₃ + y₄ + y₅ + y₆ + y₇ + y₈| + |y₁| := by
      rw [sub_eq_add_neg]
      refine le_trans (abs_add_le _ _) (le_of_eq ?_)
      rw [abs_neg]
    have i7 : |y₃ + y₄ + y₅ + y₆ + y₇ + y₈ - y₁ - y₂| ≤
        |y₃ + y₄ + y₅ + y₆ + y₇ + y₈ - y₁| + |y₂| := by
      rw [sub_eq_add_neg (y₃ + y₄ + y₅ + y₆ + y₇ + y₈ - y₁) y₂]
      refine le_trans (abs_add_le _ _) (le_of_eq ?_)
      rw [abs_neg]
    linarith
  calc |y₃ + y₄ + y₅ + y₆ + y₇ + y₈ - y₁ - y₂|
      ≤ |y₃| + |y₄| + |y₅| + |y₆| + |y₇| + |y₈| + |y₁| + |y₂| := habs
    _ ≤ (6 * ((n : ℝ) * CA * ((n : ℝ) * CA * c)) + 2 * ((n : ℝ) * CDA * c)) * P4 := by
        have e1 : (6 * ((n : ℝ) * CA * ((n : ℝ) * CA * c)) + 2 * ((n : ℝ) * CDA * c)) * P4 =
            ((n : ℝ) * CA * ((n : ℝ) * CA * c) * P4) * 6 + ((n : ℝ) * CDA * c * P4) * 2 := by
          ring
        rw [e1]
        linarith

end UniformBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/FibrePointwise.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/JointSmoothness.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section JointSmoothness

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_add {d : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (A p)) ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (B p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (A p + B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SBundle.Tensor0SModel d ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)).mp (hB p₀ hp₀)
  refine (hA'.2.add hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact ((e.linear ℝ hx).map_add (A p) (B p)).symm
  · exact ((e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_add
      (A p₀) (B p₀)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_sub {d : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (A p)) ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (B p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (A p - B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SBundle.Tensor0SModel d ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)).mp (hB p₀ hp₀)
  refine (hA'.2.sub hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact ((e.linear ℝ hx).map_sub (A p) (B p)).symm
  · exact ((e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_sub
      (A p₀) (B p₀)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_smul {d : ℕ} {S : Set ℝ} (a : ℝ)
    (A : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (a • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SBundle.Tensor0SModel d ℝ E)
    (fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  refine ((contMDiffWithinAt_const (c := a)).smul (I := 𝓘(ℝ, ℝ))
    hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact ((e.linear ℝ hx).map_smul a (A p)).symm
  · exact ((e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      a (A p₀)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_neg {d : ℕ} {S : Set ℝ}
    (A : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (-A p))
      ((Set.univ : Set M) ×ˢ S) := by
  have h := jointField_smul (I := I) (M := M) (d := d) (S := S) (-1 : ℝ) A hA
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 t) ?_
  rw [neg_one_smul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem slotPermField_jointContMDiffOn {d : ℕ} (ρ : Equiv.Perm (Fin d)) {S : Set ℝ}
    (Z : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace d I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1
        (slotPermCLM (I := I) ρ p.1 (Z p)))
      ((Set.univ : Set M) ×ˢ S) := by
  have h := domDomCongrField_jointContMDiffOn (I := I) ρ (S := S) Z hZ
  refine h.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) p.1 t)
    (slotPermCLM_apply (I := I) ρ p.1 (Z p))

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensorProdField_jointContMDiffOn (m k : ℕ) {S : Set ℝ}
    (P : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace m I p.1)
    (Q : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace k I p.1)
    (hP : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel m ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel m ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace m I z) p.1 (P p))
      ((Set.univ : Set M) ×ˢ S))
    (hQ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel k ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel k ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace k I z) p.1 (Q p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + k) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + k) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + k) I z) p.1
        (tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) m
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) k
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (m + k)
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hP' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel m ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace m I z)).mp (hP p₀ hp₀)
  have hQ' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SBundle.Tensor0SModel k ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace k I z)).mp (hQ p₀ hp₀)
  have h_combine : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + k) ℝ E) ∞
      (fun p : M × ℝ => Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SBundle.Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SBundle.Tensor0SSpace m I z) x₀ ⟨p.1, P p⟩).2)
        ((trivializationAt (Tensor0SBundle.Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SBundle.Tensor0SSpace k I z) x₀ ⟨p.1, Q p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    ((contMDiffWithinAt_const (c := Bundle.continuousMultilinearMap.modelProductL
        (𝕜 := ℝ) (F := E) m k)).clm_apply hP'.2).clm_apply hQ'.2
  have hpointwise : ∀ p : M × ℝ,
      p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet →
      (trivializationAt (Tensor0SBundle.Tensor0SModel (m + k) ℝ E)
        (fun z : M => Tensor0SBundle.Tensor0SSpace (m + k) I z) x₀
        ⟨p.1, tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)⟩).2 =
      Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SBundle.Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SBundle.Tensor0SSpace m I z) x₀ ⟨p.1, P p⟩).2)
        ((trivializationAt (Tensor0SBundle.Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SBundle.Tensor0SSpace k I z) x₀ ⟨p.1, Q p⟩).2) := by
    intro p hx
    apply ContinuousMultilinearMap.ext
    intro v
    rw [Bundle.continuousMultilinearMap.modelProductL_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ p.1 with hsymmL
    change (Tensor0SBundle.Tensor0SSpace.toModel (P p))
          (fun i => symmL ((v ∘ Fin.castAdd k) i)) *
        (Tensor0SBundle.Tensor0SSpace.toModel (Q p))
          (fun i => symmL ((v ∘ Fin.natAdd m) i)) =
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
        (Tensor0SBundle.Tensor0SSpace.toModel (P p))
        (Tensor0SBundle.Tensor0SSpace.toModel (Q p)))
        (fun i => symmL (v i))
    rfl
  refine h_combine.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact hpointwise p hx
  · exact hpointwise p₀ (by rw [← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem connContrField_jointContMDiffOn (m k : ℕ) {S : Set ℝ}
    (Bf : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace 1 (k + 1) I p.1)
    (hBf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 (k + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 (k + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 (k + 1) I z) p.1 (Bf p))
      ((Set.univ : Set M) ×ˢ S))
    (Df : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace (m + 1) I p.1)
    (hDf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1) I z) p.1 (Df p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + 1 + k) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1 + k) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k) I z) p.1
        (connContrCLM (I := I) m k p.1 (Bf p) (Df p)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hΨ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 (m + 1 + k + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 (m + 1 + k + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I z) p.1
        (show Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I p.1 from
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) p.1 (Df p)).comp
            (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
                Tensor0SBundle.Tensor0SSpace (k + 1) I p.1 from Bf p)))
      ((Set.univ : Set M) ×ˢ S) := by
    apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
      (F₁ := Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)
      (F₂ := Tensor0SBundle.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k + 1) I z)
      (φ := fun p : M × ℝ =>
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) p.1 (Df p)).comp
          (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I p.1 from Bf p))
      (S := S)
    intro om
    have homj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) p.1 (om p.1))
        ((Set.univ : Set M) ×ˢ S) :=
      om.contMDiff.comp_contMDiffOn contMDiffOn_fst
    have hBom : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (k + 1) ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (k + 1) ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace (k + 1) I z) p.1
          ((show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I p.1 from Bf p) (om p.1)))
        ((Set.univ : Set M) ×ˢ S) :=
      ContMDiffOn.clm_bundle_apply (b := Prod.fst) hBf homj
    have hprod := tensorProdField_jointContMDiffOn (I := I) (M := M) (m + 1) (k + 1) (S := S)
      (fun p => Df p)
      (fun p => (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
          Tensor0SBundle.Tensor0SSpace (k + 1) I p.1 from Bf p) (om p.1))
      hDf hBom
    refine hprod.congr (fun p _ => ?_)
    exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k + 1) I z) p.1 t) rfl
  have hTr := contractTraceField_jointContMDiffOn (I := I) 0 (m + 1 + k) (S := S)
    (fun p : M × ℝ =>
      (show Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I p.1 from
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) p.1 (Df p)).comp
          (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I p.1 from Bf p)))
    hΨ
  have hunit : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 0 I z) p.1
        (DifferentialGeometry.Geometry.Connection.unitZeroSec (I := I) (M := M) p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (DifferentialGeometry.Geometry.Connection.unitZeroSec (I := I)
      (M := M)).contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hEval := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hTr hunit
  refine hEval.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1 + k) ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k) I z) p.1 t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 2 I z) p.1
        ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  let φ : ∀ p : M × ℝ,
      Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I p.1 :=
    fun p =>
      (show Tensor0SBundle.Tensor0SSpace 1 I p.1 →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I p.1 from
        raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1).comp
          ((g0FlatCLM (I := I) g₀ p.1).comp
            (inverseMetricSharpFib (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
  have happly : ∀ om : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 1 ℝ E,
      (fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)⟯,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1 (φ p (om p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro om
    have homj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) p.1 (om p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      om.contMDiff.comp_contMDiffOn contMDiffOn_fst
    have hsharpom := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
      (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') homj
    have hflatj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] Tensor0SBundle.Tensor0SModel 1 ℝ E)
          (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SBundle.Tensor0SSpace 1 I z) p.1
          (g0FlatCLM (I := I) g₀ p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (g0FlatField_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
    have hflatom := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hflatj hsharpom
    have hkosom := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
      (correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hflatom
    refine hkosom.congr (fun p _ => ?_)
    rfl
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 1 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := φ)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    happly
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 2 I z) p.1 t) ?_
  dsimp only [φ]
  rw [connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)]
  rw [operatorFieldComposition_toSection, raisedKoszul_toSection, sharpFlatEndoCc_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connIns_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 4 I z) p.1
        (show Tensor0SBundle.TensorRSSpace 3 4 I p.1 from
          connContrCLM (I := I) 2 1 p.1
            ((connectionDifferenceSection (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro D
  have hD : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z) p.1 (D p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    D.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h := connContrField_jointContMDiffOn (I := I) 2 1
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p => (connectionDifferenceSection (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
    (connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ')
    (fun p => D p.1) hD
  refine h.congr (fun p _ => ?_)
  exact congrArg (fun z => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun x : M => Tensor0SBundle.Tensor0SSpace 4 I x) p.1 z) rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covGradConnectionDifference_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 3 I z) p.1
        ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have h := covGrad_step_jointContMDiffOn (I := I) (M := M) g₀ 1 2
    (fun s => connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ')
  exact h

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem order1CLM_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Z : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace 3 I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) p.1
        (linearizedRicciConnectionDifferenceOrder1CLM (I := I) p.1
          ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
          (Z p)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  set Af : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace 1 2 I p.1 :=
    fun p => (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1
    with hAf
  have hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 2 I z) p.1 (Af p))
      ((Set.univ : Set M) ×ˢ S) :=
    connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hpre102 := slotPermField_jointContMDiffOn (I := I) cdPerm3102 (S := S) Z hZ
  have hpre120 := slotPermField_jointContMDiffOn (I := I) cdPerm3120 (S := S) Z hZ
  have h₁ := slotPermField_jointContMDiffOn (I := I) cdPerm40312 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3102 p.1 (Z p)) hpre102)
  have h₂ := slotPermField_jointContMDiffOn (I := I) cdPerm40213 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3120 p.1 (Z p)) hpre120)
  have h₃ := slotPermField_jointContMDiffOn (I := I) cdPerm42301 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA (fun p => Z p) hZ)
  have h₄ := slotPermField_jointContMDiffOn (I := I) cdPerm41302 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3102 p.1 (Z p)) hpre102)
  have h₅ := slotPermField_jointContMDiffOn (I := I) cdPerm41203 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3120 p.1 (Z p)) hpre120)
  have hsum := jointField_neg (I := I) (M := M) (d := 4) (S := S) _
    (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
      (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
        (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
          (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _ h₁ h₂) h₃) h₄) h₅)
  refine hsum.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) p.1 t) rfl

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
private theorem order0CLM_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Z : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace 2 I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) p.1
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) p.1
          ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
          ((covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1)
          (Z p)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  set Af : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace 1 2 I p.1 :=
    fun p => (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1
    with hAf
  set DAf : ∀ p : M × ℝ, Tensor0SBundle.TensorRSSpace 1 3 I p.1 :=
    fun p => (covGrad (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1
    with hDAf
  have hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 2 I z) p.1 (Af p))
      ((Set.univ : Set M) ×ˢ S) :=
    connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hDA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 3 I z) p.1 (DAf p))
      ((Set.univ : Set M) ×ˢ S) :=
    covGradConnectionDifference_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hZswap := slotPermField_jointContMDiffOn (I := I) cdPerm210 (S := S) Z hZ
  have hinnJ := connContrField_jointContMDiffOn (I := I) 1 1 (S := S) Af hA (fun p => Z p) hZ
  have hinnJ' := connContrField_jointContMDiffOn (I := I) 1 1 (S := S) Af hA
    (fun p => slotPermCLM (I := I) cdPerm210 p.1 (Z p)) hZswap
  have hu₃ := slotPermField_jointContMDiffOn (I := I) cdPerm43201 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3102 p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (Z p)))
      (slotPermField_jointContMDiffOn (I := I) cdPerm3102 (S := S) _ hinnJ))
  have hu₄ := slotPermField_jointContMDiffOn (I := I) cdPerm42301 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3102 p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (slotPermCLM (I := I) cdPerm210 p.1 (Z p))))
      (slotPermField_jointContMDiffOn (I := I) cdPerm3102 (S := S) _ hinnJ'))
  have hu₅ := slotPermField_jointContMDiffOn (I := I) cdPerm43102 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3120 p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (Z p)))
      (slotPermField_jointContMDiffOn (I := I) cdPerm3120 (S := S) _ hinnJ))
  have hu₆ := slotPermField_jointContMDiffOn (I := I) cdPerm41302 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => connContrCLM (I := I) 1 1 p.1 (Af p) (slotPermCLM (I := I) cdPerm210 p.1 (Z p)))
      hinnJ')
  have hu₇ := slotPermField_jointContMDiffOn (I := I) cdPerm41203 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => connContrCLM (I := I) 1 1 p.1 (Af p) (Z p))
      hinnJ)
  have hu₈ := slotPermField_jointContMDiffOn (I := I) cdPerm42103 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) cdPerm3120 p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (slotPermCLM (I := I) cdPerm210 p.1 (Z p))))
      (slotPermField_jointContMDiffOn (I := I) cdPerm3120 (S := S) _ hinnJ'))
  have hu₁ := slotPermField_jointContMDiffOn (I := I) cdPerm43012 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 1 2 (S := S) DAf hDA (fun p => Z p) hZ)
  have hu₂ := slotPermField_jointContMDiffOn (I := I) cdPerm42013 (S := S) _
    (connContrField_jointContMDiffOn (I := I) 1 2 (S := S) DAf hDA
      (fun p => slotPermCLM (I := I) cdPerm210 p.1 (Z p)) hZswap)
  have hsum := jointField_sub (I := I) (M := M) (d := 4) (S := S) _ _
    (jointField_sub (I := I) (M := M) (d := 4) (S := S) _ _
      (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
        (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
          (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
            (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
              (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _ hu₃ hu₄) hu₅) hu₆) hu₇)
        hu₈) hu₁) hu₂
  refine hsum.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) p.1 t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem fourTrace_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Z : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace 4 I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1
        (ricciCometricFourTraceCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Z p)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  have ha := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => slotPermCLM (I := I) cdPerm40231 p.1 (Z p))
    (slotPermField_jointContMDiffOn (I := I) cdPerm40231 (S := S) Z hZ)
  have hb := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => slotPermCLM (I := I) cdPerm40321 p.1 (Z p))
    (slotPermField_jointContMDiffOn (I := I) cdPerm40321 (S := S) Z hZ)
  have hc := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => Z p) hZ
  have hd := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => slotPermCLM (I := I) cdPerm42301 p.1 (Z p))
    (slotPermField_jointContMDiffOn (I := I) cdPerm42301 (S := S) Z hZ)
  have hcomb := jointField_smul (I := I) (M := M) (d := 2) (S := S) ((1 : ℝ) / 2) _
    (jointField_sub (I := I) (M := M) (d := 2) (S := S) _ _
      (jointField_sub (I := I) (M := M) (d := 2) (S := S) _ _
        (jointField_add (I := I) (M := M) (d := 2) (S := S) _ _ ha hb) hc) hd)
  refine hcomb.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1 t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1Fib_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 2 I z) p.1
        (linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := fun p : M × ℝ => linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Y
  have hYj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  let Z : ∀ p : M × ℝ, Tensor0SBundle.Tensor0SSpace 4 I p.1 := fun p =>
    linearizedRicciConnectionDifferenceOrder1CLM (I := I) p.1
      ((connectionDifferenceSection (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
      (Y p.1)
  have hE1 : ContMDiffOn
      (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk'
        (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ
        metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    exact order1CLM_metricPerturbationPath_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' (fun p => Y p.1) hYj
  have hvalue (p : M × ℝ) :
      ricciCometricFourTraceCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Z p) =
        linearizedRicciConnectionDifferenceOrder1CometricTracedCLM
          (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (Y p.1) := by
    dsimp only [Z]
    rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM,
      ContinuousLinearMap.comp_apply]
  have hCK := fourTrace_joint (I := I) g₀ T T' hδ hδ' Z hE1
  refine hCK.congr (fun p _ => ?_)
  refine TotalSpace.ext rfl ?_
  rw [hvalue p]

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciConnectionDifferenceOrder0Fib_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) p.1
        (linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := fun p : M × ℝ => linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Y
  have hYj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hE0 := order0CLM_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    (fun p => Y p.1) hYj
  have hCK := fourTrace_joint (I := I) g₀ T T' hδ hδ'
    (fun p => linearizedRicciConnectionDifferenceOrder0CLM (I := I) p.1
      ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
      ((covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1)
      (Y p.1))
    hE0
  refine hCK.congr (fun p _ => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  rw [ContinuousLinearMap.comp_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ') (δ := δ) (δ' := δ') := by
  have h := linearizedRicciConnectionDifferenceOrder0Fib_metricPerturbationPath_jointContMDiffOn
    (I := I) g₀ T T' hδ hδ'
  refine h.congr (fun p _ => ?_)
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1Coeff_jointContMDiffOn_smallPerturbationSet
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3
      (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ') (δ := δ) (δ' := δ') := by
  have h := linearizedRicciConnectionDifferenceOrder1Fib_metricPerturbationPath_jointContMDiffOn
    (I := I) g₀ T T' hδ hδ'
  refine h.congr (fun p _ => ?_)
  rfl

end JointSmoothness

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/JointSmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/Coefficients.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric (coframeS exists_tangent_orthonormalBasis_with_norm_sum
  fiberNormSqComponent riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private local instance tensorRSModelAdd_local (r s : ℕ) :
    Add (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.addCommGroup.toAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd

private local instance tensorRSModelSub_local (r s : ℕ) :
    Sub (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.sub

private local instance tensorRSModelNeg_local (r s : ℕ) :
    Neg (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.neg

private local instance tensorRSModelZero_local (r s : ℕ) :
    Zero (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.zero

private local instance tensorRSModelSMul_local (r s : ℕ) :
    SMul ℝ (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.mulAction.toSMul

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section UniformBound

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem tensor0SSpace_apply_eq_toModel {s : ℕ} {x : M}
    (T : Tensor0SBundle.Tensor0SSpace s I x) (v : Fin s → TangentSpace I x) :
    T v = Tensor0SBundle.Tensor0SSpace.toModel T (fun i => ((v i : TangentSpace I x) : E)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem fiberNormSqComponent_cometricTraced_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {p : ℕ}
    (L : Tensor0SBundle.Tensor0SSpace p I x →L[ℝ]
      Tensor0SBundle.Tensor0SSpace 4 I x)
    (n : ℕ) (e : Fin n → TangentSpace I x)
    (K : Fin p → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x p 2
        ((ricciCometricFourTraceCLM (I := I) g₁ x).comp
          L) n e K J =
      Tensor0SBundle.Tensor0SSpace.toModel
        (ricciCometricFourTraceCLM (I := I) g₁ x
          (L (coframeS (I := I) (M := M) g₀ x p e K)))
        (fun j => ((e (J j) : TangentSpace I x) : E)) := by
  unfold fiberNormSqComponent
  rw [ContinuousLinearMap.comp_apply]
  have hcoframe :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) p x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
            (fun k => g₀.inner x (e (K k)))) =
        coframeS (I := I) (M := M) g₀ x p e K := rfl
  rw [hcoframe]
  convert tensor0SSpace_apply_eq_toModel
    (ricciCometricFourTraceCLM (I := I) g₁ x
      (L (coframeS (I := I) (M := M) g₀ x p e K)))
    (fun j => e (J j)) using 1
  exact Tensor0SSpace.eval_eq _ _

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency true in
private theorem exists_uniformBound_riemannianFiberNormSq_linearizedRicciConnectionDifferenceFib_of_jetEnvelope
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δc : ℝ} (_hδc_le : δc ≤ max δ₀ 0)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δc)
        (x : M),
        (∑ j ∈ Finset.range 3,
            (letI : Bundle.RiemannianBundle
                (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + j) I b) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
            ‖(iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x‖)) ≤ B →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            (show Tensor0SBundle.TensorRSSpace 2 2 I x from
              linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x) ≤ C ∧
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
            (show Tensor0SBundle.TensorRSSpace 3 2 I x from
              linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x) ≤ C := by
  classical
  set δm : ℝ := max δ₀ 0 with hδm_def
  have hδm_nn : 0 ≤ δm := le_max_right _ _
  have hδm_lt : δm < 1 := max_lt hδ₀ one_pos
  have hqpos : (0 : ℝ) < 1 - δm := by linarith
  obtain ⟨C₀, hC₀0, hpw⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδm_lt
  obtain ⟨Ccd, hCcd0, hcd⟩ :=
    DifferentialGeometry.Geometry.Curvature.exists_covDerivConnectionDifference_gQuadratic_le_of_jetEnvelope
      (I := I) (M := M) g₀ hδ₀ B hB
  set nn : ℝ := (Module.finrank ℝ E : ℝ) with hnn
  have hnn0 : 0 ≤ nn := Nat.cast_nonneg _
  set q : ℝ := 1 / (1 - δm) with hqdef
  have hq0 : 0 ≤ q := le_of_lt (div_pos one_pos hqpos)
  set Mc1 : ℝ := 2 * nn * q * (5 * (nn * (C₀ * B) * 1)) with hMc1
  set Mc0 : ℝ := 2 * nn * q *
    (6 * (nn * (C₀ * B) * (nn * (C₀ * B) * 1)) + 2 * (nn * Ccd * 1)) with hMc0
  have hMc1_nn : 0 ≤ Mc1 := by rw [hMc1]; positivity
  have hMc0_nn : 0 ≤ Mc0 := by rw [hMc0]; positivity
  refine ⟨max (nn ^ 2 * nn ^ 2 * Mc0 ^ 2) (nn ^ 3 * nn ^ 2 * Mc1 ^ 2),
    le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro g₁ P htie δc hδc_le hbound x henv
  let instT3 : Bundle.RiemannianBundle (fun b : M => Tensor0SBundle.TensorRSSpace 0 3 I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  have hboundm : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
    δm := by
    intro y v w'
    refine le_trans (hbound y v w') ?_
    have hnnw : 0 ≤ Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w' w') :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc δc * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w' w')
        = δc * (Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w' w')) := by ring
      _ ≤ δm * (Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w' w')) :=
          mul_le_mul_of_nonneg_right hδc_le hnnw
      _ = δm * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w' w') := by ring
  obtain ⟨n', e, bse, hn, hbse, horth, hpars, hrepr_v, hlastw⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n' = Module.finrank ℝ E := by rw [hn]; rfl
  subst hnE
  set G : ℝ :=
    (letI : Bundle.RiemannianBundle (fun b : M => Tensor0SBundle.TensorRSSpace 0 3 I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
    ‖(show Tensor0SBundle.TensorRSSpace 0 3 I x from
      (iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x)‖) with hG_def
  have hG_nn : 0 ≤ G := by
    rw [hG_def]
    exact norm_nonneg
      (show Tensor0SBundle.TensorRSSpace 0 3 I x from
        (iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x)
  have hG_le : G ≤ B := by
    have hterms : ∀ k ∈ Finset.range 3, 0 ≤
        (letI : Bundle.RiemannianBundle
            (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + k) I b) :=
          Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + k)
        ‖(iteratedCovGrad (I := I) g₀ 0 2 k P).toSection x‖) := by
      intro k _
      let : Bundle.RiemannianBundle (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + k) I b) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + k)
      exact norm_nonneg _
    exact le_trans (Finset.single_le_sum hterms
      (show (1 : ℕ) ∈ Finset.range 3 from Finset.mem_range.mpr (by norm_num))) henv
  have hpwA : ∀ v w' : TangentSpace I x,
      Real.sqrt (g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w')
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w')) ≤
        C₀ * G * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w' w') := by
    intro v w'
    refine le_trans (hpw g₁ P htie (le_refl δm) hδm_nn hboundm x v w') ?_
    rw [hG_def]
  have hpwA' : ∀ (a : Fin (Module.finrank ℝ E)) (v : Fin 2 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel (connectionDifferenceFib (I := I) g₁ g₀ x)
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        (C₀ * G) * (Real.sqrt (g₀.inner x (v 0) (v 0)) *
          Real.sqrt (g₀.inner x (v 1) (v 1))) := by
    refine connectionDifference_flat_factor_bound (I := I) g₀ g₁ x e horth ?_
    intro v w'
    have h := hpwA v w'
    calc Real.sqrt (g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w')
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w'))
        ≤ C₀ * G * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w' w') := h
      _ = (C₀ * G) * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w' w') := by ring
  have hqb : ∀ b : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)))
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x (e b)))) ≤ q := by
    intro b
    have h := norm_inverseMetricSharpFib_g0Flat_le (I := I) (M := M) g₀ g₁
      (fun y => ccTensorBilinSymm (I := I) g₀ P y) htie hδm_lt hδm_nn hboundm x (e b)
    have h1b : g₀.inner x (e b) (e b) = 1 := by rw [horth b b]; simp
    rw [h1b, Real.sqrt_one, mul_one] at h
    exact h
  have hDAf : ∀ (a : Fin (Module.finrank ℝ E)) (v : Fin 3 → TangentSpace I x),
      |(Tensor0SBundle.TensorRSSpace.toModel
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          (Tensor0SBundle.Tensor0SSpace.toModel (g0FlatCLM (I := I) g₀ x (e a))))
          (fun j => (v j : E))| ≤
        Ccd * (Real.sqrt (g₀.inner x (v 0) (v 0)) * Real.sqrt (g₀.inner x (v 1) (v 1)) *
          Real.sqrt (g₀.inner x (v 2) (v 2))) := by
    intro a v
    set omg : Tensor0SBundle.Tensor0SSpace 1 I x := g0FlatCLM (I := I) g₀ x (e a) with homg
    have h1 : Tensor0SBundle.TensorRSSpace.toModel
        ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        (Tensor0SBundle.Tensor0SSpace.toModel omg) =
        Tensor0SBundle.Tensor0SSpace.toModel
          ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            omg) :=
      (toModel_tensorRS_apply (I := I) 1 3 x _ omg).symm
    rw [h1]
    obtain ⟨om, hom⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (V := fun y : M => Tensor0SBundle.Tensor0SSpace 1 I y) x omg
    set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 0),
        smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩ with hX
    set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 1),
        smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩ with hY
    set Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 2),
        smoothExtensionTangent_contMDiff (I := I) x (v 2)⟩ with hZ
    have hXx : X x = v 0 := smoothExtensionTangent_eq (I := I) x (v 0)
    have hYx : Y x = v 1 := smoothExtensionTangent_eq (I := I) x (v 1)
    have hZx : Z x = v 2 := smoothExtensionTangent_eq (I := I) x (v 2)
    have hbr := connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) g₁ g₀ om X Y Z x
    rw [hom, hXx, hYx, hZx] at hbr
    have hargs : (fun j : Fin 3 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) =
          Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1))
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 2)]) := by
      funext j
      fin_cases j <;> rfl
    have hbr' :
        Tensor0SBundle.Tensor0SSpace.toModel
          ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
              Tensor0SBundle.Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) omg)
          (fun j : Fin 3 =>
            tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) =
          omg (fun _ : Fin 1 =>
            covDerivConnectionDifference (I := I) g₀ g₁ X Z Y x) := by
      rw [hargs]
      exact hbr
    change |Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) omg)
        (fun j : Fin 3 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))| ≤ _
    rw [hbr']
    set vec : TangentSpace I x := covDerivConnectionDifference (I := I) g₀ g₁ X Z Y x with hvec
    rw [show omg (fun _ : Fin 1 => vec) =
        cotangentToDual (I := I) (x := x) omg vec from
      (cotangentToDual_apply (I := I) (x := x) omg vec).symm]
    rw [homg, cotangentToDual_g0FlatCLM]
    have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x (e a) vec
    have h1a : g₀.inner x (e a) (e a) = 1 := by rw [horth a a]; simp
    rw [h1a, Real.sqrt_one, one_mul] at hcs
    refine le_trans hcs ?_
    have hengine := hcd g₁ P hδc_le hbound htie x henv (v 0) (v 2) (v 1)
    have hveceq : covDerivConnectionDifference (I := I) g₀ g₁
        (smoothExtensionTangent (I := I) x (v 0))
        (smoothExtensionTangent (I := I) x (v 2))
        (smoothExtensionTangent (I := I) x (v 1)) x = vec := rfl
    rw [hveceq] at hengine
    refine le_trans hengine (le_of_eq ?_)
    ring
  set A : Tensor0SBundle.TensorRSSpace 1 2 I x :=
    (connectionDifferenceSection (I := I) g₁ g₀).toSection x with hAset
  set DAv : Tensor0SBundle.TensorRSSpace 1 3 I x :=
    (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x with hDAset
  have hCA_nn : 0 ≤ C₀ * G := mul_nonneg hC₀0 hG_nn
  have hCAB : C₀ * G ≤ C₀ * B := mul_le_mul_of_nonneg_left hG_le hC₀0
  have hO1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
      (show Tensor0SBundle.TensorRSSpace 3 2 I x from
        linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x) ≤ nn ^ 3 * nn ^ 2 * Mc1 ^
          2 := by
    rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ 3 2 x
      (show Tensor0SBundle.TensorRSSpace 3 2 I x from
        linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x) e bse rfl hbse horth]
    have hcompb : ∀ (K : Fin 3 → Fin (Module.finrank ℝ E))
        (J : Fin 2 → Fin (Module.finrank ℝ E)),
        (fiberNormSqComponent (I := I) (M := M) g₀ x 3 2
          (show Tensor0SBundle.TensorRSSpace 3 2 I x from
            linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
          (Module.finrank ℝ E) e K J) ^ 2 ≤ Mc1 ^ 2 := by
      intro K J
      have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 3 2
          (show Tensor0SBundle.TensorRSSpace 3 2 I x from
            linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
          (Module.finrank ℝ E) e K J =
          Tensor0SBundle.Tensor0SSpace.toModel
            (ricciCometricFourTraceCLM (I := I) g₁ x
              (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A
                (coframeS (I := I) (M := M) g₀ x 3 e K)))
            (fun j => ((e (J j) : TangentSpace I x) : E)) := by
        rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM]
        rw [← hAset]
        exact fiberNormSqComponent_cometricTraced_eq g₀ g₁ x
          (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A) _ e K J
      have hfpb := fibPointwiseBound_order1CLM (I := I) g₀ x e horth hrepr_v A hCA_nn hpwA'
        (fibPointwiseBound_coframe (I := I) g₀ x 3 e horth K)
      have hb := fourTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr_v hq0 hqb hfpb
        (fun j => e (J j))
      have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
      have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
      rw [hJ0, hJ1, Real.sqrt_one, mul_one, mul_one] at hb
      have hb2 : |Tensor0SBundle.Tensor0SSpace.toModel
          (ricciCometricFourTraceCLM (I := I) g₁ x
            (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x A
              (coframeS (I := I) (M := M) g₀ x 3 e K)))
          (fun j => ((e (J j) : TangentSpace I x) : E))| ≤ Mc1 := by
        refine le_trans hb ?_
        rw [hMc1, hnn]
        have hkey : (0 : ℝ) ≤ 10 * (Module.finrank ℝ E : ℝ) ^ 2 * q * (C₀ * B - C₀ * G) :=
          mul_nonneg (mul_nonneg (by positivity) hq0) (sub_nonneg.mpr hCAB)
        linarith [hkey]
      rw [hcomp]
      have h2 := abs_le.mp hb2
      exact sq_le_sq' h2.1 h2.2
    calc (∑ K : Fin 3 → Fin (Module.finrank ℝ E), ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
          (fiberNormSqComponent (I := I) (M := M) g₀ x 3 2
            (show Tensor0SBundle.TensorRSSpace 3 2 I x from
              linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
            (Module.finrank ℝ E) e K J) ^ 2)
        ≤ ∑ _K : Fin 3 → Fin (Module.finrank ℝ E), ∑ _J : Fin 2 → Fin (Module.finrank ℝ E),
            Mc1 ^ 2 :=
          Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => hcompb K J))
      _ = nn ^ 3 * nn ^ 2 * Mc1 ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const]
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
          rw [hnn]
          ring
  have hO0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x) ≤ nn ^ 2 * nn ^ 2 * Mc0 ^
          2 := by
    rw [riemannianFiberNormSq_eq_sum_componentSq_of_basis (I := I) (M := M) g₀ 2 2 x
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x) e bse rfl hbse horth]
    have hcompb : ∀ (K : Fin 2 → Fin (Module.finrank ℝ E))
        (J : Fin 2 → Fin (Module.finrank ℝ E)),
        (fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
          (show Tensor0SBundle.TensorRSSpace 2 2 I x from
            linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
          (Module.finrank ℝ E) e K J) ^ 2 ≤ Mc0 ^ 2 := by
      intro K J
      have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
          (show Tensor0SBundle.TensorRSSpace 2 2 I x from
            linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
          (Module.finrank ℝ E) e K J =
          Tensor0SBundle.Tensor0SSpace.toModel
            (ricciCometricFourTraceCLM (I := I) g₁ x
              (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DAv
                (coframeS (I := I) (M := M) g₀ x 2 e K)))
        (fun j => ((e (J j) : TangentSpace I x) : E)) := by
        rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
        rw [← hAset, ← hDAset]
        exact fiberNormSqComponent_cometricTraced_eq g₀ g₁ x
          (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DAv) _ e K J
      have hfpb := fibPointwiseBound_order0CLM (I := I) g₀ x e horth hrepr_v A hCA_nn hpwA'
        DAv hCcd0 hDAf (fibPointwiseBound_coframe (I := I) g₀ x 2 e horth K)
      have hb := fourTrace_toModel_bound (I := I) g₀ g₁ x e horth hrepr_v hq0 hqb hfpb
        (fun j => e (J j))
      have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
      have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
      rw [hJ0, hJ1, Real.sqrt_one, mul_one, mul_one] at hb
      have hb2 : |Tensor0SBundle.Tensor0SSpace.toModel
          (ricciCometricFourTraceCLM (I := I) g₁ x
            (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DAv
              (coframeS (I := I) (M := M) g₀ x 2 e K)))
          (fun j => ((e (J j) : TangentSpace I x) : E))| ≤ Mc0 := by
        refine le_trans hb ?_
        rw [hMc0, hnn]
        have hsq : C₀ * G * (C₀ * G) ≤ C₀ * B * (C₀ * B) :=
          mul_le_mul hCAB hCAB hCA_nn (le_trans hCA_nn hCAB)
        have hkey : (0 : ℝ) ≤ 12 * (Module.finrank ℝ E : ℝ) ^ 3 * q *
            (C₀ * B * (C₀ * B) - C₀ * G * (C₀ * G)) :=
          mul_nonneg (mul_nonneg (by positivity) hq0) (sub_nonneg.mpr hsq)
        linarith [hkey]
      rw [hcomp]
      have h2 := abs_le.mp hb2
      exact sq_le_sq' h2.1 h2.2
    calc (∑ K : Fin 2 → Fin (Module.finrank ℝ E), ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
          (fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
            (show Tensor0SBundle.TensorRSSpace 2 2 I x from
              linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
            (Module.finrank ℝ E) e K J) ^ 2)
        ≤ ∑ _K : Fin 2 → Fin (Module.finrank ℝ E), ∑ _J : Fin 2 → Fin (Module.finrank ℝ E),
            Mc0 ^ 2 :=
          Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => hcompb K J))
      _ = nn ^ 2 * nn ^ 2 * Mc0 ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const]
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
          rw [hnn]
          ring
  exact ⟨le_trans hO0 (le_max_left _ _), le_trans hO1 (le_max_right _ _)⟩

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency true in
theorem exists_uniformBound_sqrt_riemannianFiberNormSq_linRicciConnectionDifferenceCoeff_of_jetEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s).toSection x)) ≤
            Λ ∧
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
              ((linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s).toSection x)) ≤
            Λ := by
  classical
  obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
    exists_Csob_convexPerturbation_pointwise_C2_le (I := I) (M := M) g₀ a ha_super
  obtain ⟨C, hC0, hcore⟩ :=
    exists_uniformBound_riemannianFiberNormSq_linearizedRicciConnectionDifferenceFib_of_jetEnvelope (I := I)
      (M := M) g₀ hδ₀ (Csob * R)
      (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs x
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    abs_convex_smallConstant_lt_one hδ_lt hδ'_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hs_mem y v w
  have hδs_raw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T T' hδ hδ' s
  obtain ⟨hs0, hs1⟩ := hs
  have habs_eq : |1 - s| * δ' + |s| * δ = (1 - s) * δ' + s * δ := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
  have hsmall_le : |1 - s| * δ' + |s| * δ ≤ max δ₀ 0 := by
    rw [habs_eq]
    have h1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le (by linarith)
    have h2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have hδ₀_le : δ₀ ≤ max δ₀ 0 := le_max_left _ _
    nlinarith [h1, h2, hδ₀_le]
  have henv := hCsob T T' hR hTball hT'ball s ⟨hs0, hs1⟩ x
  have hmain := hcore (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) htie hsmall_le hδs_raw x henv
  constructor
  · have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          (show Tensor0SBundle.TensorRSSpace 2 2 I x from
            linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x) := rfl
    rw [h0]
    exact Real.sqrt_le_sqrt hmain.1
  · have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
        ((linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
          (show Tensor0SBundle.TensorRSSpace 3 2 I x from
            linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x) := rfl
    rw [h1]
    exact Real.sqrt_le_sqrt hmain.2
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency true in
theorem ricci_coeff_riemannianFiberNormSq_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δc : ℝ} (_hδc_le : δc ≤ max δ₀ 0)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δc)
        (x : M),
        (∑ j ∈ Finset.range 3,
            (letI : Bundle.RiemannianBundle
                (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + j) I b) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
            ‖(iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x‖)) ≤ B →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            (show Tensor0SBundle.TensorRSSpace 2 2 I x from
              linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x) ≤ C ∧
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
            (show Tensor0SBundle.TensorRSSpace 3 2 I x from
              linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x) ≤ C := by
  exact
    exists_uniformBound_riemannianFiberNormSq_linearizedRicciConnectionDifferenceFib_of_jetEnvelope
      (I := I) (M := M) g₀ hδ₀ B hB

end UniformBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Bounds/Coefficients.lean ======
