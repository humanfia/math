-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/ChartInvGramMatrixPullback.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/LeibnizCancellation.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/LeibnizRemainder.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/FinsetSumSwap.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/SecondCovDerivExpansion/SecondCovDerivChartProjEuclidGlobal.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/SmoothCoefficientFormula.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.Decomposition
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.CovariantDerivative
import Submission.DG.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import Submission.DG.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartFormLowerOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Submission.DG.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.FrameTraceCorrection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/ChartInvGramMatrixPullback.lean ======
section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGramMatrix_pullback_contDiffOn_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartInvGramMatrix (I := I) g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  invGramOnEuclid_contDiffOn (I := I) g α k l

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/ChartInvGramMatrixPullback.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/LeibnizCancellation.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter NormedSpace
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
theorem chartLeibnizRemainder_eq_firstDerivOnly
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    chartLeibnizRemainder (I := I) (M := M) g r s α T₀ Idx Jdx b =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              (mvfderiv (I := I) (fun z : M =>
                  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                    g α i k z) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                  ℝ b
                  (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (LeviCivita (I := I) g))
                    (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                    (fun z : M => T₀.toSection z) b)) := by
  classical
  set cov_RS := TensorRSNabla.tensorRSCovariantDerivative I M r s
    (LeviCivita (I := I) g) with hcov_RS_def
  set triv := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with htriv_def
  set proj : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      (triv.continuousLinearMapAt ℝ b) with hproj_def
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hb.2
  have hb_pou : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := hb.1
  have hExpand := cov_RS_covApply_frameVec_eq_coord_expansion
    (I := I) (M := M) g r s α T₀
  unfold chartLeibnizRemainder chartFrameCoordMatrixWeightedDoubleSum
    chartInvGramPrincipalSum
  have hproj_lin_smul (c : ℝ) (v : TensorRSSpace r s I b) :
      proj (c • v) = c * proj v := by
    simp [hproj_def]
  have hproj_lin_add (v w : TensorRSSpace r s I b) :
      proj (v + w) = proj v + proj w := by
    simp [hproj_def]
  have hInner_rewrite (i l : Fin (Module.finrank ℝ E)) :
      proj ((cov_RS).toFun
            (covApply cov_RS
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
              (fun z : M => T₀.toSection z)) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
        (∑ k : Fin (Module.finrank ℝ E),
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b *
            proj ((cov_RS).toFun
                (covApply cov_RS
                  (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) +
        (∑ k : Fin (Module.finrank ℝ E),
          (mvfderiv (I := I) (fun z : M =>
              chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z)
              b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
            proj (covApply cov_RS
              (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
              (fun z : M => T₀.toSection z) b)) := by
    have h := hExpand (i := i) (b := b) hb_good l
    have hprojH := congrArg proj h
    rw [hproj_lin_add] at hprojH
    have hsum1 :
        proj (∑ k : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b •
              (cov_RS).toFun
                (covApply cov_RS
                  (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
          ∑ k : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b *
              proj ((cov_RS).toFun
                  (covApply cov_RS
                    (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                    (fun z : M => T₀.toSection z)) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) := by
      rw [map_sum proj]
      refine Finset.sum_congr rfl ?_
      intro k _
      exact hproj_lin_smul _ _
    have hsum2 :
        proj (∑ k : Fin (Module.finrank ℝ E),
            (mvfderiv (I := I) (fun z : M =>
                chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                  g α i k z) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) •
              covApply cov_RS
                (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                (fun z : M => T₀.toSection z) b) =
          ∑ k : Fin (Module.finrank ℝ E),
            (mvfderiv (I := I) (fun z : M =>
                chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                  g α i k z) b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
              proj (covApply cov_RS
                (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                (fun z : M => T₀.toSection z) b) := by
      rw [map_sum proj]
      refine Finset.sum_congr rfl ?_
      intro k _
      exact hproj_lin_smul _ _
    rw [hsum1, hsum2] at hprojH
    exact hprojH
  set Z₁ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ := fun i l k =>
    chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
      chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b *
      proj ((cov_RS).toFun
          (covApply cov_RS
            (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
            (fun z : M => T₀.toSection z)) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) with hZ₁_def
  set Z₂ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ := fun i l k =>
    chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
      (mvfderiv (I := I) (fun z : M =>
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
      proj (covApply cov_RS
        (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
        (fun z : M => T₀.toSection z) b) with hZ₂_def
  have hFrameDS_eq :
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            proj ((cov_RS).toFun
                (covApply cov_RS
                  (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
        (∑ i, ∑ l, ∑ k, Z₁ i l k) + (∑ i, ∑ l, ∑ k, Z₂ i l k) := by
    have hper (i l : Fin (Module.finrank ℝ E)) :
        chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
          proj ((cov_RS).toFun
              (covApply cov_RS
                (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                (fun z : M => T₀.toSection z)) b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
          (∑ k, Z₁ i l k) + (∑ k, Z₂ i l k) := by
      rw [hInner_rewrite i l]
      rw [mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        simp only [hZ₁_def]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        simp only [hZ₂_def]
        ring
    have hOuter :
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              proj ((cov_RS).toFun
                  (covApply cov_RS
                    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                    (fun z : M => T₀.toSection z)) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
          ∑ i, ∑ l, ((∑ k, Z₁ i l k) + (∑ k, Z₂ i l k)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro l _
      exact hper i l
    rw [hOuter]
    rw [show (∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ((∑ k, Z₁ i l k) + (∑ k, Z₂ i l k))) =
        (∑ i, ∑ l, ∑ k, Z₁ i l k) + (∑ i, ∑ l, ∑ k, Z₂ i l k) from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]]
  have hOrtho (k l : Fin (Module.finrank ℝ E)) :
      ∑ i : Fin (Module.finrank ℝ E),
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
              g α i k b =
        chartInvGramMatrix (I := I) g α b k l := by
    have h := chartFrameNormGlobalSmoothCoordMatrix_orthonormality
      (I := I) (M := M) g α (b := b) hb_pou hb_good k l
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hPrincipal_collapse :
      (∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E), Z₁ i l k) =
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α b k l *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                  ℝ b
                  ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g)).toFun
                    (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g))
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k)
                      (fun z : M => T₀.toSection z)) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) := by
    have hZ₁_factor (i l k : Fin (Module.finrank ℝ E)) :
        Z₁ i l k =
          (chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
              g α i k b) *
            proj ((cov_RS).toFun
                (covApply cov_RS
                  (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) := by
      simp only [hZ₁_def]
    rw [show (∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E), Z₁ i l k) =
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ i : Fin (Module.finrank ℝ E), Z₁ i l k) from by
      have h1 :
          (∑ i : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                ∑ k : Fin (Module.finrank ℝ E), Z₁ i l k) =
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E), Z₁ i l k) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_comm]
      have h2 :
          (∑ i : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E), Z₁ i l k) =
            (∑ k : Fin (Module.finrank ℝ E),
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E), Z₁ i l k) := by
        rw [Finset.sum_comm]
      have h3 :
          (∑ k : Fin (Module.finrank ℝ E),
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E), Z₁ i l k) =
            (∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                ∑ i : Fin (Module.finrank ℝ E), Z₁ i l k) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.sum_comm]
      rw [h1, h2, h3]]
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    have hFactor :
        ∑ i : Fin (Module.finrank ℝ E), Z₁ i l k =
          (∑ i : Fin (Module.finrank ℝ E),
              chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                g α i l b *
              chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                g α i k b) *
            proj ((cov_RS).toFun
                (covApply cov_RS
                  (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) := by
      rw [Finset.sum_mul]
    rw [hFactor]
    rw [hOrtho]
    simp only [hproj_def, htriv_def, hcov_RS_def, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
  have hCross_collapse :
      (∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E), Z₂ i l k) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                g α i l b *
                (mvfderiv (I := I) (fun z : M =>
                    chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                      g α i k z) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
                tensorChartComponentProjection (E := E) r s Idx Jdx
                  ((trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                    ℝ b
                    (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g))
                      (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
                      (fun z : M => T₀.toSection z) b)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro l _
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [hZ₂_def, hproj_def, htriv_def, hcov_RS_def,
      ContinuousLinearMap.coe_comp, Function.comp_apply]
  change (∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            tensorChartComponentProjection (E := E) r s Idx Jdx
              ((trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                ℝ b
                ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (LeviCivita (I := I) g)).toFun
                  (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (LeviCivita (I := I) g))
                    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                    (fun z : M => T₀.toSection z)) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) -
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α b k l *
            tensorChartComponentProjection (E := E) r s Idx Jdx
              ((trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                ℝ b
                ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (LeviCivita (I := I) g)).toFun
                  (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                    (LeviCivita (I := I) g))
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k)
                    (fun z : M => T₀.toSection z)) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) = _
  have hFrameDS_eq' :
      (∑ i : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                  ℝ b
                  ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g)).toFun
                    (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g))
                      (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                      (fun z : M => T₀.toSection z)) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) =
        (∑ i, ∑ l, ∑ k, Z₁ i l k) + (∑ i, ∑ l, ∑ k, Z₂ i l k) := by
    have hRewrite :
        (∑ i : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                g α i l b *
                tensorChartComponentProjection (E := E) r s Idx Jdx
                  ((trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                    ℝ b
                    ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                        (LeviCivita (I := I) g)).toFun
                      (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                        (LeviCivita (I := I) g))
                        (chartFrameNormGlobalSmooth (I := I) (M := M)
                          g α i).toFun
                        (fun z : M => T₀.toSection z)) b
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)))) =
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                g α i l b *
                proj ((cov_RS).toFun
                    (covApply cov_RS
                      (chartFrameNormGlobalSmooth (I := I) (M := M)
                        g α i).toFun
                      (fun z : M => T₀.toSection z)) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) := by
      simp only [hproj_def, htriv_def, hcov_RS_def, ContinuousLinearMap.coe_comp,
        Function.comp_apply]
    rw [hRewrite]
    exact hFrameDS_eq
  rw [hFrameDS_eq']
  rw [← hPrincipal_collapse]
  rw [← hCross_collapse]
  ring

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/LeibnizCancellation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/LeibnizRemainder.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter NormedSpace
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tensorChartComponentProjection_covApply_eq_covDerivComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g))
            (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
            (fun z : M => T₀.toSection z) b)) =
      covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx
        ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  have hb_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  have hsymm_te : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hpullback :
      (extChartAt I α).symm
          ((toEuclidean (E := E)).symm
              ((toEuclidean (E := E)) ((extChartAt I α) b))) = b := by
    rw [hsymm_te]; exact hb_inv
  rw [covDerivComponentEuclid_def]
  rw [hpullback]
  congr 1
  congr 1
  rw [covApply_apply]
  have hCovDerivAt : (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun (fun z : M => T₀.toSection z) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
      tensorCovDerivAt (I := I) (M := M) g r s T₀ b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)) := by
    rw [tensorCovDerivAt_def]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hCovDerivAt]
  exact tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
    (I := I) (M := M) g r s T₀ α k (b := b) hb_good

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tensorChartComponentProjection_covApply_eq_T₀_expansion
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g))
            (fun z : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k z)
            (fun z : M => T₀.toSection z) b)) =
      euclidPartial (E := E) k
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))
          ((toEuclidean (E := E)) ((extChartAt I α) b)) +
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2
              ((toEuclidean (E := E)) ((extChartAt I α) b)) *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)
              ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  rw [tensorChartComponentProjection_covApply_eq_covDerivComponentEuclid
    (I := I) (M := M) g r s α T₀ k Idx Jdx hb_good]
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have hy_target :
      (toEuclidean (E := E)) ((extChartAt I α) b) ∈
        chartTargetEuclid (I := I) (M := M) α :=
    ⟨(extChartAt I α) b, hb_target, rfl⟩
  have hEqOn := covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α T₀ k Idx
    Jdx hy_target
  simp only at hEqOn
  rw [hEqOn]
  rw [covDerivLowerOrderTerm_def]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  exact (chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)
    hy_target).symm

theorem chartLeibnizRemainder_eq_T₀_linear
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    chartLeibnizRemainder (I := I) (M := M) g r s α T₀ Idx Jdx b =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
              (mvfderiv (I := I) (fun z : M =>
                  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M)
                    g α i k z) b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) *
              (euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx
                      Jdx))
                  ((toEuclidean (E := E)) ((extChartAt I α) b)) +
                ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                        (Fin s → Fin (Module.finrank ℝ E)),
                  covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1
                      Jdx p.2
                      ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                    chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α
                        p.1 p.2)
                      ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hb.2
  rw [chartLeibnizRemainder_eq_firstDerivOnly
    (I := I) (M := M) g r s α T₀ Idx Jdx hb]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tensorChartComponentProjection_covApply_eq_T₀_expansion
    (I := I) (M := M) g r s α T₀ k Idx Jdx hb_good]

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/LeibnizRemainder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/FinsetSumSwap.lean ======
section


noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {K L I J M I' J' : Type*}

theorem Finset.sum_mul_inner_triple_sum_swap
    [Fintype K] [Fintype L] [Fintype I] [Fintype J] [Fintype M]
    (A : K → L → ℝ) (B : I → J → M → ℝ) (X : I → J → M → ℝ) :
    (∑ k : K, ∑ l : L, A k l *
        ∑ i : I, ∑ j : J, ∑ m : M, B i j m * X i j m) =
      ∑ i : I, ∑ j : J, ∑ m : M,
        ((∑ k : K, ∑ l : L, A k l) * B i j m) * X i j m := by
  have hSumMul :
      (∑ k : K, ∑ l : L, A k l *
            ∑ i : I, ∑ j : J, ∑ m : M, B i j m * X i j m)
        = (∑ k : K, ∑ l : L, A k l) *
            (∑ i : I, ∑ j : J, ∑ m : M, B i j m * X i j m) := by
    simp_rw [_root_.Finset.sum_mul]
  have hDistI :
      (∑ k : K, ∑ l : L, A k l) *
          (∑ i : I, ∑ j : J, ∑ m : M, B i j m * X i j m)
        = ∑ i : I, ∑ j : J, ∑ m : M,
            ((∑ k : K, ∑ l : L, A k l) * B i j m) * X i j m := by
    simp_rw [_root_.Finset.mul_sum, ← mul_assoc]
  rw [hSumMul, hDistI]

theorem Finset.sum_mul_inner_double_sum_swap
    [Fintype K] [Fintype L] [Fintype I] [Fintype J]
    (A : K → L → ℝ) (B : I → J → ℝ) (X : I → J → ℝ) :
    (∑ k : K, ∑ l : L, A k l *
        ∑ i : I, ∑ j : J, B i j * X i j) =
      ∑ i : I, ∑ j : J,
        ((∑ k : K, ∑ l : L, A k l) * B i j) * X i j := by
  have hSumMul :
      (∑ k : K, ∑ l : L, A k l *
            ∑ i : I, ∑ j : J, B i j * X i j)
        = (∑ k : K, ∑ l : L, A k l) *
            (∑ i : I, ∑ j : J, B i j * X i j) := by
    simp_rw [_root_.Finset.sum_mul]
  have hDistI :
      (∑ k : K, ∑ l : L, A k l) *
          (∑ i : I, ∑ j : J, B i j * X i j)
        = ∑ i : I, ∑ j : J,
            ((∑ k : K, ∑ l : L, A k l) * B i j) * X i j := by
    simp_rw [_root_.Finset.mul_sum, ← mul_assoc]
  rw [hSumMul, hDistI]

theorem Finset.sum_mul_inner_triple_swap_two_inner
    [Fintype I] [Fintype L] [Fintype K] [Fintype I'] [Fintype J']
    (C : I → L → K → ℝ) (D : I' → J' → ℝ) (X : I' → J' → ℝ) :
    (∑ i : I, ∑ l : L, ∑ k : K, C i l k *
        ∑ i' : I', ∑ j' : J', D i' j' * X i' j') =
      ∑ i' : I', ∑ j' : J',
        ((∑ i : I, ∑ l : L, ∑ k : K, C i l k) * D i' j') * X i' j' := by
  have hSumMul :
      (∑ i : I, ∑ l : L, ∑ k : K, C i l k *
            ∑ i' : I', ∑ j' : J', D i' j' * X i' j')
        = (∑ i : I, ∑ l : L, ∑ k : K, C i l k) *
            (∑ i' : I', ∑ j' : J', D i' j' * X i' j') := by
    simp_rw [_root_.Finset.sum_mul]
  have hDistI :
      (∑ i : I, ∑ l : L, ∑ k : K, C i l k) *
          (∑ i' : I', ∑ j' : J', D i' j' * X i' j')
        = ∑ i' : I', ∑ j' : J',
            ((∑ i : I, ∑ l : L, ∑ k : K, C i l k) * D i' j') * X i' j' := by
    simp_rw [_root_.Finset.mul_sum, ← mul_assoc]
  rw [hSumMul, hDistI]

theorem single_eq_sum_diracPair
    [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']
    (X : I' → J' → ℝ) (Idx : I') (Jdx : J') :
    X Idx Jdx =
      ∑ i' : I', ∑ j' : J',
        (if (i', j') = (Idx, Jdx) then (1 : ℝ) else 0) * X i' j' := by
  have hJ :
      ∀ i' : I',
        (∑ j' : J',
            (if (i', j') = (Idx, Jdx) then (1 : ℝ) else 0) * X i' j')
          = (if i' = Idx then (1 : ℝ) else 0) * X i' Jdx := by
    intro i'
    rw [Finset.sum_eq_single Jdx]
    · by_cases hi : i' = Idx
      · subst hi
        simp
      · simp [hi]
    · intro j' _ hjne
      have hne : ¬ ((i', j') = (Idx, Jdx)) := by
        intro hpair
        exact hjne (Prod.mk_inj.mp hpair).2
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  calc
    X Idx Jdx
        = (1 : ℝ) * X Idx Jdx := by ring
    _ = (if (Idx : I') = Idx then (1 : ℝ) else 0) * X Idx Jdx := by
          simp
    _ = ∑ i' : I',
          (if i' = Idx then (1 : ℝ) else 0) * X i' Jdx := by
          rw [Finset.sum_eq_single Idx]
          · intro i' _ hine
            simp [hine]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
    _ = ∑ i' : I', ∑ j' : J',
          (if (i', j') = (Idx, Jdx) then (1 : ℝ) else 0) * X i' j' := by
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          exact (hJ i').symm

end DifferentialGeometry.Analysis.Laplacian.TensorRegularity
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/FinsetSumSwap.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/SecondCovDerivExpansion/SecondCovDerivChartProjEuclidGlobal.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

private def secondCovDerivChartGlobalGradCorrectionCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (if m = l then
      secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
     else 0) +
    (if m = k then
      covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
     else 0)

private def secondCovDerivChartGlobalValueCorrectionCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l Idx I' Jdx J' y +
    ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
      covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 I' p.2 J' y

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma GlobalCorrection_eu_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold secondCovDerivChartGlobalGradCorrectionCoeff
  have h1 : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        if m = l then
          secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
        else 0)
      (chartTargetEuclid (I := I) (M := M) α) := by
    by_cases h : m = l
    · simp only [h, ite_true]
      exact secondCovDerivLO_gradCoeff_contDiffOn
        (I := I) (M := M) g r s α k Idx I' Jdx J'
    · simp only [h, ite_false]
      exact contDiffOn_const
  have h2 : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        if m = k then
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
        else 0)
      (chartTargetEuclid (I := I) (M := M) α) := by
    by_cases h : m = k
    · simp only [h, ite_true]
      exact covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α l Idx I' Jdx J'
    · simp only [h, ite_false]
      exact contDiffOn_const
  exact h1.add h2

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma GlobalCorrection0_eu_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDerivChartGlobalValueCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold secondCovDerivChartGlobalValueCorrectionCoeff
  have h1 : ContDiffOn ℝ ∞
      (secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l Idx I' Jdx J')
      (chartTargetEuclid (I := I) (M := M) α) :=
    secondCovDerivLO_valueCoeff_contDiffOn
      (I := I) (M := M) g r s α k l Idx I' Jdx J'
  have h2 : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 I' p.2 J' y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine ContDiffOn.sum (fun p _ => ?_)
    exact (covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α l Idx p.1 Jdx p.2).mul
      (covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α k p.1 I' p.2 J')
  exact h1.add h2

private def packageAsCcG
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                fun b : M => TensorRSSpace r s I b⟯) :
    SmoothCcTensor g r s where
  toSection := S
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma packageAsCcG_toSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                fun b : M => TensorRSSpace r s I b⟯) :
    (packageAsCcG (I := I) (M := M) g r s S).toSection = S := rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma chartPushedRaw_S_k_packed_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    {b₀ : M} (hb₀ : b₀ ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∃ S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                       fun b : M => TensorRSSpace r s I b⟯,
    ∃ V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen V ∧
      V ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      (toEuclidean (E := E)) ((extChartAt I α) b₀) ∈ V ∧
      (∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        Set.EqOn
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              (packageAsCcG (I := I) (M := M) g r s S_k_ext) α Idx Jdx))
          (covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx) V) ∧
      ((TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b₀ =
        (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (fun y : M =>
          (packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection y) b₀) := by
  classical
  let _ : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  obtain ⟨S_k_ext, U, hU_open, hb₀_U, hU_sub_good, hU_eq⟩ :=
    covApply_covRS_chartBasis_globalSmoothExtension
      (I := I) (M := M) g r s α T₀ k (b₀ := b₀) hb₀
  set V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    chartTargetEuclid (I := I) (M := M) α ∩
      {y | (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ U} with hV_def
  have hchartT_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcont_te : Continuous
      ((toEuclidean (E := E)).symm :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E) :=
    (toEuclidean (E := E)).symm.continuous
  have hcont_extsymm :
      ContinuousOn (extChartAt I α).symm (extChartAt I α).target :=
    continuousOn_extChartAt_symm α
  have hmap_target : MapsTo
      ((toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α)
      (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    have hyz : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; exact (toEuclidean (E := E)).symm_apply_apply _
    rw [hyz]; exact hz_target
  have hcont_comp :
      ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
    hcont_extsymm.comp hcont_te.continuousOn hmap_target
  have hV_open : IsOpen V := hcont_comp.isOpen_inter_preimage hchartT_open hU_open
  have hV_sub : V ⊆ chartTargetEuclid (I := I) (M := M) α := fun y hy => hy.1
  have hb₀_good : b₀ ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb₀_U
  have hb₀_source : b₀ ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb₀_good
  have hb₀_target : (extChartAt I α) b₀ ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb₀_source
  have hb₀_V : (toEuclidean (E := E)) ((extChartAt I α) b₀) ∈ V := by
    refine ⟨⟨(extChartAt I α) b₀, hb₀_target, rfl⟩, ?_⟩
    change (extChartAt I α).symm
        ((toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) ((extChartAt I α) b₀))) ∈ U
    rw [(toEuclidean (E := E)).symm_apply_apply, (extChartAt I α).left_inv hb₀_source]
    exact hb₀_U
  refine ⟨S_k_ext, V, hV_open, hV_sub, hb₀_V, ?_, ?_⟩
  · intro Idx Jdx y hy
    have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α := hy.1
    set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
    have hb_U : b ∈ U := hy.2
    have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb_U
    rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy_target]
    rw [tensorChartComponentRaw_def]
    rw [covDerivComponentEuclid_def]
    have htriv_eq :
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection b) =
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b) := by
      congr 1
      rw [packageAsCcG_toSection]
      have hStep_BTCi :
          (S_k_ext : Π b' : M, TensorRSSpace r s I b') b =
          covApply
            (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection b := hU_eq b hb_U
      change (S_k_ext : Π b' : M, TensorRSSpace r s I b') b =
        chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b
      rw [hStep_BTCi, covApply_apply]
      have hCovDerivAt :
          (TensorRSNabla.tensorRSCovariantDerivative I M r s
            (LeviCivita (I := I) g)).toFun T₀.toSection b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
          tensorCovDerivAt (I := I) (M := M) g r s T₀ b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)) := by
        rw [tensorCovDerivAt_def]
        simp only [ContinuousLinearEquiv.symm_apply_apply]
      rw [hCovDerivAt]
      exact tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
        (I := I) (M := M) g r s T₀ α k (b := b) hb_good
    change tensorChartComponentProjection (E := E) r s Idx Jdx
        (tensorTrivProj (I := I) (M := M) g r s
          (packageAsCcG (I := I) (M := M) g r s S_k_ext) α b) =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          (chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b))
    change tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection b)) =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          (chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b))
    rw [htriv_eq]
  · set cov := TensorRSNabla.tensorRSCovariantDerivative I M r s
      (LeviCivita (I := I) g) with hcov_def
    set σ : Π y : M, TensorRSSpace r s I y :=
      covApply cov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection with hσ_def
    set σ' : Π y : M, TensorRSSpace r s I y :=
      fun y : M => (S_k_ext : Π y' : M, TensorRSSpace r s I y') y with hσ'_def
    have hagree : ∀ᶠ y in 𝓝 b₀, σ y = σ' y := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hb₀_U) (fun y hy_U => ?_)
      have hSk_y :
          (S_k_ext : Π y' : M, TensorRSSpace r s I y') y =
            covApply cov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection y :=
        hU_eq y hy_U
      change covApply cov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection y =
          (S_k_ext : Π y' : M, TensorRSSpace r s I y') y
      exact hSk_y.symm
    have hσ'_total_smooth :
        ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) :=
      S_k_ext.contMDiff
    have hσ'_total_mdiff :
        MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) b₀ :=
      (hσ'_total_smooth b₀).mdifferentiableAt (by simp)
    have htotal_agree :
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ y)) =ᶠ[𝓝 b₀]
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ' y)) := by
      refine hagree.mono (fun y hy => ?_)
      change TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ y) =
        TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (σ' y)
      rw [hy]
    have hσ_total_mdiff :
        MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
          (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun z : M => TensorRSSpace r s I z) y (σ y)) b₀ :=
      (htotal_agree.mdifferentiableAt_iff (𝕜 := ℝ) (I := I)
        (I' := I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))).mpr hσ'_total_mdiff
    have hcov_local : cov.toFun σ b₀ = cov.toFun σ' b₀ :=
      tensorRSCovariantDerivative_congr_of_eventuallyEq
        (I := I) (M := M) g r s
        (σ := σ) (σ' := σ') (x := b₀) hagree hσ_total_mdiff hσ'_total_mdiff
    have hσ'_eq_packed :
        σ' = (fun y : M => (packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection y) := by
      funext y
      simp [hσ'_def, packageAsCcG_toSection]
    rw [hσ'_eq_packed] at hcov_local
    exact hcov_local

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma LHS_eq_covDerivComponentEuclid_S_k_packed
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (k l : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                     fun b : M => TensorRSSpace r s I b⟯)
    {b : M} (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hcov_agree :
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun
      (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b =
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun
      (fun y : M =>
        (packageAsCcG (I := I) (M := M) g r s S_k_ext).toSection y) b) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g)).toFun
            (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) =
      covDerivComponentEuclid (I := I) (M := M) g r s α
          (packageAsCcG (I := I) (M := M) g r s S_k_ext) l Idx Jdx
          ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  let _ : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  set S_k_packed : SmoothCcTensor g r s :=
    packageAsCcG (I := I) (M := M) g r s S_k_ext with hS_k_packed_def
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  have hcov_local_at_v :
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (fun y : M => S_k_packed.toSection y) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
    rw [hcov_agree]
  rw [hcov_local_at_v]
  have hcov_tensor :
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (fun y : M => S_k_packed.toSection y) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
      tensorCovDerivAt (I := I) (M := M) g r s S_k_packed b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) := by
    rw [tensorCovDerivAt_def]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcov_tensor]
  have hcov_chart :
      tensorCovDerivAt (I := I) (M := M) g r s S_k_packed b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b)) =
      chartTensorRSCovariantDerivative (I := I) r s g α S_k_packed.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l) b :=
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s S_k_packed α l (b := b) hb_good
  rw [hcov_chart]
  rw [covDerivComponentEuclid_def]
  have hsymm_te :
      (toEuclidean (E := E)).symm
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
        (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  rw [hsymm_te, hleft_inv]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_eqOn_of_eqOn_openG
    (V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hV_open : IsOpen V)
    (u v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (huv : Set.EqOn u v V)
    (n : Fin (Module.finrank ℝ E)) :
    Set.EqOn (euclidPartial (E := E) n u) (euclidPartial (E := E) n v) V := by
  classical
  intro y hy
  have hVeq : u =ᶠ[𝓝 y] v := huv.eventuallyEq_of_mem (hV_open.mem_nhds hy)
  have hfderiv : fderiv ℝ u y = fderiv ℝ v y :=
    Filter.EventuallyEq.fderiv_eq hVeq
  rw [euclidPartial_def, euclidPartial_def, hfderiv]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E)) :
    ∃ (GlobalCorrection : (Fin r → Fin (Module.finrank ℝ E)) →
                     (Fin s → Fin (Module.finrank ℝ E)) →
                     Fin (Module.finrank ℝ E) →
                     EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (GlobalCorrection0 : (Fin r → Fin (Module.finrank ℝ E)) →
                      (Fin s → Fin (Module.finrank ℝ E)) →
                      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ I' J' m, ContDiffOn ℝ ∞ (GlobalCorrection I' J' m)
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (GlobalCorrection0 I' J')
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M}, b ∈ chartLeviCivitaGoodSet (I := I) α →
        tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)).toFun
                (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g))
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) =
          euclidPartial (E := E) l
            (euclidPartial (E := E) k
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)))
            ((toEuclidean (E := E)) ((extChartAt I α) b)) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
            GlobalCorrection I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
                ((toEuclidean (E := E)) ((extChartAt I α) b))) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            GlobalCorrection0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
              chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
                ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  refine ⟨secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx,
          secondCovDerivChartGlobalValueCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx,
          ?_, ?_, ?_⟩
  · intro I' J' m
    exact GlobalCorrection_eu_contDiffOn (I := I) (M := M) g r s α k l Idx Jdx I' J' m
  · intro I' J'
    exact GlobalCorrection0_eu_contDiffOn (I := I) (M := M) g r s α k l Idx Jdx I' J'
  · intro T₀ b hb_good
    set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
    have hb_source : b ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
    have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hb_source
    have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α :=
      ⟨(extChartAt I α) b, hb_target, rfl⟩
    obtain ⟨S_k_ext, V, hV_open, hV_sub, hb_V, hVeqOn, hcov_agree⟩ :=
      chartPushedRaw_S_k_packed_eqOn (I := I) (M := M) g r s α T₀ k
        (b₀ := b) hb_good
    set S_k_packed : SmoothCcTensor g r s :=
      packageAsCcG (I := I) (M := M) g r s S_k_ext with hS_k_packed_def
    have hy_V : y ∈ V := hb_V
    have hStep2 :
        tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)).toFun
                (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g))
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) =
          covDerivComponentEuclid (I := I) (M := M) g r s α S_k_packed l Idx Jdx y :=
      LHS_eq_covDerivComponentEuclid_S_k_packed
        (I := I) (M := M) g r s α T₀ k l Idx Jdx S_k_ext hb_good hcov_agree
    rw [hStep2]
    have hStep3 :
        covDerivComponentEuclid (I := I) (M := M) g r s α S_k_packed l Idx Jdx y =
          euclidPartial (E := E) l
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α Idx Jdx)) y +
            covDerivLowerOrderTerm (I := I) (M := M) g r s S_k_packed α l Idx Jdx y :=
      covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α S_k_packed l Idx Jdx
        hy_target
    rw [hStep3]
    have hChart_S_k_packed_eq :
        Set.EqOn
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α Idx Jdx))
          (covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx) V :=
      hVeqOn Idx Jdx
    have hPartial_S_k_packed_eq :
        euclidPartial (E := E) l
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α Idx Jdx)) y =
          euclidPartial (E := E) l
            (covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx) y :=
      euclidPartial_eqOn_of_eqOn_openG (E := E) V hV_open _ _
        hChart_S_k_packed_eq l hy_V
    rw [hPartial_S_k_packed_eq]
    have hStep5 :
        euclidPartial (E := E) l
            (covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx) y =
          euclidPartial (E := E) l
              (euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))) y
            + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E)),
                secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l
                    Idx p.1 Jdx p.2 y *
                  rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2 y)
            + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E)),
                secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k
                    Idx p.1 Jdx p.2 y *
                  euclidPartial (E := E) l
                    (rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2) y) :=
      covDerivComponent_second_eq_iteratedFDeriv_add_lowerOrder
        (I := I) (M := M) g r s α T₀ k l Idx Jdx hy_target
    rw [hStep5]
    have hLOterm_expand :
        covDerivLowerOrderTerm (I := I) (M := M) g r s S_k_packed α l Idx Jdx y =
          ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              (euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y
                + covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y) := by
      rw [covDerivLowerOrderTerm_def]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hpush_S :
          tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α p.1 p.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α p.1 p.2) y :=
        (chartPushedRaw_apply_of_mem (I := I) (M := M) α
          (tensorChartComponentRaw (I := I) (M := M) g r s S_k_packed α p.1 p.2)
          hy_target).symm
      rw [hpush_S]
      have hS_eq_T₀ := hVeqOn p.1 p.2 hy_V
      rw [hS_eq_T₀]
      rw [covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α T₀ k p.1 p.2 hy_target]
    rw [hLOterm_expand]
    have hExpand :
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
            (euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y
              + covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y) =
          (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y)
          + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      ring
    rw [hExpand]
    have hInnerLO :
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
            covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α k p.1 p.2 y =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              (covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y *
                chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [covDerivLowerOrderTerm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      have hpush_T :
          tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y :=
        (chartPushedRaw_apply_of_mem (I := I) (M := M) α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2)
          hy_target).symm
      rw [hpush_T]
    rw [hInnerLO]
    have hraw_eq : ∀ (p : (Fin r → Fin (Module.finrank ℝ E)) ×
                          (Fin s → Fin (Module.finrank ℝ E))),
        rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2 y =
          chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y := by
      intro p
      exact rawComponentEuclid_eqOn_chartPushed
        (I := I) (M := M) g r s α T₀ p.1 p.2 hy_target
    have hraw_partial_eq : ∀ (p : (Fin r → Fin (Module.finrank ℝ E)) ×
                                  (Fin s → Fin (Module.finrank ℝ E))),
        euclidPartial (E := E) l
            (rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2) y =
          euclidPartial (E := E) l
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y := by
      intro p
      exact euclidPartial_rawComponentEuclid_eqOn
        (I := I) (M := M) g r s α T₀ l p.1 p.2 hy_target
    have hSecVal_rewrite :
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
          secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l
              Idx p.1 Jdx p.2 y *
            rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2 y) =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l
              Idx p.1 Jdx p.2 y *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hraw_eq p]
    have hSecGrad_rewrite :
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
          secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k
              Idx p.1 Jdx p.2 y *
            euclidPartial (E := E) l
              (rawComponentEuclid (I := I) (M := M) g r s α T₀ p.1 p.2) y) =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k
              Idx p.1 Jdx p.2 y *
            euclidPartial (E := E) l
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hraw_partial_eq p]
    rw [hSecVal_rewrite, hSecGrad_rewrite]
    have hMSum : ∀ (I' : Fin r → Fin (Module.finrank ℝ E))
                  (J' : Fin s → Fin (Module.finrank ℝ E)),
        (∑ m : Fin (Module.finrank ℝ E),
          secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m
            y *
            euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
            euclidPartial (E := E) l
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y +
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
            euclidPartial (E := E) k
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
      intro I' J'
      have hunfold : ∀ m,
          secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m
            y *
            euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y =
          (if m = l then
            secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
          else 0) *
            euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y
          + (if m = k then
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
          else 0) *
            euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
        intro m
        unfold secondCovDerivChartGlobalGradCorrectionCoeff
        ring
      rw [Finset.sum_congr rfl (fun m _ => hunfold m)]
      rw [Finset.sum_add_distrib]
      have hFirstSum :
          (∑ m : Fin (Module.finrank ℝ E),
            (if m = l then
              secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
            else 0) *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
            euclidPartial (E := E) l
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
        rw [Finset.sum_eq_single (l : Fin (Module.finrank ℝ E))]
        · simp
        · intro m _ hml
          simp [hml]
        · intro h
          exact absurd (Finset.mem_univ l) h
      have hSecondSum :
          (∑ m : Fin (Module.finrank ℝ E),
            (if m = k then
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y
            else 0) *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
            euclidPartial (E := E) k
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
        rw [Finset.sum_eq_single (k : Fin (Module.finrank ℝ E))]
        · simp
        · intro m _ hmk
          simp [hmk]
        · intro h
          exact absurd (Finset.mem_univ k) h
      rw [hFirstSum, hSecondSum]
    have hMSum_total :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
          secondCovDerivChartGlobalGradCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J' m
            y *
            euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
              euclidPartial (E := E) l
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y +
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y)) := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      exact hMSum I' J'
    rw [hMSum_total]
    have hDoubleSum_to_pair :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y *
              euclidPartial (E := E) l
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y +
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx I' Jdx J' y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y)) =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (secondCovDerivLOGradCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
              euclidPartial (E := E) l
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y +
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2)) y) := by
      rw [← Finset.sum_product']
      rfl
    rw [hDoubleSum_to_pair]
    rw [Finset.sum_add_distrib]
    have hGC0_total :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          secondCovDerivChartGlobalValueCorrectionCoeff (I := I) (M := M) g r s α k l Idx Jdx I' J'
            y *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y) =
        ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l Idx q.1 Jdx q.2 y +
            ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y := by
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl (fun q _ => ?_)
      unfold secondCovDerivChartGlobalValueCorrectionCoeff
      rfl
    rw [hGC0_total]
    have hGC0_split :
        ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l Idx q.1 Jdx q.2 y +
            ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y =
        (∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          secondCovDerivLOValueCoeff (I := I) (M := M) g r s α k l Idx q.1 Jdx q.2 y *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y)
        + ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      ring
    rw [hGC0_split]
    have hInnerLO_reindex :
        ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
            (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
                covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y) *
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Idx p.1 Jdx p.2 y *
              (covDerivLowerOrderCoeff (I := I) (M := M) g r s α k p.1 q.1 p.2 q.2 y *
                chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α q.1 q.2) y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      ring
    rw [hInnerLO_reindex]
    ring

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/SecondCovDerivExpansion/SecondCovDerivChartProjEuclidGlobal.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/SmoothCoefficientFormula.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Chart hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def secondCovDeriv_GlobalCorrection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
      (I := I) (M := M) g r s α Idx Jdx k l) I' J' m

private noncomputable def secondCovDeriv_GlobalCorrection0
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (Classical.choose_spec
      (secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
        (I := I) (M := M) g r s α Idx Jdx k l)) I' J'

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma secondCovDeriv_GlobalCorrection_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
          (I := I) (M := M) g r s α Idx Jdx k l))).1 I' J' m

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma secondCovDeriv_GlobalCorrection0_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J')
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
          (I := I) (M := M) g r s α Idx Jdx k l))).2.1 I' J'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma secondCovDeriv_GlobalCorrection_pointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g)).toFun
            (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g))
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b))) =
      euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)))
        ((toEuclidean (E := E)) ((extChartAt I α) b)) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
        secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          euclidPartial (E := E) m
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J'
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
            ((toEuclidean (E := E)) ((extChartAt I α) b))) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (secondCovDeriv_chartα_proj_eq_iteratedFDeriv_T₀_eqOn
          (I := I) (M := M) g r s α Idx Jdx k l))).2.2 T₀ hb

private noncomputable def chartFrameTraceΓ_Coeff_1
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (chartFrameTraceΓCorrection_eq_T₀_linear
      (I := I) (M := M) g r s α Idx Jdx) I' J' m

private noncomputable def chartFrameTraceΓ_Coeff_0
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  Classical.choose
    (Classical.choose_spec
      (chartFrameTraceΓCorrection_eq_T₀_linear
        (I := I) (M := M) g r s α Idx Jdx)) I' J'

private lemma chartFrameTraceΓ_Coeff_1_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (chartFrameTraceΓCorrection_eq_T₀_linear
          (I := I) (M := M) g r s α Idx Jdx))).1 I' J' m

private lemma chartFrameTraceΓ_Coeff_0_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (chartFrameTraceΓCorrection_eq_T₀_linear
          (I := I) (M := M) g r s α Idx Jdx))).2.1 I' J'

private lemma chartFrameTraceΓCorrection_pointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b =
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
        chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          euclidPartial (E := E) m
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
            ((toEuclidean (E := E)) ((extChartAt I α) b))) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J'
            ((toEuclidean (E := E)) ((extChartAt I α) b)) *
          chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
            ((toEuclidean (E := E)) ((extChartAt I α) b))) :=
  (Classical.choose_spec
      (Classical.choose_spec
        (chartFrameTraceΓCorrection_eq_T₀_linear
          (I := I) (M := M) g r s α Idx Jdx))).2.2 T₀ hb

private noncomputable def invGramPull
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartInvGramMatrix (I := I) g α
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k l

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma invGramPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (invGramPull (I := I) (M := M) g α k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  chartInvGramMatrix_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α k l

private noncomputable def chartFrameCoordPull
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma chartFrameCoordPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartFrameCoordPull (I := I) (M := M) g α i k)
      (chartTargetEuclid (I := I) (M := M) α) :=
  chartFrameNormGlobalSmoothCoordMatrix_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α i k

private noncomputable def chartFrameCoordDirDerivPull
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => mvfderiv (I := I)
    (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))

omit [BoundarylessManifold I M] in
private lemma chartFrameCoordDirDerivPull_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  chartFrameNormGlobalSmoothCoordMatrix_dirDeriv_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α i k l

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma invGramPull_at_b_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    invGramPull (I := I) (M := M) g α k l
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      chartInvGramMatrix (I := I) g α b k l := by
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  unfold invGramPull
  rw [hsymm, hleft_inv]

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma chartFrameCoordPull_at_b_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartFrameCoordPull (I := I) (M := M) g α i k
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b := by
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  unfold chartFrameCoordPull
  rw [hsymm, hleft_inv]

omit [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma chartFrameCoordDirDerivPull_at_b_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l
        ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      mvfderiv (I := I)
        (chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hsymm : (toEuclidean (E := E)).symm
      ((toEuclidean (E := E)) ((extChartAt I α) b)) =
      (extChartAt I α) b :=
    (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  unfold chartFrameCoordDirDerivPull
  rw [hsymm, hleft_inv]

private noncomputable def C_2_principal
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  invGramPull (I := I) (M := M) g α k l

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma C_2_principal_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (C_2_principal (I := I) (M := M) g α k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  invGramPull_contDiffOn (I := I) (M := M) g α k l

private noncomputable def C_1_firstDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (∑ k : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        invGramPull (I := I) (M := M) g α k l y *
          secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m y) +
    (if I' = Idx ∧ J' = Jdx then
       ∑ i : Fin (Module.finrank ℝ E),
         ∑ l : Fin (Module.finrank ℝ E),
           chartFrameCoordPull (I := I) (M := M) g α i l y *
             chartFrameCoordDirDerivPull (I := I) (M := M) g α i m l y
     else 0) -
    chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m y

private lemma C_1_firstDeriv_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold C_1_firstDeriv
  refine ContDiffOn.sub ?_ ?_
  · refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.sum (fun k _ => ?_)
      refine ContDiffOn.sum (fun l _ => ?_)
      exact (invGramPull_contDiffOn (I := I) (M := M) g α k l).mul
        (secondCovDeriv_GlobalCorrection_contDiffOn
          (I := I) (M := M) g r s α Idx Jdx k l I' J' m)
    · by_cases h : I' = Idx ∧ J' = Jdx
      · simp only [ite_eq_left h]
        refine ContDiffOn.sum (fun i _ => ?_)
        refine ContDiffOn.sum (fun l _ => ?_)
        exact (chartFrameCoordPull_contDiffOn (I := I) (M := M) g α i l).mul
          (chartFrameCoordDirDerivPull_contDiffOn (I := I) (M := M) g α i m l)
      · simp only [ite_eq_right h]
        exact contDiffOn_const
  · exact chartFrameTraceΓ_Coeff_1_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J' m

private noncomputable def C_0_zeroth
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (∑ k : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        invGramPull (I := I) (M := M) g α k l y *
          secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J' y) +
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ l : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          chartFrameCoordPull (I := I) (M := M) g α i l y *
            chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l y *
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y) -
    chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J' y

private lemma C_0_zeroth_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (C_0_zeroth (I := I) (M := M) g r s α Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold C_0_zeroth
  refine ContDiffOn.sub ?_ ?_
  · refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.sum (fun k _ => ?_)
      refine ContDiffOn.sum (fun l _ => ?_)
      exact (invGramPull_contDiffOn (I := I) (M := M) g α k l).mul
        (secondCovDeriv_GlobalCorrection0_contDiffOn
          (I := I) (M := M) g r s α Idx Jdx k l I' J')
    · refine ContDiffOn.sum (fun i _ => ?_)
      refine ContDiffOn.sum (fun l _ => ?_)
      refine ContDiffOn.sum (fun k _ => ?_)
      refine ((chartFrameCoordPull_contDiffOn (I := I) (M := M) g α i l).mul
        (chartFrameCoordDirDerivPull_contDiffOn
          (I := I) (M := M) g α i k l)).mul ?_
      exact covDerivLowerOrderCoeff_contDiffOn
        (I := I) (M := M) g r s α k Idx I' Jdx J'
  · exact chartFrameTraceΓ_Coeff_0_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J'

private noncomputable def rawTensorConnLapLinearFormulaRHS
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s) (b : M) : ℝ :=
  (∑ k, ∑ l,
    C_2_principal (I := I) (M := M) g α k l
        ((toEuclidean (E := E)) ((extChartAt I α) b)) *
      euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)))
        ((toEuclidean (E := E)) ((extChartAt I α) b))) +
  (∑ I' : Fin r → Fin (Module.finrank ℝ E),
    ∑ J' : Fin s → Fin (Module.finrank ℝ E),
    ∑ m,
    C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx I' J' m
        ((toEuclidean (E := E)) ((extChartAt I α) b)) *
      euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
        ((toEuclidean (E := E)) ((extChartAt I α) b))) +
  (∑ I' : Fin r → Fin (Module.finrank ℝ E),
    ∑ J' : Fin s → Fin (Module.finrank ℝ E),
    C_0_zeroth (I := I) (M := M) g r s α Idx Jdx I' J'
        ((toEuclidean (E := E)) ((extChartAt I α) b)) *
      chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
        ((toEuclidean (E := E)) ((extChartAt I α) b)))

private theorem rawTensorConnLap_chartα_raw_eq_T₀_linear_formula_pointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T₀ : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
      rawTensorConnLapLinearFormulaRHS (I := I) (M := M) g r s α Idx Jdx T₀ b := by
  classical
  unfold rawTensorConnLapLinearFormulaRHS
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hb.2
  set P : (Fin r → Fin (Module.finrank ℝ E)) →
          (Fin s → Fin (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → ℝ :=
    fun I' J' m =>
      euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y
    with hP_def
  set R : (Fin r → Fin (Module.finrank ℝ E)) →
          (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' =>
      chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y
    with hR_def
  set PP : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l =>
      euclidPartial (E := E) l
        (euclidPartial (E := E) k
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))) y
    with hPP_def
  set IG : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l => invGramPull (I := I) (M := M) g α k l y
    with hIG_def
  set GC : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
           (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) →
           Fin (Module.finrank ℝ E) → ℝ :=
    fun k l I' J' m =>
      secondCovDeriv_GlobalCorrection (I := I) (M := M) g r s α Idx Jdx k l I' J' m y
    with hGC_def
  set GC0 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
            (Fin r → Fin (Module.finrank ℝ E)) →
            (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun k l I' J' =>
      secondCovDeriv_GlobalCorrection0 (I := I) (M := M) g r s α Idx Jdx k l I' J' y
    with hGC0_def
  set CF : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i l => chartFrameCoordPull (I := I) (M := M) g α i l y
    with hCF_def
  set DCF : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
            Fin (Module.finrank ℝ E) → ℝ :=
    fun i k l => chartFrameCoordDirDerivPull (I := I) (M := M) g α i k l y
    with hDCF_def
  set LC : Fin (Module.finrank ℝ E) →
           (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun k I' J' =>
      covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx I' Jdx J' y
    with hLC_def
  set Γ1 : (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) →
           Fin (Module.finrank ℝ E) → ℝ :=
    fun I' J' m =>
      chartFrameTraceΓ_Coeff_1 (I := I) (M := M) g r s α Idx Jdx I' J' m y
    with hΓ1_def
  set Γ0 : (Fin r → Fin (Module.finrank ℝ E)) →
           (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' =>
      chartFrameTraceΓ_Coeff_0 (I := I) (M := M) g r s α Idx Jdx I' J' y
    with hΓ0_def
  rw [chartPushed_rawConnLap_chart_α_proj_eq_chartInvGram_secondCovDeriv_plus_corrections
    (I := I) (M := M) g r s α T₀ Idx Jdx (b := b) hb]
  rw [chartFrameTraceΓCorrection_pointwise
    (I := I) (M := M) g r s α Idx Jdx T₀ hb_good]
  have hPrincipal_unfold :
      chartInvGramPrincipalSum (I := I) (M := M) g r s α T₀ Idx Jdx b =
        ∑ k, ∑ l,
          IG k l * (PP k l + (∑ I', ∑ J', ∑ m, GC k l I' J' m * P I' J' m)
                          + (∑ I', ∑ J', GC0 k l I' J' * R I' J')) := by
    unfold chartInvGramPrincipalSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [secondCovDeriv_GlobalCorrection_pointwise
      (I := I) (M := M) g r s α Idx Jdx k l T₀ hb_good]
    rw [← invGramPull_at_b_eq (I := I) (M := M) g α k l hb_good]
  rw [hPrincipal_unfold]
  rw [chartLeibnizRemainder_eq_T₀_linear
    (I := I) (M := M) g r s α T₀ Idx Jdx hb]
  have hLeibnizUnfold :
      (∑ i, ∑ l, ∑ k,
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b *
            mvfderiv (I := I)
                (fun z : M =>
                  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) *
            (euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
              ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E)),
                covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
                  chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y)) =
      ∑ i, ∑ l, ∑ k,
        CF i l * DCF i k l *
          (euclidPartial (E := E) k
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
            ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E)),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
                chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b =
        CF i l from
      (chartFrameCoordPull_at_b_eq (I := I) (M := M) g α i l hb_good).symm]
    rw [show mvfderiv (I := I)
          (fun z : M =>
            chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
        DCF i k l from
      (chartFrameCoordDirDerivPull_at_b_eq (I := I) (M := M) g α i k l hb_good).symm]
  rw [hLeibnizUnfold]
  have hPair : ∀ (k : Fin (Module.finrank ℝ E)),
      (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
          chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y) =
      ∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          LC k I' J' * R I' J' := by
    intro k
    rw [← Finset.sum_product']
    rfl
  have hLeibniz_pair' :
      (∑ i, ∑ l, ∑ k,
          CF i l * DCF i k l *
            (euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
              ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E)),
                covDerivLowerOrderCoeff (I := I) (M := M) g r s α k Idx p.1 Jdx p.2 y *
                  chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) y)) =
      ∑ i, ∑ l, ∑ k,
        CF i l * DCF i k l *
          (P Idx Jdx k +
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                LC k I' J' * R I' J') := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hPair k]
  rw [hLeibniz_pair']
  have hC2_RHS :
      (∑ k, ∑ l,
          C_2_principal (I := I) (M := M) g α k l y * PP k l) =
        ∑ k, ∑ l, IG k l * PP k l := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rfl
  have hC1_RHS :
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m,
          C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx I' J' m y *
            P I' J' m) =
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m,
          (∑ k, ∑ l, IG k l * GC k l I' J' m) * P I' J' m) +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m,
          (if I' = Idx ∧ J' = Jdx then
            ∑ i, ∑ l, CF i l * DCF i m l
           else 0) * P I' J' m) -
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m, Γ1 I' J' m * P I' J' m) := by
    have hStep1 :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ m,
            C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx I' J' m y *
              P I' J' m) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ m,
            ((∑ k, ∑ l, IG k l * GC k l I' J' m) * P I' J' m +
            (if I' = Idx ∧ J' = Jdx then
              ∑ i, ∑ l, CF i l * DCF i m l
             else 0) * P I' J' m -
            Γ1 I' J' m * P I' J' m) := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      unfold C_1_firstDeriv
      ring
    rw [hStep1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hC0_RHS :
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          C_0_zeroth (I := I) (M := M) g r s α Idx Jdx I' J' y * R I' J') =
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (∑ k, ∑ l, IG k l * GC0 k l I' J') * R I' J') +
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J') -
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E), Γ0 I' J' * R I' J') := by
    have hStep1 :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            C_0_zeroth (I := I) (M := M) g r s α Idx Jdx I' J' y * R I' J') =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ((∑ k, ∑ l, IG k l * GC0 k l I' J') * R I' J' +
            (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J' -
            Γ0 I' J' * R I' J') := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      unfold C_0_zeroth
      ring
    rw [hStep1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hC2_RHS, hC1_RHS, hC0_RHS]
  have hSwap_GC :
      (∑ k, ∑ l,
          IG k l *
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m, GC k l I' J' m * P I' J' m) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ m, (∑ k, ∑ l, IG k l * GC k l I' J' m) * P I' J' m := by
    have hDist :
        (∑ k, ∑ l,
            IG k l *
              ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                ∑ m, GC k l I' J' m * P I' J' m) =
        ∑ k, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E), ∑ m,
            IG k l * (GC k l I' J' m * P I' J' m) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      rw [Finset.mul_sum]
    rw [hDist]
    rw [show
        (∑ k, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E), ∑ m,
            IG k l * (GC k l I' J' m * P I' J' m)) =
        ∑ k, ∑ l, IG k l *
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m, GC k l I' J' m * P I' J' m from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      rw [Finset.mul_sum]]
    have h1 :
        (∑ k, ∑ l, IG k l *
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                ∑ m, GC k l I' J' m * P I' J' m) =
        ∑ k, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m, IG k l * (GC k l I' J' m * P I' J' m) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      rw [Finset.mul_sum]
    rw [h1]
    rw [show
        (∑ k, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m, IG k l * (GC k l I' J' m * P I' J' m)) =
        ∑ k, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ l, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m, IG k l * (GC k l I' J' m * P I' J' m) from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]]
    rw [Finset.sum_comm]
    rw [show
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ l, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m, IG k l * (GC k l I' J' m * P I' J' m)) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ l, ∑ m, IG k l * (GC k l I' J' m * P I' J' m) from by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]]
    rw [show
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ l, ∑ m, IG k l * (GC k l I' J' m * P I' J' m)) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ k, ∑ l, ∑ m, IG k l * (GC k l I' J' m * P I' J' m) from by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.sum_comm]]
    refine Finset.sum_congr rfl (fun I' _ => ?_)
    refine Finset.sum_congr rfl (fun J' _ => ?_)
    have ha :
        (∑ k, ∑ l, ∑ m, IG k l * (GC k l I' J' m * P I' J' m)) =
        ∑ k, ∑ m, ∑ l, IG k l * (GC k l I' J' m * P I' J' m) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
    rw [ha]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have hSwap_GC0 :
      (∑ k, ∑ l,
          IG k l *
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                GC0 k l I' J' * R I' J') =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            (∑ k, ∑ l, IG k l * GC0 k l I' J') * R I' J' := by
    have hDist :
        (∑ k, ∑ l,
            IG k l *
              ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                  GC0 k l I' J' * R I' J') =
        ∑ k, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            IG k l * (GC0 k l I' J' * R I' J') := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.mul_sum]
    rw [hDist]
    rw [show
        (∑ k, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            IG k l * (GC0 k l I' J' * R I' J')) =
        ∑ k, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ l, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            IG k l * (GC0 k l I' J' * R I' J') from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]]
    rw [Finset.sum_comm]
    rw [show
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ l, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            IG k l * (GC0 k l I' J' * R I' J')) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ l, IG k l * (GC0 k l I' J' * R I' J') from by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]]
    rw [show
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ l, IG k l * (GC0 k l I' J' * R I' J')) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ k, ∑ l, IG k l * (GC0 k l I' J' * R I' J') from by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.sum_comm]]
    refine Finset.sum_congr rfl (fun I' _ => ?_)
    refine Finset.sum_congr rfl (fun J' _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have hLeib_split :
      (∑ i, ∑ l, ∑ k,
          CF i l * DCF i k l *
            (P Idx Jdx k +
              ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                  LC k I' J' * R I' J')) =
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * P Idx Jdx k) +
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l *
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              LC k I' J' * R I' J') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hLeib_split]
  have hLeib_partial_collapse :
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        ∑ m,
          (if I' = Idx ∧ J' = Jdx then
            ∑ i, ∑ l, CF i l * DCF i m l
           else 0) * P I' J' m) =
        ∑ m, (∑ i, ∑ l, CF i l * DCF i m l) * P Idx Jdx m := by
    rw [Finset.sum_eq_single Idx]
    · rw [Finset.sum_eq_single Jdx]
      · refine Finset.sum_congr rfl (fun m _ => ?_)
        simp [and_self]
      · intro J' _ hJne
        refine Finset.sum_eq_zero (fun m _ => ?_)
        simp [hJne]
      · intro hJ; exact absurd (Finset.mem_univ _) hJ
    · intro I' _ hIne
      refine Finset.sum_eq_zero (fun J' _ => ?_)
      refine Finset.sum_eq_zero (fun m _ => ?_)
      simp [hIne]
    · intro hI; exact absurd (Finset.mem_univ _) hI
  have hLeib_partial_factor :
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * P Idx Jdx k) =
      ∑ k, (∑ i, ∑ l, CF i l * DCF i k l) * P Idx Jdx k := by
    have hcomm1 :
        (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * P Idx Jdx k) =
        ∑ i, ∑ k, ∑ l, CF i l * DCF i k l * P Idx Jdx k := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [hcomm1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  have hLeib_zeroth_match :
      (∑ i, ∑ l, ∑ k, CF i l * DCF i k l *
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              LC k I' J' * R I' J') =
      ∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J' := by
    have hL :
        (∑ i, ∑ l, ∑ k, CF i l * DCF i k l *
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                LC k I' J' * R I' J') =
        ∑ i, ∑ l, ∑ k, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            CF i l * DCF i k l * LC k I' J' * R I' J' := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      ring
    rw [hL]
    have hR :
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            (∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J') * R I' J') =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ i, ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J' * R I' J' := by
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul]
    rw [hR]
    have hS1 :
        (∑ i, ∑ l, ∑ k, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            CF i l * DCF i k l * LC k I' J' * R I' J') =
        ∑ i, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            CF i l * DCF i k l * LC k I' J' * R I' J' := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_comm]
    rw [hS1]
    have hS2 :
        (∑ i, ∑ l, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            CF i l * DCF i k l * LC k I' J' * R I' J') =
        ∑ i, ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ l, ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            CF i l * DCF i k l * LC k I' J' * R I' J' := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [hS2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I' _ => ?_)
    have hT1 :
        (∑ i, ∑ l, ∑ k, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          CF i l * DCF i k l * LC k I' J' * R I' J') =
        ∑ i, ∑ l, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ k, CF i l * DCF i k l * LC k I' J' * R I' J' := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_comm]
    rw [hT1]
    have hT2 :
        (∑ i, ∑ l, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ k, CF i l * DCF i k l * LC k I' J' * R I' J') =
        ∑ i, ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∑ l, ∑ k, CF i l * DCF i k l * LC k I' J' * R I' J' := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [hT2]
    rw [Finset.sum_comm]
  have hPrincipal_distrib :
      (∑ k, ∑ l,
          IG k l * (PP k l + (∑ I', ∑ J', ∑ m, GC k l I' J' m * P I' J' m)
                          + (∑ I', ∑ J', GC0 k l I' J' * R I' J'))) =
      (∑ k, ∑ l, IG k l * PP k l) +
      (∑ k, ∑ l, IG k l *
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E), ∑ m,
              GC k l I' J' m * P I' J' m)) +
      (∑ k, ∑ l, IG k l *
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E), GC0 k l I' J' * R I' J')) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hPrincipal_distrib]
  rw [hSwap_GC, hSwap_GC0]
  rw [hLeib_partial_collapse, hLeib_partial_factor.symm, hLeib_zeroth_match]
  ring

theorem rawTensorConnLap_chartα_raw_eq_T₀_linear_formula
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ (C_2 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (C_1 : (Fin r → Fin (Module.finrank ℝ E)) →
              (Fin s → Fin (Module.finrank ℝ E)) →
              Fin (Module.finrank ℝ E) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (C_0 : (Fin r → Fin (Module.finrank ℝ E)) →
              (Fin s → Fin (Module.finrank ℝ E)) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ k l, ContDiffOn ℝ ∞ (C_2 k l) (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J' m, ContDiffOn ℝ ∞ (C_1 I' J' m) (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (C_0 I' J') (chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M},
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            chartLeviCivitaGoodSet (I := I) α →
          tensorChartComponentRaw (I := I) (M := M) g r s
            (rawTensorConnLapSmooth (I := I) g r s T₀) α Idx Jdx b =
            (∑ k, ∑ l,
              C_2 k l ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                euclidPartial (E := E) l
                  (euclidPartial (E := E) k
                    (chartPushedRaw I α (tensorChartComponentRaw g r s T₀ α Idx Jdx)))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) +
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m,
              C_1 I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                euclidPartial (E := E) m
                  (chartPushedRaw I α (tensorChartComponentRaw g r s T₀ α I' J'))
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) +
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              C_0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                chartPushedRaw I α (tensorChartComponentRaw g r s T₀ α I' J')
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  refine ⟨C_2_principal (I := I) (M := M) g α,
    C_1_firstDeriv (I := I) (M := M) g r s α Idx Jdx,
    C_0_zeroth (I := I) (M := M) g r s α Idx Jdx,
    fun k l => C_2_principal_contDiffOn (I := I) (M := M) g α k l,
    fun I' J' m => C_1_firstDeriv_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J' m,
    fun I' J' => C_0_zeroth_contDiffOn (I := I) (M := M) g r s α Idx Jdx I' J', ?_⟩
  intro T₀ b hb
  exact rawTensorConnLap_chartα_raw_eq_T₀_linear_formula_pointwise
    (I := I) (M := M) g r s α Idx Jdx T₀ hb

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/SmoothCoefficientFormula.lean ======
