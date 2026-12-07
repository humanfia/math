-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/OffDiagonalCurvatureCore.lean, DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/PartialMetricTrace.lean, DifferentialGeometry/Geometry/Connection/Laplacian/FrozenFrameTrace.lean, DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/FrameCurvatureCore.lean, DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/GradientSlotLeibniz.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.SecondOrderDefect.MetricTraceFrame
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.CovariantCompatibility
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Algebra
import Submission.DG.Geometry.Connection.TensorNabla.Naturality.LocalCongruence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/OffDiagonalCurvatureCore.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section DifferentialIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

omit [CompactSpace M] in
theorem covGradRoughLapCurv_toSection_eq_sub
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    (covGradRoughLapCurv (I := I) (M := M) g T₀).toSection x =
      (rawTensorConnLapSmooth (I := I) g 0 3
          (covGrad (I := I) (M := M) g 0 2 T₀)).toSection x -
        (covGrad (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T₀)).toSection x := by
  rw [covGradRoughLapCurv]
  rw [SmoothCcTensor.toSection_sub]
  rfl

omit [CompactSpace M] in
theorem rawTensorConnLap_gradTensor_toSection_eq_frame_trace
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    (rawTensorConnLapSmooth (I := I) g 0 3
        (covGrad (I := I) (M := M) g 0 2 T₀)).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorSecondCovDeriv (I := I) g 0 3
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x := by
  rw [rawTensorConnLapSmooth_toSection_apply]
  exact rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g 0 3
    (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem secondCovDeriv_gradTensor_antisymm_eq_riemannOp
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Y : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    tensorSecondCovDeriv (I := I) g 0 3 X Y
        (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x -
      tensorSecondCovDeriv (I := I) g 0 3 Y X
        (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x =
      riemannOp (tensorCov (I := I) g 0 3) x (X x) (Y x)
        ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) :=
  tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g 0 3
    (T := fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y)
    hX hY (covGrad_contMDiff_totalSpaceMk (I := I) (M := M) g T₀)

end DifferentialIdentities

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem riemannOp_gradTensor_offDiag_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ v w : TangentSpace I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (riemannOp (tensorCov (I := I) g 0 3) x v w
              ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x)) ≤
          Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) := by
  obtain ⟨Cx, hCx_nonneg, hbound⟩ :=
    exists_Cx_riemannianFiberNormSq_riemannOp_tensorCovS_le (I := I) (M := M) g 3 x
  refine ⟨Cx, hCx_nonneg, fun v w => ?_⟩
  exact hbound v w ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x)

omit [CompactSpace M] in
theorem riemannOp_gradTensor_offDiag_frame_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ i j : Fin (Module.finrank ℝ E),
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (riemannOp (tensorCov (I := I) g 0 3) x
              (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x)
              ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x)) ≤
          Cx * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) := by
  obtain ⟨Cx, hCx_nonneg, hbound⟩ :=
    riemannOp_gradTensor_offDiag_fiberNormSq_le (I := I) (M := M) g T₀ x
  refine ⟨Cx, hCx_nonneg, fun i j => ?_⟩
  have hii : g.inner x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x i x) = 1 := by
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
    simpa using this
  have hjj : g.inner x (smoothOrthoFrame (I := I) g x j x)
      (smoothOrthoFrame (I := I) g x j x) = 1 := by
    have := smoothOrthoFrame_orthonormal_at_center (I := I) g x j j
    simpa using this
  have h := hbound (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x)
  rw [hii, hjj] at h
  simpa using h

end Curvature

end Geometry

end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/OffDiagonalCurvatureCore.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/PartialMetricTrace.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def metricTrace2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (H : (Π b : M, TangentSpace I b) → (Π b : M, TangentSpace I b) →
      (Π b : M, TensorRSSpace r s I b) → (z : M) → TensorRSSpace r s I z)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    TensorRSSpace r s I x :=
  ∑ i : Fin (Module.finrank ℝ E),
    H (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
lemma metricTrace2_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (H : (Π b : M, TangentSpace I b) → (Π b : M, TangentSpace I b) →
      (Π b : M, TensorRSSpace r s I b) → (z : M) → TensorRSSpace r s I z)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    metricTrace2 (I := I) g r s H T x =
      ∑ i : Fin (Module.finrank ℝ E),
        H (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T x := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem metricTrace2_secondCovDeriv_eq_metricTraceHessian
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s) T x =
      metricTraceHessian (I := I) g r s T x := by
  rw [metricTrace2_def, metricTraceHessian_def]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem rawTensorConnLap_eq_metricTrace2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    rawTensorConnLap (I := I) g r s T x =
      metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s) T x := by
  rw [metricTrace2_secondCovDeriv_eq_metricTraceHessian]
  exact rawTensorConnLap_eq_metricTraceHessian (I := I) g r s T x

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricTrace2_eq_gWeighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s) T x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        g.inner x (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x j x) •
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T x
            (smoothOrthoFrame (I := I) g x j x) := by
  rw [metricTrace2_secondCovDeriv_eq_metricTraceHessian]
  exact metricTraceHessian_eq_gWeighted_firstSlot (I := I) g r s T x

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem frame_pairing_locally_const
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    (fun y : M => g.inner y
        (smoothOrthoFrame (I := I) g x i y)
        (smoothOrthoFrame (I := I) g x j y)) =ᶠ[nhds x]
      (fun _ : M => (if i = j then (1 : ℝ) else 0)) := by
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with y hy
  exact smoothOrthoFrame_orthonormal (I := I) g x hy i j

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem connection_smoothOrthoFrame_inner_add_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) (w : TangentSpace I x) :
    g.inner x
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x w)
        (smoothOrthoFrame (I := I) g x j x)
      + g.inner x
        (smoothOrthoFrame (I := I) g x i x)
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x j) x w) = 0 := by
  classical
  have hEi : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y
        (smoothOrthoFrame (I := I) g x i y)) x :=
    (smoothOrthoFrame_smooth (I := I) g x i).contMDiffAt.mdifferentiableAt (by simp)
  have hEj : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y
        (smoothOrthoFrame (I := I) g x j y)) x :=
    (smoothOrthoFrame_smooth (I := I) g x j).contMDiffAt.mdifferentiableAt (by simp)
  have hmfderiv0 : mfderiv I 𝓘(ℝ) (fun y : M => g.inner y
        (smoothOrthoFrame (I := I) g x i y)
        (smoothOrthoFrame (I := I) g x j y)) x w = 0 := by
    rw [(frame_pairing_locally_const (I := I) g x i j).mfderiv_eq, mfderiv_const]
    rfl
  have hmc := (LeviCivita_isMetricCompatible (I := I) g).apply
    (Y := fun y => smoothOrthoFrame (I := I) g x i y)
    (Z := fun y => smoothOrthoFrame (I := I) g x j y)
    (x := x) hEi hEj w
  rw [hmfderiv0] at hmc
  exact hmc.symm

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem cometric_diagonal_skew
    (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) (w : TangentSpace I x) :
    g.inner x
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x w)
        (smoothOrthoFrame (I := I) g x i x) = 0 := by
  have hcore := connection_smoothOrthoFrame_inner_add_eq_zero (I := I) g x i i w
  have hsymm : g.inner x
        (smoothOrthoFrame (I := I) g x i x)
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x w) =
      g.inner x
        ((LeviCivita (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x w)
        (smoothOrthoFrame (I := I) g x i x) := g.symm x _ _
  rw [hsymm] at hcore
  linarith

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/PartialMetricTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/FrozenFrameTrace.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem firstSlotHessMap_eq_secondCovDeriv_field
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X Y : Π b : M, TangentSpace I b) (T : Π b : M, TensorRSSpace r s I b) (y : M) :
    firstSlotHessMap (I := I) g r s Y T y (X y) =
      tensorSecondCovDeriv (I := I) g r s X Y T y := by
  rw [tensorSecondCovDeriv_eq_firstSlotHessMap]

noncomputable def frozenFrameTrace
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x y : M) :
    TensorRSSpace r s I y :=
  ∑ i : Fin (Module.finrank ℝ E),
    tensorSecondCovDeriv (I := I) g r s
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma frozenFrameTrace_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x y : M) :
    frozenFrameTrace (I := I) g r s T x y =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorSecondCovDeriv (I := I) g r s
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem frozenFrameTrace_self_eq_metricTrace2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    frozenFrameTrace (I := I) g r s T x x =
      metricTrace2 (I := I) g r s (tensorSecondCovDeriv (I := I) g r s) T x := by
  rw [frozenFrameTrace_def, metricTrace2_def]

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem frozenFrameTrace_eq_gWeighted_of_mem_neighborhood
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x : M) {y : M}
    (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x) :
    frozenFrameTrace (I := I) g r s T x y =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        g.inner y (smoothOrthoFrame (I := I) g x i y)
            (smoothOrthoFrame (I := I) g x j y) •
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T y
            (smoothOrthoFrame (I := I) g x j y) := by
  classical
  rw [frozenFrameTrace_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorSecondCovDeriv_eq_firstSlotHessMap]
  rw [show (∑ j : Fin (Module.finrank ℝ E),
        g.inner y (smoothOrthoFrame (I := I) g x i y)
            (smoothOrthoFrame (I := I) g x j y) •
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T y
            (smoothOrthoFrame (I := I) g x j y)) =
      ∑ j : Fin (Module.finrank ℝ E),
        (if i = j then
          firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T y
            (smoothOrthoFrame (I := I) g x j y)
          else 0) from by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smoothOrthoFrame_orthonormal (I := I) g x hy i j]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij, one_smul]
    · rw [ite_eq_right hij, ite_eq_right hij, zero_smul]]
  rw [Finset.sum_ite_eq (Finset.univ) i
    (fun j => firstSlotHessMap (I := I) g r s (smoothOrthoFrame (I := I) g x i) T y
      (smoothOrthoFrame (I := I) g x j y))]
  rw [ite_eq_left (Finset.mem_univ i)]

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/FrozenFrameTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/FrameCurvatureCore.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
    riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
theorem frame_offDiag_curvature_sum_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M)
    (a : Fin (Module.finrank ℝ E)) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (∑ i : Fin (Module.finrank ℝ E),
            riemannOp (tensorCov (I := I) g 0 3) x
              (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x a x)
              ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x)) ≤
        ((Module.finrank ℝ E : ℝ)) ^ 2 * Cx *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) := by
  classical
  obtain ⟨Cx, hCx_nonneg, hpair⟩ :=
    riemannOp_gradTensor_offDiag_frame_fiberNormSq_le (I := I) (M := M) g T₀ x
  refine ⟨Cx, hCx_nonneg, ?_⟩
  set rS : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) with hrS_def
  set F : Fin (Module.finrank ℝ E) → TensorRSSpace 0 3 I x := fun i =>
    riemannOp (tensorCov (I := I) g 0 3) x
      (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x a x)
      ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) with hF_def
  have hsum_le :
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x (∑ i : Fin (Module.finrank ℝ E), F i) ≤
        ((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) *
          ∑ i : Fin (Module.finrank ℝ E),
            riemannianFiberNormSq (I := I) (M := M) g 0 3 x (F i) :=
    riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 3 x Finset.univ F
  have hper_le :
      ∑ i : Fin (Module.finrank ℝ E),
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x (F i) ≤
        ∑ _i : Fin (Module.finrank ℝ E), Cx * rS :=
    Finset.sum_le_sum (fun i _ => hpair i a)
  have hcard : ((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) =
      (Module.finrank ℝ E : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hconst_sum : (∑ _i : Fin (Module.finrank ℝ E), Cx * rS) =
      (Module.finrank ℝ E : ℝ) * (Cx * rS) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 3 x (∑ i : Fin (Module.finrank ℝ E), F i)
        ≤ ((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) *
            ∑ i : Fin (Module.finrank ℝ E),
              riemannianFiberNormSq (I := I) (M := M) g 0 3 x (F i) := hsum_le
    _ ≤ ((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) *
          (∑ _i : Fin (Module.finrank ℝ E), Cx * rS) := by
        refine mul_le_mul_of_nonneg_left hper_le ?_
        rw [hcard]; positivity
    _ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * (Cx * rS)) := by
        rw [hcard, hconst_sum]
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * Cx * rS := by ring

omit [CompactSpace M] in
theorem exists_frame_offDiag_curvature_sum_fiberNormSq_bound
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M)
    (a : Fin (Module.finrank ℝ E)) :
    ∃ K : ℝ, 0 ≤ K ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (∑ i : Fin (Module.finrank ℝ E),
            riemannOp (tensorCov (I := I) g 0 3) x
              (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x a x)
              ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x)) ≤
        K * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((covGrad (I := I) (M := M) g 0 2 T₀).toSection x) := by
  obtain ⟨Cx, hCx_nonneg, hbound⟩ :=
    frame_offDiag_curvature_sum_fiberNormSq_le (I := I) (M := M) g T₀ x a
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * Cx, ?_, hbound⟩
  positivity

section FrozenFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem frozenFrameTrace_eq_rawTensorConnLap_fixedFrame
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b) (x y : M) :
    frozenFrameTrace (I := I) g r s T x y =
      rawTensorConnLapFixedFrame (I := I) g r s (smoothOrthoFrame (I := I) g x) T y := by
  rw [frozenFrameTrace_def, rawTensorConnLap_fixedFrame_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorSecondCovDeriv_def]

omit [CompactSpace M] [I.Boundaryless] in
theorem frozenFrameTrace_eq_rawTensorConnLap_of_mem_neighborhood
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b)
    (hT_total : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) {y : M} (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x) :
    frozenFrameTrace (I := I) g r s T x y = rawTensorConnLap (I := I) g r s T y := by
  rw [frozenFrameTrace_eq_rawTensorConnLap_fixedFrame]
  exact (rawTensorConnLap_eq_fixedFrame_of_orthonormal (I := I) g r s T hT_total
    (B := smoothOrthoFrame (I := I) g x)
    (fun i => smoothOrthoFrame_smooth (I := I) g x i) y
    (fun i j => smoothOrthoFrame_orthonormal (I := I) g x hy i j)).symm

omit [CompactSpace M] [I.Boundaryless] in
theorem rawTensorConnLap_eventuallyEq_frozenFrameTrace
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b)
    (hT_total : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) :
    ∀ᶠ y in 𝓝 x, rawTensorConnLap (I := I) g r s T y =
      frozenFrameTrace (I := I) g r s T x y := by
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with y hy
  exact (frozenFrameTrace_eq_rawTensorConnLap_of_mem_neighborhood (I := I) g r s T hT_total x hy).symm

end FrozenFrame

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/FrameCurvatureCore.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/GradientSlotLeibniz.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covApply_covApply_section_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        ((tensorCov (I := I) g r s).toFun
          (covApply (tensorCov (I := I) g r s) B T) y (B y))) := by
  have hInner := covApplyRS_contMDiff (I := I) g r s hT hB
  have hOuter := covApplyRS_contMDiff (I := I) g r s hInner hB
  exact hOuter

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covApply_christoffel_section_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        ((tensorCov (I := I) g r s).toFun T y
          ((LeviCivita (I := I) g).toFun B y (B y)))) := by
  have hChristoffel : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := TangentSpace I) y
        ((LeviCivita (I := I) g).toFun B y (B y))) := by
    have hBplus : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% B) := by
      rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ from rfl]; exact hB
    have hOn := covApply_contMDiffOn (cov := LeviCivita (I := I) g) hB hBplus
    intro b
    exact hOn.contMDiffAt (Filter.univ_mem)
  exact covApplyRS_contMDiff (I := I) g r s hT hChristoffel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorSecondCovDeriv_section_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        (tensorSecondCovDeriv (I := I) g r s B B T y)) := by
  have hFirst := covApply_covApply_section_contMDiff (I := I) g r s hT hB
  have hSecond := covApply_christoffel_section_contMDiff (I := I) g r s hT hB
  have hSub := hFirst.sub_section hSecond
  have hpt : (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        (tensorSecondCovDeriv (I := I) g r s B B T y)) =
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        ((tensorCov (I := I) g r s).toFun
            (covApply (tensorCov (I := I) g r s) B T) y (B y) -
          (tensorCov (I := I) g r s).toFun T y
            ((LeviCivita (I := I) g).toFun B y (B y)))) := by
    funext y; rw [tensorSecondCovDeriv_def]
  rw [hpt]
  exact hSub

omit [CompactSpace M] [I.Boundaryless] in
theorem frozenFrameTrace_section_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        (frozenFrameTrace (I := I) g r s T x y)) := by
  classical
  have hsummand : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y
          (tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y)) :=
    fun i => tensorSecondCovDeriv_section_contMDiff (I := I) g r s hT
      (smoothOrthoFrame_smooth (I := I) g x i)
  have hsum := ContMDiff.sum_section (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
    (t := fun i (y : M) =>
      tensorSecondCovDeriv (I := I) g r s
        (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y)
    (fun i _ => hsummand i)
  have hpt : (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        (frozenFrameTrace (I := I) g r s T x y)) =
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y
        (∑ i : Fin (Module.finrank ℝ E),
          tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y)) := by
    funext y; rw [frozenFrameTrace_def]
  rw [hpt]
  exact hsum

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorCov_toFun_finset_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {ι : Type*} (t : Finset ι) (σ : ι → Π b : M, TensorRSSpace r s I b) {x : M}
    (hσ : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (σ i y)) x) :
    (tensorCov (I := I) g r s).toFun (fun y : M => ∑ i ∈ t, σ i y) x =
      ∑ i ∈ t, (tensorCov (I := I) g r s).toFun (σ i) x := by
  classical
  set cov := tensorCov (I := I) g r s with hcov_def
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    rw [show (fun y : M => ∑ _i ∈ (∅ : Finset ι), σ _i y) =
        (0 : Π b : M, TensorRSSpace r s I b) from by
      funext y; rw [Finset.sum_empty]; rfl]
    exact cov.isCovariantDerivativeOnUniv.zero (x := x) (mem_univ x)
  | insert a t' ha ih =>
    have hpartial : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (∑ i ∈ t', σ i y)) x :=
      MDifferentiableAt.sum_section (s := t')
        (t := fun i (y : M) => σ i y) (fun i _ => hσ i)
    have hadd := cov.isCovariantDerivativeOnUniv.add
      (σ := (fun y => σ a y : Π b : M, TensorRSSpace r s I b))
      (σ' := (fun y => ∑ i ∈ t', σ i y : Π b : M, TensorRSSpace r s I b))
      (hσ a) hpartial (mem_univ x)
    have hsection : (fun y : M => ∑ i ∈ insert a t', σ i y) =
        ((fun y => σ a y : Π b : M, TensorRSSpace r s I b) +
          (fun y => ∑ i ∈ t', σ i y : Π b : M, TensorRSSpace r s I b)) := by
      funext y; rw [Finset.sum_insert ha]; rfl
    rw [hsection, hadd, Finset.sum_insert ha]
    rw [ih]

omit [CompactSpace M] [I.Boundaryless] in
theorem covDeriv_frozenFrameTrace_eq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) (v : TangentSpace I x) :
    (tensorCov (I := I) g r s).toFun
        (fun y : M => frozenFrameTrace (I := I) g r s T x y) x v =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g r s).toFun
          (fun y : M => tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y) x v := by
  classical
  have hfrozen : (fun y : M => frozenFrameTrace (I := I) g r s T x y) =
      (fun y : M => ∑ i : Fin (Module.finrank ℝ E),
        tensorSecondCovDeriv (I := I) g r s
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y) := by
    funext y; rw [frozenFrameTrace_def]
  rw [hfrozen]
  have hσ : ∀ i : Fin (Module.finrank ℝ E),
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y
          (tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y)) x :=
    fun i => (tensorSecondCovDeriv_section_contMDiff (I := I) g r s hT
      (smoothOrthoFrame_smooth (I := I) g x i)).mdifferentiable (by norm_num) x
  rw [tensorCov_toFun_finset_sum (I := I) g r s Finset.univ
    (fun i (y : M) => tensorSecondCovDeriv (I := I) g r s
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y) hσ]
  rw [sum_apply]

omit [CompactSpace M] [I.Boundaryless] in
theorem covDeriv_rawConnLap_eq_frozenFrameTrace_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) (v : TangentSpace I x) :
    (tensorCov (I := I) g r s).toFun
        (fun y : M => rawTensorConnLap (I := I) g r s T y) x v =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g r s).toFun
          (fun y : M => tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y) x v := by
  classical
  have hagree : ∀ᶠ y in 𝓝 x, rawTensorConnLap (I := I) g r s T y =
      frozenFrameTrace (I := I) g r s T x y :=
    rawTensorConnLap_eventuallyEq_frozenFrameTrace (I := I) g r s T hT x
  have hLap : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (rawTensorConnLap (I := I) g r s T y)) x :=
    (rawTensorConnLap_contMDiff (I := I) g r s T hT).mdifferentiable (by norm_num) x
  have hFrozen : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (frozenFrameTrace (I := I) g r s T x y)) x :=
    (frozenFrameTrace_section_contMDiff (I := I) g r s hT x).mdifferentiable (by norm_num) x
  have hcongr := tensorRSCovariantDerivative_congr_of_eventuallyEq (I := I) g r s
    (σ := fun y : M => rawTensorConnLap (I := I) g r s T y)
    (σ' := fun y : M => frozenFrameTrace (I := I) g r s T x y)
    hagree hLap hFrozen
  rw [show (tensorCov (I := I) g r s).toFun
        (fun y : M => rawTensorConnLap (I := I) g r s T y) x v =
      ((tensorCov (I := I) g r s).toFun
        (fun y : M => rawTensorConnLap (I := I) g r s T y) x) v from rfl]
  rw [hcongr]
  exact covDeriv_frozenFrameTrace_eq_sum (I := I) g r s hT x v

omit [CompactSpace M] [I.Boundaryless] in
theorem covDerivMap_rawConnLap_eq_frozenFrameTrace_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) :
    (tensorCov (I := I) g r s).toFun
        (fun y : M => rawTensorConnLap (I := I) g r s T y) x =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g r s).toFun
          (fun y : M => tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y) x := by
  refine ContinuousLinearMap.ext (fun v => ?_)
  rw [sum_apply]
  exact covDeriv_rawConnLap_eq_frozenFrameTrace_sum (I := I) g r s hT x v

omit [CompactSpace M] [I.Boundaryless] in
theorem covGradBundleEquiv_covDeriv_rawConnLap_eq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {T : Π b : M, TensorRSSpace r s I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) y (T y)))
    (x : M) :
    covGradBundleEquiv (I := I) (M := M) r s x
        ((tensorCov (I := I) g r s).toFun
          (fun y : M => rawTensorConnLap (I := I) g r s T y) x) =
      ∑ i : Fin (Module.finrank ℝ E),
        covGradBundleEquiv (I := I) (M := M) r s x
          ((tensorCov (I := I) g r s).toFun
            (fun y : M => tensorSecondCovDeriv (I := I) g r s
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i) T y) x) := by
  rw [covDerivMap_rawConnLap_eq_frozenFrameTrace_sum (I := I) g r s hT x]
  exact map_sum (covGradBundleEquiv (I := I) (M := M) r s x) _ _

omit [CompactSpace M] in
theorem covGrad_rawConnLap_toSection_eq_frame_sum
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    (covGrad (I := I) (M := M) g 0 2
        (rawTensorConnLapSmooth (I := I) g 0 2 T₀)).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        covGradBundleEquiv (I := I) (M := M) 0 2 x
          ((tensorCov (I := I) g 0 2).toFun
            (fun y : M => tensorSecondCovDeriv (I := I) g 0 2
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (fun z : M => T₀.toSection z) y) x) := by
  have hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) y (T₀.toSection y)) :=
    T₀.toSection.contMDiff
  rw [covGrad_toSection_apply (I := I) (M := M) g 0 2
    (rawTensorConnLapSmooth (I := I) g 0 2 T₀) x]
  rw [show (fun y : M => (rawTensorConnLapSmooth (I := I) g 0 2 T₀).toSection y) =
      (fun y : M => rawTensorConnLap (I := I) g 0 2 (fun z : M => T₀.toSection z) y) from by
    funext y; rw [rawTensorConnLapSmooth_toSection_apply]]
  exact covGradBundleEquiv_covDeriv_rawConnLap_eq_sum (I := I) g 0 2 hT x

omit [CompactSpace M] in
theorem covGradRoughLapCurv_toSection_eq_frame_sum
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    (covGradRoughLapCurv (I := I) (M := M) g T₀).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensorSecondCovDeriv (I := I) g 0 3
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x -
          covGradBundleEquiv (I := I) (M := M) 0 2 x
            ((tensorCov (I := I) g 0 2).toFun
              (fun y : M => tensorSecondCovDeriv (I := I) g 0 2
                (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
                (fun z : M => T₀.toSection z) y) x)) := by
  classical
  rw [covGradRoughLapCurv_toSection_eq_sub (I := I) (M := M) g T₀ x]
  rw [rawTensorConnLap_gradTensor_toSection_eq_frame_trace (I := I) (M := M) g T₀ x]
  rw [covGrad_rawConnLap_toSection_eq_frame_sum (I := I) (M := M) g T₀ x]
  rw [← Finset.sum_sub_distrib]

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SecondOrderDefect/GradientSlotLeibniz.lean ======
