-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/ChartTwistBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/SlotBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/SlotChartSmoothness.lean, DifferentialGeometry/Analysis/Spectral/Tensor/ChartLeviCivitaParallelCLMOpNorm.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovariantDerivativeBounds/SlotCorrection/ChartComponentFormula.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovariantDerivativeBounds/SlotCorrection/Kernel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Analysis.Spectral.Tensor.TrivProj.CovNormBound
import Submission.DG.Analysis.Sobolev.HebeyBlock.ChartParallelTransportOpNorm.ChartLeviCivitaParallelCLM
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Local
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SCovariantDerivative
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import Submission.DG.Tensor.RSTensor.Norm.Operator
import Submission.DG.Tensor.RSTensor.Coordinates.BasisEvaluation
import Submission.DG.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartLeviCivitaParallelExtend
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/ChartTwistBound.lean ======
section



noncomputable section


open Bundle Set IsManifold ContinuousLinearMap ContinuousMultilinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]


omit [T2Space M] in
lemma chartRSTwist_opNorm_le
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    ‖chartRSTwist (I := I) (M := M) α b r s T‖ ≤
      ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r * ‖T‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · have : (0 : ℝ) ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r * ‖T‖ := by positivity
    exact this
  intro α'
  rw [chartRSTwist_apply]
  have hA :
      ‖α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b)‖ ≤
        ‖α'‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r := by
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      α' (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  set u : Tensor0SModel r ℝ E :=
    α'.compContinuousLinearMap
      (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b) with hu_def
  have hB : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  have hC :
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)‖ ≤
        ‖T u‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s := by
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (T u) (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hCsorted :
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)‖ ≤
        ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s * ‖T u‖ := by
    calc
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)‖
          ≤ ‖T u‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s := hC
      _ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s * ‖T u‖ := by ring
  have h_pow_nn : 0 ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s := by positivity
  have h_T_le : ‖T u‖ ≤ ‖T‖ *
    (‖α'‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r) := by
    calc
      ‖T u‖ ≤ ‖T‖ * ‖u‖ := hB
      _ ≤ ‖T‖ * (‖α'‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r) := by
            have h_T_nn : 0 ≤ ‖T‖ := norm_nonneg _
            exact mul_le_mul_of_nonneg_left hA h_T_nn
  have h_combined :
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)‖ ≤
        ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
          (‖T‖ * (‖α'‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r)) :=
    hCsorted.trans <| mul_le_mul_of_nonneg_left h_T_le h_pow_nn
  have h_final :
      ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
          (‖T‖ * (‖α'‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r)) =
        ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
          ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r * ‖T‖ * ‖α'‖ := by ring
  rw [h_final] at h_combined
  exact h_combined


omit [T2Space M] in
lemma chartRSTwistInv_opNorm_le
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    ‖chartRSTwistInv (I := I) (M := M) α b r s T‖ ≤
      ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
        ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r * ‖T‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · have : (0 : ℝ) ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
        ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r * ‖T‖ := by positivity
    exact this
  intro α'
  rw [chartRSTwistInv_apply]
  have hA :
      ‖α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)‖ ≤
        ‖α'‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r := by
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      α' (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  set u : Tensor0SModel r ℝ E :=
    α'.compContinuousLinearMap
      (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b) with hu_def
  have hB : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  have hC :
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)‖ ≤
        ‖T u‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s := by
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (T u) (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hCsorted :
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)‖ ≤
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s * ‖T u‖ := by
    calc
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)‖
          ≤ ‖T u‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s := hC
      _ = ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s * ‖T u‖ := by ring
  have h_pow_nn : 0 ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s := by positivity
  have h_T_le : ‖T u‖ ≤ ‖T‖ *
    (‖α'‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r) := by
    calc
      ‖T u‖ ≤ ‖T‖ * ‖u‖ := hB
      _ ≤ ‖T‖ * (‖α'‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r) := by
            have h_T_nn : 0 ≤ ‖T‖ := norm_nonneg _
            exact mul_le_mul_of_nonneg_left hA h_T_nn
  have h_combined :
      ‖(T u).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)‖ ≤
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
          (‖T‖ * (‖α'‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r)) :=
    hCsorted.trans <| mul_le_mul_of_nonneg_left h_T_le h_pow_nn
  have h_final :
      ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
          (‖T‖ * (‖α'‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r)) =
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
          ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r * ‖T‖ * ‖α'‖ := by ring
  rw [h_final] at h_combined
  exact h_combined

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/ChartTwistBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/SlotBound.lean ======
section

open DifferentialGeometry.Analysis.Sobolev.HebeyBlock
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold MeasureTheory Set Filter Finset DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma section_norm_eq_toFun_norm
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensor g r s) (b : M) :
    ‖S.toSection b‖ = ‖S.toFun b‖ := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [CompactSpace M] in
private lemma tsupport_chartAtlasPOU_subset_chartAt_source (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (chartAt H α).source := by
  intro b hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    pouTsupport_subset_baseSet (I := I) (M := M) α hb
  rw [trivializationAt_baseSet_eq_chartAt_source (I := I)] at hb_base
  exact hb_base

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem tsupport_chartAtlasPOU_subset_chartAt_source_of_isSubordinate (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (chartAt H α).source :=
  (chartAtlasPOU_isSubordinate I M) α

private noncomputable def chartModelBasisCoordSup (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] : ℝ :=
  (Finset.univ : Finset (Fin (Module.finrank ℝ E))).sup'
    (by
      refine Finset.univ_nonempty_iff.mpr ?_
      exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩)
    (fun i => ‖((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖)

private noncomputable def chartModelBasisVecSup (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] : ℝ :=
  (Finset.univ : Finset (Fin (Module.finrank ℝ E))).sup'
    (by
      refine Finset.univ_nonempty_iff.mpr ?_
      exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩)
    (fun k => ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖)

private lemma chartModelBasisCoordSup_nonneg :
    0 ≤ chartModelBasisCoordSup E := by
  classical
  unfold chartModelBasisCoordSup
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
    refine Finset.univ_nonempty_iff.mpr ?_
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  obtain ⟨i₀, hi₀⟩ := hne
  have h_nn : (0 : ℝ) ≤ ‖((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i₀).toContinuousLinearMap‖ :=
    norm_nonneg _
  exact h_nn.trans (Finset.le_sup'
    (f := fun i => ‖((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖) hi₀)

private lemma chartModelBasisVecSup_nonneg :
    0 ≤ chartModelBasisVecSup E := by
  classical
  unfold chartModelBasisVecSup
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
    refine Finset.univ_nonempty_iff.mpr ?_
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  obtain ⟨k₀, hk₀⟩ := hne
  have h_nn : (0 : ℝ) ≤ ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₀‖ := norm_nonneg _
  exact h_nn.trans (Finset.le_sup'
    (f := fun k => ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖) hk₀)

private lemma norm_coord_le_chartModelBasisCoordSup
    (i : Fin (Module.finrank ℝ E)) :
    ‖((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖ ≤
      chartModelBasisCoordSup E := by
  classical
  unfold chartModelBasisCoordSup
  exact Finset.le_sup'
    (f := fun i => ‖((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖)
    (Finset.mem_univ _)

private lemma norm_basis_le_chartModelBasisVecSup
    (k : Fin (Module.finrank ℝ E)) :
    ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ ≤ chartModelBasisVecSup E := by
  classical
  unfold chartModelBasisVecSup
  exact Finset.le_sup'
    (f := fun k => ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖)
    (Finset.mem_univ _)

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma christoffelCorrection_summand_opNorm_le
    (g : SmoothRiemannianMetric I M) (α : M) (b : M) (Y : E)
    (i j k : Fin (Module.finrank ℝ E))
    (C_J : ℝ) (hCJ : ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤ C_J)
    (hCJ_nn : 0 ≤ C_J)
    (C_Γ : ℝ) (hCΓ : |chartChristoffel (I := I) g α i j k (extChartAt I α b)| ≤ C_Γ)
    (hCΓ_nn : 0 ≤ C_Γ) :
    ‖(((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.comp
          (trivToE (I := I) α b)).smulRight
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j *
            chartChristoffel (I := I) g α i j k (extChartAt I α b)) •
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)‖ ≤
      chartModelBasisCoordSup E * C_J *
        (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) *
        chartModelBasisVecSup E := by
  classical
  set L_i : E →L[ℝ] ℝ := ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
  set L_j : E →L[ℝ] ℝ := ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap
  set Γijk : ℝ := chartChristoffel (I := I) g α i j k (extChartAt I α b)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have hcomp_le :
      ‖L_i.comp (trivToE (I := I) α b)‖ ≤
        ‖L_i‖ * ‖trivToE (I := I) α b‖ :=
    ContinuousLinearMap.opNorm_comp_le L_i (trivToE (I := I) α b)
  have h_triv_eq_chartJ :
      ‖trivToE (I := I) α b‖ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ := rfl
  rw [h_triv_eq_chartJ] at hcomp_le
  have h_scalar_norm :
      ‖((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j * Γijk) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ =
        |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j * Γijk| * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [h_scalar_norm]
  have h_repr_eq : (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j = L_j Y := rfl
  have h_repr_bound : |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j| ≤ ‖L_j‖ * ‖Y‖ := by
    rw [h_repr_eq]
    have := L_j.le_opNorm Y
    have h_abs : ‖L_j Y‖ = |L_j Y| := Real.norm_eq_abs _
    rw [h_abs] at this
    exact this
  have h_abs_mul : |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j * Γijk| =
      |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j| * |Γijk| := abs_mul _ _
  have h_Lj_le : ‖L_j‖ ≤ chartModelBasisCoordSup E :=
    norm_coord_le_chartModelBasisCoordSup (E := E) j
  have h_Lj_nn : 0 ≤ ‖L_j‖ := norm_nonneg _
  have h_Y_nn : 0 ≤ ‖Y‖ := norm_nonneg _
  have h_abs_Γ_nn : 0 ≤ |Γijk| := abs_nonneg _
  have h_scalar_bound :
      |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j * Γijk| ≤
        chartModelBasisCoordSup E * ‖Y‖ * C_Γ := by
    rw [h_abs_mul]
    have h1 : |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j| * |Γijk| ≤
        (‖L_j‖ * ‖Y‖) * C_Γ := by
      have hpos : 0 ≤ ‖L_j‖ * ‖Y‖ := by positivity
      have h_mid : |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j| * |Γijk| ≤
          (‖L_j‖ * ‖Y‖) * |Γijk| :=
        mul_le_mul_of_nonneg_right h_repr_bound h_abs_Γ_nn
      have h_end : (‖L_j‖ * ‖Y‖) * |Γijk| ≤ (‖L_j‖ * ‖Y‖) * C_Γ :=
        mul_le_mul_of_nonneg_left hCΓ hpos
      linarith
    have hΓ_nn : 0 ≤ C_Γ := hCΓ_nn
    have h_step : (‖L_j‖ * ‖Y‖) * C_Γ ≤
        (chartModelBasisCoordSup E * ‖Y‖) * C_Γ := by
      have h_left : ‖L_j‖ * ‖Y‖ ≤ chartModelBasisCoordSup E * ‖Y‖ :=
        mul_le_mul_of_nonneg_right h_Lj_le h_Y_nn
      exact mul_le_mul_of_nonneg_right h_left hΓ_nn
    have h_eq : (chartModelBasisCoordSup E * ‖Y‖) * C_Γ =
        chartModelBasisCoordSup E * ‖Y‖ * C_Γ := by ring
    linarith
  have h_ek_le : ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ ≤ chartModelBasisVecSup E :=
    norm_basis_le_chartModelBasisVecSup (E := E) k
  have h_ek_nn : 0 ≤ ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ := norm_nonneg _
  have h_Li_le : ‖L_i‖ ≤ chartModelBasisCoordSup E :=
    norm_coord_le_chartModelBasisCoordSup (E := E) i
  have h_Li_nn : 0 ≤ ‖L_i‖ := norm_nonneg _
  have h_J_nn : 0 ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ := norm_nonneg _
  have h_coord_nn : 0 ≤ chartModelBasisCoordSup E := chartModelBasisCoordSup_nonneg
  have h_vec_nn : 0 ≤ chartModelBasisVecSup E := chartModelBasisVecSup_nonneg
  set A : ℝ := ‖L_i.comp (trivToE (I := I) α b)‖
  set B : ℝ := |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j * Γijk| * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hB_nn : 0 ≤ B := by
    refine mul_nonneg ?_ h_ek_nn
    exact abs_nonneg _
  have hA_le : A ≤ chartModelBasisCoordSup E * C_J := by
    refine hcomp_le.trans ?_
    have h_first : ‖L_i‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤
        chartModelBasisCoordSup E * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ :=
      mul_le_mul_of_nonneg_right h_Li_le h_J_nn
    have h_second :
        chartModelBasisCoordSup E * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤
          chartModelBasisCoordSup E * C_J :=
      mul_le_mul_of_nonneg_left hCJ h_coord_nn
    linarith
  have hB_le : B ≤ (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) *
      chartModelBasisVecSup E := by
    have h_first :
        |(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j * Γijk| * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ ≤
          (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) *
            ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ :=
      mul_le_mul_of_nonneg_right h_scalar_bound h_ek_nn
    have h_second :
        (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ ≤
          (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) *
            chartModelBasisVecSup E := by
      have h_left_nn : 0 ≤ chartModelBasisCoordSup E * ‖Y‖ * C_Γ := by positivity
      exact mul_le_mul_of_nonneg_left h_ek_le h_left_nn
    linarith
  have hRHS_nn : 0 ≤ (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) *
      chartModelBasisVecSup E := by positivity
  have h_AB_le :
      A * B ≤ (chartModelBasisCoordSup E * C_J) *
        ((chartModelBasisCoordSup E * ‖Y‖ * C_Γ) * chartModelBasisVecSup E) := by
    have h_lhs : A * B ≤ (chartModelBasisCoordSup E * C_J) * B :=
      mul_le_mul_of_nonneg_right hA_le hB_nn
    have h_lhs2_nn : 0 ≤ chartModelBasisCoordSup E * C_J := by positivity
    have h_rhs : (chartModelBasisCoordSup E * C_J) * B ≤
        (chartModelBasisCoordSup E * C_J) *
          ((chartModelBasisCoordSup E * ‖Y‖ * C_Γ) * chartModelBasisVecSup E) :=
      mul_le_mul_of_nonneg_left hB_le h_lhs2_nn
    linarith
  have h_rearrange :
      (chartModelBasisCoordSup E * C_J) *
        ((chartModelBasisCoordSup E * ‖Y‖ * C_Γ) * chartModelBasisVecSup E) =
      chartModelBasisCoordSup E * C_J *
        (chartModelBasisCoordSup E * ‖Y‖ * C_Γ) *
        chartModelBasisVecSup E := by ring
  linarith

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private def pouTsupportSet (α : M) : Set M :=
  tsupport (fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem pouTsupportSet_isCompact (α : M) :
    IsCompact (pouTsupportSet (I := I) (M := M) α) :=
  (isClosed_tsupport _).isCompact

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem pouTsupportSet_subset_chartAt_source (α : M) :
    pouTsupportSet (I := I) (M := M) α ⊆ (chartAt H α).source :=
  (chartAtlasPOU_isSubordinate I M) α

private noncomputable def chartModelBasisVecSup' (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] : ℝ :=
  (Finset.univ : Finset (Fin (Module.finrank ℝ E))).sup'
    (by
      refine Finset.univ_nonempty_iff.mpr ?_
      exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩)
    (fun k => ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖)

private lemma chartModelBasisVecSup'_nonneg :
    0 ≤ chartModelBasisVecSup' E := by
  classical
  unfold chartModelBasisVecSup'
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty := by
    refine Finset.univ_nonempty_iff.mpr ?_
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  obtain ⟨k₀, hk₀⟩ := hne
  have h_nn : (0 : ℝ) ≤ ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k₀‖ := norm_nonneg _
  exact h_nn.trans (Finset.le_sup'
    (f := fun k => ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖) hk₀)

private lemma norm_basis_le_chartModelBasisVecSup'
    (k : Fin (Module.finrank ℝ E)) :
    ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖ ≤ chartModelBasisVecSup' E := by
  classical
  unfold chartModelBasisVecSup'
  exact Finset.le_sup'
    (f := fun k => ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k‖)
    (Finset.mem_univ _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartLeviCivitaParallelCLM_chartBasisVecFiber_opNorm_le_factors
    (g : SmoothRiemannianMetric I M) (α b : M)
    (j : Fin (Module.finrank ℝ E))
    (C_J C_Jinv C_χ : ℝ)
    (hCJ : ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤ C_J) (_hCJ_nn : 0 ≤ C_J)
    (hCJinv : ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ≤ C_Jinv)
      (hCJinv_nn : 0 ≤ C_Jinv)
    (hCχ : ∀ Y : E, ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * ‖Y‖)
    (hCχ_nn : 0 ≤ C_χ) :
    ‖chartLeviCivitaParallelCLM (I := I) g α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)‖ ≤
      C_Jinv * C_χ * (C_J * C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) := by
  classical
  unfold chartLeviCivitaParallelCLM
  set Y : E :=
    trivToE (I := I) α b
      ((DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b : TangentSpace I b)) with hY_def
  have h_comp_le :
      ‖(trivFromE (I := I) α b).comp
          (christoffelCorrection (I := I) g α b Y)‖ ≤
        ‖trivFromE (I := I) α b‖ *
          ‖christoffelCorrection (I := I) g α b Y‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h_χ_le : ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * ‖Y‖ := hCχ Y
  have h_trivFromE_norm : ‖trivFromE (I := I) α b‖ = ‖chartTrivializationLinearMapSymm (I := I)
    (M := M) α b‖ :=
    rfl
  have h_trivFromE_le : ‖trivFromE (I := I) α b‖ ≤ C_Jinv := by
    rw [h_trivFromE_norm]; exact hCJinv
  have h_trivFromE_nn : 0 ≤ ‖trivFromE (I := I) α b‖ := norm_nonneg _
  have h_X_eq : (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b : TangentSpace I b) =
      trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := rfl
  have h_Y_le : ‖Y‖ ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
      (‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) := by
    rw [hY_def, h_X_eq]
    have h1 :
        ‖trivToE (I := I) α b (trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))‖ ≤
          ‖trivToE (I := I) α b‖ *
            ‖trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)‖ :=
      (trivToE (I := I) α b).le_opNorm _
    have h2 :
        ‖trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)‖ ≤
          ‖trivFromE (I := I) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ :=
      (trivFromE (I := I) α b).le_opNorm _
    have h_triv_J : ‖trivToE (I := I) α b‖ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ :=
      rfl
    have h_triv_Jinv : ‖trivFromE (I := I) α b‖ =
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ := rfl
    have h_J_nn : 0 ≤ ‖trivToE (I := I) α b‖ := norm_nonneg _
    calc ‖trivToE (I := I) α b (trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))‖
        ≤ ‖trivToE (I := I) α b‖ *
            ‖trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)‖ := h1
      _ ≤ ‖trivToE (I := I) α b‖ *
            (‖trivFromE (I := I) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) :=
            mul_le_mul_of_nonneg_left h2 h_J_nn
      _ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
            (‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
              j‖) := by
            rw [h_triv_J, h_triv_Jinv]
  have hej_nn : 0 ≤ ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ := norm_nonneg _
  have h_J_nn : 0 ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ := norm_nonneg _
  have h_Jinv_nn : 0 ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ := norm_nonneg _
  have h_Y_le' : ‖Y‖ ≤ C_J * (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) := by
    refine h_Y_le.trans ?_
    have h_inner_le :
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ ≤
          C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ :=
      mul_le_mul_of_nonneg_right hCJinv hej_nn
    have h_inner_nn :
        0 ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ :=
      mul_nonneg h_Jinv_nn hej_nn
    calc
      ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖)
          ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
              (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) :=
            mul_le_mul_of_nonneg_left h_inner_le h_J_nn
      _ ≤ C_J * (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) := by
            have h_rhs_nn : 0 ≤ C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ :=
              mul_nonneg hCJinv_nn hej_nn
            exact mul_le_mul_of_nonneg_right hCJ h_rhs_nn
  have h_χ_le' :
      ‖christoffelCorrection (I := I) g α b Y‖ ≤
        C_χ * (C_J * (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖)) := by
    refine h_χ_le.trans ?_
    exact mul_le_mul_of_nonneg_left h_Y_le' hCχ_nn
  have h_χ_nn : 0 ≤ ‖christoffelCorrection (I := I) g α b Y‖ := norm_nonneg _
  have h_step1 :
      ‖trivFromE (I := I) α b‖ *
          ‖christoffelCorrection (I := I) g α b Y‖ ≤
        C_Jinv * (C_χ * (C_J * (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖))) := by
    have h_first :
        ‖trivFromE (I := I) α b‖ *
            ‖christoffelCorrection (I := I) g α b Y‖ ≤
          C_Jinv * ‖christoffelCorrection (I := I) g α b Y‖ :=
      mul_le_mul_of_nonneg_right h_trivFromE_le h_χ_nn
    have h_second :
        C_Jinv * ‖christoffelCorrection (I := I) g α b Y‖ ≤
          C_Jinv * (C_χ * (C_J * (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖))) :=
      mul_le_mul_of_nonneg_left h_χ_le' hCJinv_nn
    linarith
  have h_rearrange :
      C_Jinv * (C_χ * (C_J * (C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖))) =
        C_Jinv * C_χ * (C_J * C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖) := by ring
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem chartLeviCivitaParallelCLM_chartBasisVec_opNorm_isBounded_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (α : M) :
    letI cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      g.toContinuousRiemannianMetric
    letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨cg.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : M}, b ∈ pouTsupportSet (I := I) (M := M) α →
        ∀ (j : Fin (Module.finrank ℝ E)),
          ‖chartLeviCivitaParallelCLM (I := I) g α b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)‖ ≤ C := by
  classical
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  set K : Set M := pouTsupportSet (I := I) (M := M) α with hK_def
  have hK_compact : IsCompact K := pouTsupportSet_isCompact (I := I) (M := M) α
  have hK_base : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet :=
    pouTsupport_subset_baseSet (I := I) (M := M) α
  obtain ⟨C_B, hC_B_nn, hC_B⟩ :=
    chartLeviCivitaParallelCLM_opNorm_isBounded_on_pouTsupport
      (I := I) (M := M) g α
  obtain ⟨C_Jinv, hCJinv_nn, hCJinv_bound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.HebeyBlock.chartTrivInv_opNorm_isBounded_on_compact
      (I := I) (M := M) g α hK_compact hK_base
  set C_e : ℝ := chartModelBasisVecSup' E with hCe_def
  have hCe_nn : 0 ≤ C_e := chartModelBasisVecSup'_nonneg
  set C : ℝ := C_B * (C_Jinv * C_e) with hC_def
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, ?_⟩
  intro b hb j
  have h_X_eq : (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b : TangentSpace I b) =
      trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := rfl
  have h_ej_le : ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ ≤ C_e :=
    norm_basis_le_chartModelBasisVecSup' (E := E) j
  have h_ej_nn : 0 ≤ ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ := norm_nonneg _
  have h_trivFromE_le : ‖trivFromE (I := I) α b‖ ≤ C_Jinv := hCJinv_bound b hb
  have h_Xb_le : ‖(DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b : TangentSpace I b)‖ ≤
      C_Jinv * C_e := by
    rw [h_X_eq]
    calc ‖trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)‖
        ≤ ‖trivFromE (I := I) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ :=
          (trivFromE (I := I) α b).le_opNorm _
      _ ≤ C_Jinv * C_e := by
          have h1 : ‖trivFromE (I := I) α b‖ * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ ≤
              C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ :=
            mul_le_mul_of_nonneg_right h_trivFromE_le h_ej_nn
          have h2 : C_Jinv * ‖(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j‖ ≤ C_Jinv * C_e :=
            mul_le_mul_of_nonneg_left h_ej_le hCJinv_nn
          linarith
  have h_clm_le :
      ‖chartLeviCivitaParallelCLM (I := I) g α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)‖ ≤
        C_B * ‖(DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b‖ :=
    hC_B (b := b) hb (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)
  have h_chain : C_B * ‖(DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b‖ ≤ C := by
    rw [hC_def]
    exact mul_le_mul_of_nonneg_left h_Xb_le hC_B_nn
  exact h_clm_le.trans h_chain

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorSlotSubstCLM_apply_norm_le (n : ℕ) (b : M)
    (Φ : Fin n → (TangentSpace I b →L[ℝ] TangentSpace I b))
    (x : Tensor0SSpace n I b) :
    ‖tensorSlotSubstCLM (I := I) n b Φ x‖ ≤
      (∏ i : Fin n, ‖Φ i‖) * ‖x‖ := by
  classical
  have hsubst_eq :
      tensorSlotSubstCLM (I := I) n b Φ x =
        (tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b).symm
          ((ContinuousMultilinearMap.compContinuousLinearMapL
              (𝕜 := ℝ) (E := fun _ : Fin n => E) (F := ℝ) Φ)
            ((tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x)) := by
    change ((tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b).symm
          : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ →L[ℝ]
              Tensor0SSpace n I b).comp
        ((tangentCompCLMLE (I := I) (M := M) n b Φ).comp
          ((tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b)
            : Tensor0SSpace n I b →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)) x =
        (tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b).symm
          ((ContinuousMultilinearMap.compContinuousLinearMapL
              (𝕜 := ℝ) (E := fun _ : Fin n => E) (F := ℝ) Φ)
            ((tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [hsubst_eq]
  rw [tensor0SSpace_continuousLinearEquiv_symm_norm_apply (𝕜 := ℝ) (E := E)
      (I := I) (M := M) n b _]
  have hopBound :
      ‖ContinuousMultilinearMap.compContinuousLinearMapL
          (𝕜 := ℝ) (E := fun _ : Fin n => E) (F := ℝ) Φ‖ ≤
        ∏ i : Fin n, ‖Φ i‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
      (𝕜 := ℝ) (E := fun _ : Fin n => E) ℝ Φ
  have hCLEx_nn :
      0 ≤ ‖(tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x‖ :=
    norm_nonneg _
  have hCLM_le :
      ‖(ContinuousMultilinearMap.compContinuousLinearMapL
            (𝕜 := ℝ) (E := fun _ : Fin n => E) (F := ℝ) Φ)
          ((tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x)‖ ≤
        ‖ContinuousMultilinearMap.compContinuousLinearMapL
            (𝕜 := ℝ) (E := fun _ : Fin n => E) (F := ℝ) Φ‖ *
          ‖(tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hCLM_le' :
      ‖(ContinuousMultilinearMap.compContinuousLinearMapL
            (𝕜 := ℝ) (E := fun _ : Fin n => E) (F := ℝ) Φ)
          ((tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x)‖ ≤
        (∏ i : Fin n, ‖Φ i‖) *
          ‖(tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) n b) x‖ :=
    hCLM_le.trans (mul_le_mul_of_nonneg_right hopBound hCLEx_nn)
  rw [tensor0SSpace_continuousLinearEquiv_norm_apply (𝕜 := ℝ) (E := E)
      (I := I) (M := M) n b x] at hCLM_le'
  exact hCLM_le'

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma tangentSlotCLM_factor_norm_le (n : ℕ) (b : M)
    (k : Fin n) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (i : Fin n) :
    ‖tangentSlotCLM (I := I) n k Φ i‖ ≤ max ‖Φ‖ 1 := by
  classical
  by_cases hi : i = k
  · rw [hi, tangentSlotCLM_self]
    exact le_max_left _ _
  · rw [tangentSlotCLM_other (I := I) n k Φ hi]
    have h_id : ‖(ContinuousLinearMap.id ℝ (TangentSpace I b))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    exact h_id.trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma tangentSlotCLM_prod_norm_le (n : ℕ) (b : M)
    (k : Fin n) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) :
    (∏ i : Fin n, ‖tangentSlotCLM (I := I) n k Φ i‖) ≤
      (max ‖Φ‖ 1) ^ n := by
  classical
  have h_pow : (max ‖Φ‖ 1) ^ n = ∏ _i : Fin n, max ‖Φ‖ 1 := by
    rw [Finset.prod_const]; simp
  rw [h_pow]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _; exact norm_nonneg _
  · intro i _; exact tangentSlotCLM_factor_norm_le (I := I) n b k Φ i

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/SlotBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/SlotChartSmoothness.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates


noncomputable section


open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open DifferentialGeometry.Tensor0SBundle

section ParallelGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

private local instance parallelGeneral_complete_E : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] in
private lemma chartE_section_repr_contMDiffOn_chartSource
    (α : M) {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun b : M => chartESectionRepr (I := I) α X b)
      ((chartAt H α).source) := by
  classical
  intro b hb_source
  have hbase_eq :
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hbase_eq]; exact hb_source
  have hX_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% X) b :=
    hX.contMDiffAt
  have h := (contMDiffAt_section_iff_chartE I α X (k := (⊤ : ℕ∞)) hb_base).mp hX_at
  exact h.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma chartE_section_repr_basis_component_contMDiffOn_chartSource
    (α : M) {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (chartESectionRepr (I := I) α X b)) j)
      ((chartAt H α).source) := by
  classical
  have hbase :=
    chartE_section_repr_contMDiffOn_chartSource (I := I) (M := M) α (X := X) hX
  have hcoord_clm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
    (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).contMDiff
  intro b hb
  exact (hcoord_clm.contMDiffAt).comp_contMDiffWithinAt b (hbase b hb)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma chartChristoffel_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => chartChristoffel (I := I) g α i j k (extChartAt I α b))
      ((chartAt H α).source) := by
  classical
  intro b hb_source
  have hφ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) b :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) hb_source
  have h_target_open : IsOpen ((extChartAt I α).target : Set E) :=
    isOpen_extChartAt_target α
  have h_int_eq : interior ((extChartAt I α).target : Set E) =
      (extChartAt I α).target := h_target_open.interior_eq
  have hb_ext_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hb_source
  have hxφ_target : extChartAt I α b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_ext_source
  have hxφ_int : extChartAt I α b ∈
      interior ((extChartAt I α).target : Set E) := by
    rw [h_int_eq]; exact hxφ_target
  have hΓ_on : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
      (interior (extChartAt I α).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g α i j k
  have hΓ_chart : ContDiffAt ℝ ∞ (chartChristoffel (I := I) g α i j k)
      (extChartAt I α b) :=
    hΓ_on.contDiffAt (isOpen_interior.mem_nhds hxφ_int)
  exact (hΓ_chart.comp_contMDiffAt hφ_at).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma christoffelCorrectionCLM_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α X)
      ((chartAt H α).source) := by
  classical
  unfold christoffelCorrectionCLM
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun i _ => ?_)
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun j _ => ?_)
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun k _ => ?_)
  have hrepr_smooth :=
    chartE_section_repr_basis_component_contMDiffOn_chartSource
      (I := I) (M := M) α (X := X) hX (j := j)
  have hΓ_smooth :=
    chartChristoffel_contMDiffOn_chartSource (I := I) (M := M) g α i j k
  have hscalar : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (chartESectionRepr (I := I) α X b)) j *
        chartChristoffel (I := I) g α i j k (extChartAt I α b))
      ((chartAt H α).source) :=
    hrepr_smooth.mul hΓ_smooth
  have hblock_const : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun (_ : M) => christoffelBlockCLM (E := E) i k)
      ((chartAt H α).source) :=
    contMDiffOn_const
  exact hscalar.smul hblock_const

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma chartLeviCivitaParallelCLM_trivImage_eq_christoffelCorrectionCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π b : M, TangentSpace I b) {b : M}
    (hb : b ∈ (chartAt H α).source) :
    (trivializationAt (E →L[ℝ] E)
        (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
        ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2 =
      christoffelCorrectionCLM (I := I) g α X b := by
  classical
  have hbase_eq :
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hbase_eq]; exact hb
  have htriv :
      (trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2 =
        ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          α b α b (chartLeviCivitaParallelCLM (I := I) g α b X) := rfl
  rw [htriv]
  ext w
  have hLHS_unfold :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        α b α b (chartLeviCivitaParallelCLM (I := I) g α b X) w =
      trivToE (I := I) α b
        ((chartLeviCivitaParallelCLM (I := I) g α b X) (trivFromE (I := I) α b w)) :=
    rfl
  rw [hLHS_unfold]
  rw [chartLeviCivitaParallelCLM_apply (I := I) g α b X (trivFromE (I := I) α b w)]
  rw [trivToE_trivFromE (I := I) α hb_base]
  have hY :
      trivToE (I := I) α b (X b) =
        chartESectionRepr (I := I) α X b := rfl
  rw [hY]
  exact christoffelCorrection_eq_christoffelCorrectionCLM (I := I) g α X hb_base w

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
theorem chartLeviCivitaParallelCLM_trivImage_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π b : M, TangentSpace I b)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M =>
        (trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2)
      ((chartAt H α).source) := by
  classical
  have h_χ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α X)
      ((chartAt H α).source) :=
    christoffelCorrectionCLM_contMDiffOn_chartSource
      (I := I) (M := M) g α (X := X) hX
  refine h_χ.congr ?_
  intro b hb
  exact (chartLeviCivitaParallelCLM_trivImage_eq_christoffelCorrectionCLM
    (I := I) (M := M) g α X hb)

end ParallelGeneral

section ParallelChartBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

private local instance parallelChartBasis_complete_E : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma chartE_section_repr_chartBasisVec_eq_const_on_chart_source
    (α : M) (j : Fin (Module.finrank ℝ E)) :
    ∀ b ∈ (chartAt H α).source,
      chartESectionRepr (I := I) α (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j := by
  intro b hb
  have hbase_eq :
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hbase_eq]; exact hb
  have h1 :
      chartESectionRepr (I := I) α (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b =
        trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) := rfl
  rw [h1]
  have h2 := DifferentialGeometry.Tensor.Coordinates.trivializationAt_chartBasisVec_snd (I := I) α j (x := b) hb_base
  change (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j
  rw [Bundle.Trivialization.continuousLinearMapAt_apply
    (R := ℝ) (trivializationAt E (TangentSpace I) α) b]
  rw [(trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem
    (R := ℝ) hb_base]
  exact h2

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma chartE_section_repr_chartBasisVec_basis_component_contMDiffOn_chartSource
    (α : M) (j : Fin (Module.finrank ℝ E))
    (j' : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (chartESectionRepr (I := I) α
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b)) j')
      ((chartAt H α).source) := by
  classical
  have h_const_on :
      ∀ b ∈ (chartAt H α).source,
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (chartESectionRepr (I := I) α
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b)) j' =
          (if j' = j then (1 : ℝ) else 0) := by
    intro b hb
    have h_repr_eq :
        chartESectionRepr (I := I) α
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b =
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j :=
      chartE_section_repr_chartBasisVec_eq_const_on_chart_source
        (I := I) (M := M) α j b hb
    rw [h_repr_eq]
    have h_repr_self :
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
          Finsupp.single j (1 : ℝ) :=
      Module.Basis.repr_self (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j
    rw [h_repr_self]
    by_cases hj' : j' = j
    · simp [hj']
    · simp [hj']
  refine ContMDiffOn.congr (contMDiffOn_const (c :=
    (if j' = j then (1 : ℝ) else 0))) ?_
  intro b hb
  exact h_const_on b hb

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma chartChristoffel_contMDiffOn_chartSource'
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j' k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => chartChristoffel (I := I) g α i j' k (extChartAt I α b))
      ((chartAt H α).source) := by
  classical
  intro b hb_source
  have hφ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) b :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) hb_source
  have h_target_open : IsOpen ((extChartAt I α).target : Set E) :=
    isOpen_extChartAt_target α
  have h_int_eq : interior ((extChartAt I α).target : Set E) =
      (extChartAt I α).target := h_target_open.interior_eq
  have hb_ext_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hb_source
  have hxφ_target : extChartAt I α b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_ext_source
  have hxφ_int : extChartAt I α b ∈
      interior ((extChartAt I α).target : Set E) := by
    rw [h_int_eq]; exact hxφ_target
  have hΓ_on : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j' k)
      (interior (extChartAt I α).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g α i j' k
  have hΓ_chart : ContDiffAt ℝ ∞ (chartChristoffel (I := I) g α i j' k)
      (extChartAt I α b) :=
    hΓ_on.contDiffAt (isOpen_interior.mem_nhds hxφ_int)
  exact (hΓ_chart.comp_contMDiffAt hφ_at).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma christoffelCorrectionCLM_chartBasisVec_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))
      ((chartAt H α).source) := by
  classical
  unfold christoffelCorrectionCLM
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun i _ => ?_)
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun j' _ => ?_)
  refine contMDiffOn_finsetSum (t := Finset.univ) (fun k _ => ?_)
  have hrepr_smooth :=
    chartE_section_repr_chartBasisVec_basis_component_contMDiffOn_chartSource
      (I := I) (M := M) α j j'
  have hΓ_smooth :=
    chartChristoffel_contMDiffOn_chartSource' (I := I) (M := M) g α i j' k
  have hscalar : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (chartESectionRepr (I := I) α
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b)) j' *
        chartChristoffel (I := I) g α i j' k (extChartAt I α b))
      ((chartAt H α).source) :=
    hrepr_smooth.mul hΓ_smooth
  have hblock_const : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun (_ : M) => christoffelBlockCLM (E := E) i k)
      ((chartAt H α).source) :=
    contMDiffOn_const
  exact hscalar.smul hblock_const

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
theorem chartLeviCivitaParallelCLM_chartBasisVec_trivImage_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M =>
        (trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2)
      ((chartAt H α).source) := by
  classical
  have h_χ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))
      ((chartAt H α).source) :=
    christoffelCorrectionCLM_chartBasisVec_contMDiffOn_chartSource
      (I := I) (M := M) g α j
  refine h_χ.congr ?_
  intro b hb
  classical
  have hbase_eq :
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hbase_eq]; exact hb
  ext w
  have hLHS_unfold :
      (trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2 w =
        ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          α b α b
          (chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)) w := rfl
  rw [hLHS_unfold]
  have hLHS_unfold' :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          α b α b
          (chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)) w =
        trivToE (I := I) α b
          ((chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))
            (trivFromE (I := I) α b w)) := rfl
  rw [hLHS_unfold']
  rw [chartLeviCivitaParallelCLM_apply (I := I) g α b
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) (trivFromE (I := I) α b w)]
  rw [trivToE_trivFromE (I := I) α hb_base]
  have hY :
      trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) =
        chartESectionRepr (I := I) α
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b := rfl
  rw [hY]
  exact christoffelCorrection_eq_christoffelCorrectionCLM
    (I := I) g α (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) hb_base w

end ParallelChartBasis

section SlotSubst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [CompactSpace M]

private local instance slotSubst_complete_E : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] in
private lemma chartLeviCivitaParallelCLM_chartBasisVec_matrixEntry_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (i_out j_in : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((trivializationAt (E →L[ℝ] E)
            (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
            ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j_in))) i_out)
      ((chartAt H α).source) := by
  classical
  have hΦ_smooth :
      ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun b : M =>
          (trivializationAt (E →L[ℝ] E)
            (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
            ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2)
        ((chartAt H α).source) :=
    chartLeviCivitaParallelCLM_chartBasisVec_trivImage_contMDiffOn_chartSource
      (I := I) (M := M) g α j
  have hbasis_smooth : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun (_ : M) => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j_in)
      ((chartAt H α).source) := contMDiffOn_const
  have hΦv_smooth : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun b : M =>
        ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j_in))
      ((chartAt H α).source) :=
    hΦ_smooth.clm_apply hbasis_smooth
  have hcoord_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun v : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v) i_out) := by
    have h1 : Continuous fun v : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v) i_out :=
      ((Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) i_out).comp
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.toLinearMap).continuous_of_finiteDimensional
    let L : E →L[ℝ] ℝ :=
      ((Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) i_out).comp
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.toLinearMap).toContinuousLinearMap
    exact L.contMDiff
  have hfinal : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((trivializationAt (E →L[ℝ] E)
            (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
            ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j_in))) i_out)
      ((chartAt H α).source) :=
    hcoord_smooth.comp_contMDiffOn hΦv_smooth
  exact hfinal

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] [CompactSpace M] in
private lemma chartJ_chartJinv_on_chartSource
    (α : M) {b : M} (hb : b ∈ (chartAt H α).source) (v : E) :
    chartTrivializationLinearMap (I := I) (M := M) α b
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b v) = v := by
  classical
  have hbase : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  exact chartJ_chartJinv (I := I) (M := M) α hbase v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] [CompactSpace M] in
private lemma chartJinv_chartJ_self_on_chartSource
    (α : M) {b : M} (hb : b ∈ (chartAt H α).source) (v : E) :
    chartTrivializationLinearMapSymm (I := I) (M := M) α b
        (chartTrivializationLinearMap (I := I) (M := M) α b v) = v := by
  classical
  have hbase : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  exact chartJinv_chartJ (I := I) (M := M) α hbase v

omit [NeZero (Module.finrank ℝ E)] in
private lemma eval0SCLE_symm_pi_single_at_basis_tuple
    (r : ℕ) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (φ : Fin r → Fin (Module.finrank ℝ E)) :
    ((eval0SCLE (E := E) r).symm
        (Pi.single Idx (1 : ℝ)))
        (fun k : Fin r => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (φ k)) =
      Pi.single (M := fun _ => ℝ) Idx (1 : ℝ) φ := by
  classical
  have h := (eval0SCLE (E := E) r).apply_symm_apply
    (Pi.single Idx (1 : ℝ))
  have h' := congr_fun h φ
  simpa [eval0SCLE_apply] using h'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    [CompactSpace M] in
private lemma slotSubst_trivProj_entry_closedForm
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M) (k : Fin r)
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source)
    (Idx Jdx : Fin r → Fin (Module.finrank ℝ E)) :
    evalAtBasisCLETensorRSModel (E := E) r r
      ((trivializationAt (TensorRSModel r r ℝ E)
        (fun y : M => TensorRSSpace r r I y) α).continuousLinearMapAt ℝ b
        ((tensorSlotSubstCLM (I := I) r b
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b X))) : TensorRSSpace r r I b))
      (Idx, Jdx) =
      (if ∀ i : Fin r, i ≠ k → Idx i = Jdx i then
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (((trivializationAt (E →L[ℝ] E)
            (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
            ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k)))) (Idx k))
      else 0) := by
  classical
  have hbridge := triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
    (I := I) (M := M) r r α (b := b) hb
    (T := ((tensorSlotSubstCLM (I := I) r b
        (tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α b X))) : TensorRSSpace r r I b))
  rw [hbridge]
  rw [evalAtBasisCLE_TensorRSModel_apply]
  rw [chartRSTwistInv_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hslot_apply :
      ∀ (m : Fin r → TangentSpace I b),
        Tensor0SSpace.eval
          ((tensorSlotSubstCLM (I := I) r b
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b X)))
            (Tensor0SSpace.ofModel (I := I)
              (((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ))).compContinuousLinearMap
                (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))) m =
        Tensor0SSpace.eval
          (Tensor0SSpace.ofModel (I := I)
            (((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ))).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))
          (fun i =>
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b X) i) (m i)) := by
    intro m
    exact tensorSlotSubstCLM_apply (I := I) r b
      (tangentSlotCLM (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b X))
      _ m
  change Tensor0SSpace.eval
      ((tensorSlotSubstCLM (I := I) r b
          (tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b X)))
        (Tensor0SSpace.ofModel (I := I)
          (((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ))).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun i : Fin r =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)))) = _
  rw [hslot_apply]
  change (((eval0SCLE (E := E) r).symm
      (Pi.single Idx (1 : ℝ))).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
    (fun i : Fin r =>
      tangentSpaceModelContinuousLinearEquiv (I := I) b
        ((tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α b X) i)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)))))) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  set Ri : Fin r → E :=
    (fun i : Fin r =>
      chartTrivializationLinearMap (I := I) (M := M) α b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          ((tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b X) i)
            ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
              (chartTrivializationLinearMapSymm (I := I) (M := M) α b
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)))))))
    with hRi_def
  change ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ))) Ri = _
  by_cases hagree : ∀ i : Fin r, i ≠ k → Idx i = Jdx i
  · rw [ite_eq_left hagree]
    have hRi_other : ∀ i, i ≠ k →
        Ri i = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Idx i) := by
      intro i hi
      have hother := tangentSlotCLM_other (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b X) (i := i) hi
      simp only [Ri, hother, ContinuousLinearMap.id_apply]
      rw [(tangentSpaceModelContinuousLinearEquiv (I := I) b).apply_symm_apply]
      rw [chartJ_chartJinv_on_chartSource (I := I) (M := M) α hb]
      rw [hagree i hi]
    have hRi_at_k :
        Ri k = ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k)) := by
      have hself := tangentSlotCLM_self (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b X)
      simp only [Ri, hself]
      rfl
    set M_mat : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
      fun a c => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c))) a
      with hM_mat_def
    have hRi_k_decomp :
        Ri k = ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a := by
      rw [hRi_at_k]
      simp only [hM_mat_def]
      exact ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr
        ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k)))).symm
    have hsigma_eq :
        ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ))) Ri =
        ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                      else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Idx i)) := by
      have hupdate :
          Ri = Function.update Ri k (Ri k) := by
        funext i; simp
      have hRi_update : Ri = Function.update Ri k
          (∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a) := by
        rw [← hRi_k_decomp]
        funext i; by_cases hi : i = k
        · subst hi; simp
        · simp [hi]
      rw [hRi_update]
      have hsum := ((eval0SCLE (E := E) r).symm
        (Pi.single Idx (1 : ℝ))).toMultilinearMap.map_update_sum
        (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) (i := k)
        (g := fun a : Fin (Module.finrank ℝ E) => M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)
        (m := Ri)
      have hsum' :
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (Function.update Ri k
              (∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) =
          ∑ a : Fin (Module.finrank ℝ E),
            ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
              (Function.update Ri k (M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) := hsum
      rw [hsum']
      refine Finset.sum_congr rfl ?_
      intro a _
      have hsmul := ((eval0SCLE (E := E) r).symm
        (Pi.single Idx (1 : ℝ))).toMultilinearMap.map_update_smul
          (m := Ri) (i := k) (c := M_mat a (Jdx k)) (x := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)
      have hsmul' :
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (Function.update Ri k (M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) =
          M_mat a (Jdx k) •
            ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
              (Function.update Ri k ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) := hsmul
      rw [hsmul']
      have hupd_eq :
          Function.update Ri k ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a) =
            fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                     else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Idx i) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi, hRi_other i hi]
      rw [hupd_eq]
      rw [smul_eq_mul]
    rw [hsigma_eq]
    have hphi_form :
        ∀ a : Fin (Module.finrank ℝ E),
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                      else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Idx i)) =
            Pi.single (M := fun _ => ℝ) Idx (1 : ℝ)
              (fun i => if i = k then a else Idx i) := by
      intro a
      have hfeq :
          (fun i : Fin r => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                            else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Idx i)) =
          (fun i : Fin r => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
            ((fun i' => if i' = k then a else Idx i') i)) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi]
      rw [hfeq]
      have := eval0SCLE_symm_pi_single_at_basis_tuple (E := E) r Idx
        (fun i' => if i' = k then a else Idx i')
      change (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from
        (eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
        (fun k_0 : Fin r => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (
          (fun i' => if i' = k then a else Idx i') k_0)) = _
      exact this
    have hsum_simp :
        ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                      else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Idx i)) =
        ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          Pi.single (M := fun _ => ℝ) Idx (1 : ℝ)
            (fun i => if i = k then a else Idx i) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [hphi_form a]
    rw [hsum_simp]
    have hpi_simp :
        ∀ a : Fin (Module.finrank ℝ E),
          Pi.single (M := fun _ => ℝ) Idx (1 : ℝ)
            (fun i => if i = k then a else Idx i) =
          (if Idx k = a then (1 : ℝ) else 0) := by
      intro a
      classical
      by_cases ha : Idx k = a
      · have hidx_eq : Idx = (fun i : Fin r => if i = k then a else Idx i) := by
          funext i
          by_cases hi : i = k
          · subst hi; simp [ha]
          · simp [hi]
        rw [← hidx_eq]
        rw [Pi.single_eq_same]
        simp [ha]
      · have hne : (fun i : Fin r => if i = k then a else Idx i) ≠ Idx := by
          intro heq
          have hk := congr_fun heq k
          simp at hk
          exact ha hk.symm
        rw [Pi.single_eq_of_ne hne]
        simp [ha]
    have hsum_simp2 :
        ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          Pi.single (M := fun _ => ℝ) Idx (1 : ℝ)
            (fun i => if i = k then a else Idx i) =
        ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          (if Idx k = a then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [hpi_simp a]
    rw [hsum_simp2]
    have hcollapse :
        (∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
            (if Idx k = a then (1 : ℝ) else 0)) =
          M_mat (Idx k) (Jdx k) := by
      rw [Finset.sum_eq_single (Idx k)]
      · simp
      · intro a _ ha
        have : Idx k ≠ a := fun h => ha h.symm
        simp [this]
      · intro hne
        exfalso; exact hne (Finset.mem_univ _)
    rw [hcollapse]
  · rw [ite_eq_right hagree]
    have hagree' : ∃ i : Fin r, i ≠ k ∧ Idx i ≠ Jdx i := by
      classical
      by_contra hall
      apply hagree
      intro i hi
      by_contra hne
      exact hall ⟨i, hi, hne⟩
    obtain ⟨i₀, hi₀_ne_k, hi₀_disagree⟩ := hagree'
    have hRi_other : ∀ i, i ≠ k →
        Ri i = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i) := by
      intro i hi
      have hother := tangentSlotCLM_other (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b X) (i := i) hi
      simp only [Ri, hother, ContinuousLinearMap.id_apply]
      rw [(tangentSpaceModelContinuousLinearEquiv (I := I) b).apply_symm_apply]
      rw [chartJ_chartJinv_on_chartSource (I := I) (M := M) α hb]
    set M_mat : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
      fun a c => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) c))) a
      with hM_mat_def
    have hRi_at_k :
        Ri k = ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k)) := by
      have hself := tangentSlotCLM_self (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b X)
      simp only [Ri, hself]
      rfl
    have hRi_k_decomp :
        Ri k = ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a := by
      rw [hRi_at_k]
      simp only [hM_mat_def]
      exact ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr
        ((trivializationAt (E →L[ℝ] E)
          (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
          ⟨b, chartLeviCivitaParallelCLM (I := I) g α b X⟩).2
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k)))).symm
    have hRi_update : Ri = Function.update Ri k
        (∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a) := by
      rw [← hRi_k_decomp]
      funext i; by_cases hi : i = k
      · subst hi; simp
      · simp [hi]
    have hsigma_eq :
        ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ))) Ri =
        ∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                      else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)) := by
      rw [hRi_update]
      have hsum := ((eval0SCLE (E := E) r).symm
        (Pi.single Idx (1 : ℝ))).toMultilinearMap.map_update_sum
        (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) (i := k)
        (g := fun a : Fin (Module.finrank ℝ E) => M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)
        (m := Ri)
      have hsum' :
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (Function.update Ri k
              (∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) =
          ∑ a : Fin (Module.finrank ℝ E),
            ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
              (Function.update Ri k (M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) := hsum
      rw [hsum']
      refine Finset.sum_congr rfl ?_
      intro a _
      have hsmul := ((eval0SCLE (E := E) r).symm
        (Pi.single Idx (1 : ℝ))).toMultilinearMap.map_update_smul
          (m := Ri) (i := k) (c := M_mat a (Jdx k)) (x := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)
      have hsmul' :
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (Function.update Ri k (M_mat a (Jdx k) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) =
          M_mat a (Jdx k) •
            ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
              (Function.update Ri k ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a)) := hsmul
      rw [hsmul']
      have hupd_eq :
          Function.update Ri k ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a) =
            fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                     else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi, hRi_other i hi]
      rw [hupd_eq]
      rw [smul_eq_mul]
    rw [hsigma_eq]
    have hphi_zero :
        ∀ a : Fin (Module.finrank ℝ E),
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                      else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)) = 0 := by
      intro a
      have hfeq :
          (fun i : Fin r => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                            else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)) =
          (fun i : Fin r => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
            ((fun i' => if i' = k then a else Jdx i') i)) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [hi]
      rw [hfeq]
      have hwell := eval0SCLE_symm_pi_single_at_basis_tuple (E := E) r Idx
        (fun i' => if i' = k then a else Jdx i')
      change (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from
        (eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
        (fun k_0 : Fin r => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (
          (fun i' => if i' = k then a else Jdx i') k_0)) = 0
      rw [hwell]
      have hne : (fun i : Fin r => if i = k then a else Jdx i) ≠ Idx := by
        intro heq
        have hi₀_val := congr_fun heq i₀
        simp [hi₀_ne_k] at hi₀_val
        exact hi₀_disagree hi₀_val.symm
      rw [Pi.single_eq_of_ne hne]
    rw [show (∑ a : Fin (Module.finrank ℝ E), M_mat a (Jdx k) *
          ((eval0SCLE (E := E) r).symm (Pi.single Idx (1 : ℝ)))
            (fun i => if i = k then (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) a
                      else (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i))) = 0 from ?_]
    rw [Finset.sum_eq_zero]
    intro a _
    rw [hphi_zero a]
    simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] in
theorem tensorSlotSubstCLM_chartLeviCivita_chartBasisVec_trivImage_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (j : Fin (Module.finrank ℝ E)) (k : Fin r) :
    ContMDiffOn I 𝓘(ℝ, TensorRSModel r r ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r r ℝ E)
          (fun y : M => TensorRSSpace r r I y) α
          ⟨b, ((tensorSlotSubstCLM (I := I) r b
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)))) : TensorRSSpace r r I b)⟩).2)
      ((chartAt H α).source) := by
  classical
  change ContMDiffOn I
    𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) ∞
    (fun b : M =>
      (trivializationAt (TensorRSModel r r ℝ E)
        (fun y : M => TensorRSSpace r r I y) α
        ⟨b, TensorRSSpace.ofCLM (𝕜 := ℝ) (I := I)
          (tensorSlotSubstCLM (I := I) r b
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))⟩).2)
    ((chartAt H α).source)
  rw [contMDiffOn_into_tensorRSModel_of_eval_basis (E := E) (r := r) (s := r) (I := I)]
  intro Idx Jdx
  have hentry_eq :
      ∀ b ∈ (chartAt H α).source,
        evalAtBasisCLETensorRSModel (E := E) r r
          ((trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α
            ⟨b, TensorRSSpace.ofCLM (𝕜 := ℝ) (I := I)
              (tensorSlotSubstCLM (I := I) r b
                (tangentSlotCLM (I := I) r k
                  (chartLeviCivitaParallelCLM (I := I) g α b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))⟩).2)
          (Idx, Jdx) =
        (if ∀ i : Fin r, i ≠ k → Idx i = Jdx i then
          (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (((trivializationAt (E →L[ℝ] E)
              (fun b' : M => TangentSpace I b' →L[ℝ] TangentSpace I b') α
              ⟨b, chartLeviCivitaParallelCLM (I := I) g α b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)⟩).2)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k)))) (Idx k))
        else 0) := by
    intro b hb
    have hbaseHom : b ∈ (trivializationAt (TensorRSModel r r ℝ E)
        (fun y : M => TensorRSSpace r r I y) α).baseSet := by
      change b ∈ (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
        (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).baseSet
      refine ⟨?_, ?_⟩
      · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
        exact hb
      · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
        exact hb
    have hkey := slotSubst_trivProj_entry_closedForm
      (I := I) (M := M) g r α k
      (X := (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j)) (b := b) hb Idx Jdx
    have hbridge_clmat :
        ∀ T : TensorRSSpace r r I b,
          (trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α).continuousLinearMapAt ℝ b T =
          ((trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α) ⟨b, T⟩).2 := by
      intro T
      have hclmat :
          (trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α).continuousLinearMapAt ℝ b T =
          (trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α).linearMapAt ℝ b T := rfl
      rw [hclmat]
      have hcoe := (trivializationAt (TensorRSModel r r ℝ E)
          (fun y : M => TensorRSSpace r r I y) α).coe_linearMapAt_of_mem
        (R := ℝ) (b := b) hbaseHom
      exact congrFun hcoe T
    rw [hbridge_clmat] at hkey
    exact hkey
  refine ContMDiffOn.congr ?_ hentry_eq
  by_cases hagree : ∀ i : Fin r, i ≠ k → Idx i = Jdx i
  · have hagree_smooth :=
      chartLeviCivitaParallelCLM_chartBasisVec_matrixEntry_contMDiffOn_chartSource
        (I := I) (M := M) g α j (Idx k) (Jdx k)
    refine hagree_smooth.congr ?_
    intro b _
    rw [ite_eq_left hagree]
  · have hzero_smooth : ContMDiffOn I 𝓘(ℝ) ∞ (fun (_ : M) => (0 : ℝ))
        ((chartAt H α).source) := contMDiffOn_const
    refine hzero_smooth.congr ?_
    intro b _
    rw [ite_eq_right hagree]

end SlotSubst

section SlotCorrection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [CompactSpace M]

private local instance slotCorrection_complete_E : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    [CompactSpace M] in
private lemma triv_compInput_eq_trivT_compL_trivS
    (r s : ℕ) (α : M) {b : M} (hb : b ∈ (chartAt H α).source)
    (Tb : TensorRSSpace r s I b) (Sb : TensorRSSpace r r I b) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α
        ⟨b, ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
              (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb)
            : TensorRSSpace r s I b)⟩).2 =
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, Tb⟩).2).comp
        ((trivializationAt (TensorRSModel r r ℝ E)
          (fun y : M => TensorRSSpace r r I y) α
          ⟨b, Sb⟩).2) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  have hbase_rs : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    change b ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
      (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet
    refine ⟨?_, ?_⟩
    · exact hb_base
    · exact hb_base
  have hbase_rr : b ∈ (trivializationAt (TensorRSModel r r ℝ E)
      (fun y : M => TensorRSSpace r r I y) α).baseSet := by
    change b ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
      (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet
    exact ⟨hb_base, hb_base⟩
  have hLHS_coe :
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
                (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb)
              : TensorRSSpace r s I b)⟩).2 =
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
                (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb)
              : TensorRSSpace r s I b)) := by
    have hcoeRS := (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hbase_rs
    have h1 :
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              (((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
                  (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb)
                : TensorRSSpace r s I b)) =
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ b
              (((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
                  (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb)
                : TensorRSSpace r s I b)) := rfl
    rw [h1]
    exact (congrFun hcoeRS _).symm
  have hT_coe :
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α ⟨b, Tb⟩).2 =
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b Tb := by
    have hcoeRS := (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hbase_rs
    have h1 :
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b Tb =
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ b Tb := rfl
    rw [h1]
    exact (congrFun hcoeRS _).symm
  have hS_coe :
      (trivializationAt (TensorRSModel r r ℝ E)
          (fun y : M => TensorRSSpace r r I y) α ⟨b, Sb⟩).2 =
        (trivializationAt (TensorRSModel r r ℝ E)
          (fun y : M => TensorRSSpace r r I y) α).continuousLinearMapAt ℝ b Sb := by
    have hcoeRR := (trivializationAt (TensorRSModel r r ℝ E)
        (fun y : M => TensorRSSpace r r I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hbase_rr
    have h1 :
        (trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α).continuousLinearMapAt ℝ b Sb =
        (trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α).linearMapAt ℝ b Sb := rfl
    rw [h1]
    exact (congrFun hcoeRR _).symm
  rw [hLHS_coe, hT_coe, hS_coe]
  have hbridge_LHS :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
      (I := I) (M := M) r s α (b := b) hb
      (T := (((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
              (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb)
            : TensorRSSpace r s I b)))
  have hbridge_T :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
      (I := I) (M := M) r s α (b := b) hb (T := Tb)
  have hbridge_S :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
      (I := I) (M := M) r r α (b := b) hb (T := Sb)
  rw [hbridge_LHS, hbridge_T, hbridge_S]
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwistInv_apply]
  rw [ContinuousLinearMap.comp_apply, chartRSTwistInv_apply, chartRSTwistInv_apply]
  refine ContinuousMultilinearMap.ext ?_
  intro w
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hinner_round_trip :
      ((((TensorRSSpace.toModel Sb)
            (α'.compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
          ).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b)
        ).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)) =
        (TensorRSSpace.toModel Sb)
          (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)) := by
    refine ContinuousMultilinearMap.ext ?_
    intro u
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext kk
    exact chartJinv_chartJ (I := I) (M := M) α hb_base (u kk)
  change (((TensorRSSpace.toModel
      (((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb) :
          TensorRSSpace r s I b)))
        (α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
      ).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)) w =
    (((TensorRSSpace.toModel Tb)
        ((((TensorRSSpace.toModel Sb)
            (α'.compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
          ).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b)
        ).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
      ).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)) w
  rw [hinner_round_trip]
  have hcomp :
      (TensorRSSpace.toModel
        (((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb).comp
          (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from Sb) :
            TensorRSSpace r s I b)))
          (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)) =
        (TensorRSSpace.toModel Tb)
          ((TensorRSSpace.toModel Sb)
            (α'.compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))) := by
    rw [← Tensor0SSpace.toModel_ofModel (I := I) (x := b)
      (α'.compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))]
    simp only [TensorRSSpace.toModel_apply_toModel, ContinuousLinearMap.comp_apply]
  rw [hcomp]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    [CompactSpace M] in
private lemma triv_compOutput_eq_trivS_compL_trivT
    (r s : ℕ) (α : M) {b : M} (hb : b ∈ (chartAt H α).source)
    (Tb : TensorRSSpace r s I b) (Sb : TensorRSSpace s s I b) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α
        ⟨b, ((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
              (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb)
            : TensorRSSpace r s I b)⟩).2 =
      ((trivializationAt (TensorRSModel s s ℝ E)
          (fun y : M => TensorRSSpace s s I y) α
          ⟨b, Sb⟩).2).comp
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, Tb⟩).2) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  have hbase_rs : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    change b ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
      (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet
    exact ⟨hb_base, hb_base⟩
  have hbase_ss : b ∈ (trivializationAt (TensorRSModel s s ℝ E)
      (fun y : M => TensorRSSpace s s I y) α).baseSet := by
    change b ∈ (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet ∩
      (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet
    exact ⟨hb_base, hb_base⟩
  have hLHS_coe :
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, ((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
                (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb)
              : TensorRSSpace r s I b)⟩).2 =
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
                (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb)
              : TensorRSSpace r s I b)) := by
    have hcoeRS := (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hbase_rs
    have h1 :
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              (((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
                  (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb)
                : TensorRSSpace r s I b)) =
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ b
              (((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
                  (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb)
                : TensorRSSpace r s I b)) := rfl
    rw [h1]
    exact (congrFun hcoeRS _).symm
  have hT_coe :
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α ⟨b, Tb⟩).2 =
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b Tb := by
    have hcoeRS := (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hbase_rs
    have h1 :
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b Tb =
        (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).linearMapAt ℝ b Tb := rfl
    rw [h1]
    exact (congrFun hcoeRS _).symm
  have hS_coe :
      (trivializationAt (TensorRSModel s s ℝ E)
          (fun y : M => TensorRSSpace s s I y) α ⟨b, Sb⟩).2 =
        (trivializationAt (TensorRSModel s s ℝ E)
          (fun y : M => TensorRSSpace s s I y) α).continuousLinearMapAt ℝ b Sb := by
    have hcoeRR := (trivializationAt (TensorRSModel s s ℝ E)
        (fun y : M => TensorRSSpace s s I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hbase_ss
    have h1 :
        (trivializationAt (TensorRSModel s s ℝ E)
            (fun y : M => TensorRSSpace s s I y) α).continuousLinearMapAt ℝ b Sb =
        (trivializationAt (TensorRSModel s s ℝ E)
            (fun y : M => TensorRSSpace s s I y) α).linearMapAt ℝ b Sb := rfl
    rw [h1]
    exact (congrFun hcoeRR _).symm
  rw [hLHS_coe, hT_coe, hS_coe]
  have hbridge_LHS :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
      (I := I) (M := M) r s α (b := b) hb
      (T := (((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
              (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb)
            : TensorRSSpace r s I b)))
  have hbridge_T :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
      (I := I) (M := M) r s α (b := b) hb (T := Tb)
  have hbridge_S :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel
      (I := I) (M := M) s s α (b := b) hb (T := Sb)
  rw [hbridge_LHS, hbridge_T, hbridge_S]
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwistInv_apply]
  rw [ContinuousLinearMap.comp_apply, chartRSTwistInv_apply, chartRSTwistInv_apply]
  refine ContinuousMultilinearMap.ext ?_
  intro w
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hround :
      ((((TensorRSSpace.toModel Tb)
            (α'.compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
          ).compContinuousLinearMap
            (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)
        ).compContinuousLinearMap
            (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)) =
        (TensorRSSpace.toModel Tb)
          (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)) := by
    refine ContinuousMultilinearMap.ext ?_
    intro u
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext kk
    exact chartJinv_chartJ (I := I) (M := M) α hb_base (u kk)
  change (((TensorRSSpace.toModel
      (((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb) :
          TensorRSSpace r s I b)))
        (α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
      ).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)) w =
    (((TensorRSSpace.toModel Sb)
        ((((TensorRSSpace.toModel Tb)
            (α'.compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
          ).compContinuousLinearMap
            (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)
        ).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b))
      ).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)) w
  rw [hround]
  have hcomp :
      (TensorRSSpace.toModel
        (((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from Sb).comp
          (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from Tb) :
            TensorRSSpace r s I b)))
          (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)) =
        (TensorRSSpace.toModel Sb)
          ((TensorRSSpace.toModel Tb)
            (α'.compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))) := by
    rw [← Tensor0SSpace.toModel_ofModel (I := I) (x := b)
      (α'.compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))]
    simp only [TensorRSSpace.toModel_apply_toModel, ContinuousLinearMap.comp_apply]
  rw [hcomp]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] in
theorem chartTensorRSInputSlotCorrection_chartBasisVec_trivImage_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b : M, TensorRSSpace r s I b)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun y : M => TensorRSSpace r s I y) b (T b)))
    (j : Fin (Module.finrank ℝ E)) (k : Fin r) :
    ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => T b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k⟩).2)
      ((chartAt H α).source) := by
  classical
  have hbase_rs : (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet = (chartAt H α).source := by
    change (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
        (trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).baseSet = _
    have h_r : (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet =
          (trivializationAt E (TangentSpace I) α).baseSet := rfl
    have h_s : (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet =
          (trivializationAt E (TangentSpace I) α).baseSet := rfl
    rw [h_r, h_s, Set.inter_self]
    exact DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
  have hT_proj : ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, T b⟩).2)
      ((chartAt H α).source) := by
    have hsmooth_total :
        ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
          (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun y : M => TensorRSSpace r s I y) x (T x)) := hT
    have hrewrite := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (e := trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α)).mp hsmooth_total.contMDiffOn
    rw [hbase_rs] at hrewrite
    exact hrewrite
  have hSubst_proj : ContMDiffOn I 𝓘(ℝ, TensorRSModel r r ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r r ℝ E)
          (fun y : M => TensorRSSpace r r I y) α
          ⟨b, ((tensorSlotSubstCLM (I := I) r b
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
              : TensorRSSpace r r I b)⟩).2)
      ((chartAt H α).source) :=
    tensorSlotSubstCLM_chartLeviCivita_chartBasisVec_trivImage_contMDiffOn_chartSource
      (I := I) (M := M) g r α j k
  have hbridge : ∀ b ∈ (chartAt H α).source,
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => T b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k⟩).2 =
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α
            ⟨b, T b⟩).2).comp
          ((trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α
            ⟨b, ((tensorSlotSubstCLM (I := I) r b
                (tangentSlotCLM (I := I) r k
                  (chartLeviCivitaParallelCLM (I := I) g α b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
                : TensorRSSpace r r I b)⟩).2) := by
    intro b hb
    have hunfold :
        chartTensorRSInputSlotCorrection (I := I) r s g α
          (fun b' => T b')
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b k =
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b).comp
          (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace r I b from
            ((tensorSlotSubstCLM (I := I) r b
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
              : TensorRSSpace r r I b))
          : TensorRSSpace r s I b) := by
      unfold chartTensorRSInputSlotCorrection
      rfl
    rw [hunfold]
    exact triv_compInput_eq_trivT_compL_trivS
      (I := I) (M := M) r s α (b := b) hb (Tb := T b)
      (Sb := ((tensorSlotSubstCLM (I := I) r b
        (tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
        : TensorRSSpace r r I b))
  have hcomp : ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α
            ⟨b, T b⟩).2).comp
          ((trivializationAt (TensorRSModel r r ℝ E)
            (fun y : M => TensorRSSpace r r I y) α
            ⟨b, ((tensorSlotSubstCLM (I := I) r b
                (tangentSlotCLM (I := I) r k
                  (chartLeviCivitaParallelCLM (I := I) g α b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
                : TensorRSSpace r r I b)⟩).2))
      ((chartAt H α).source) := hT_proj.clm_comp hSubst_proj
  refine hcomp.congr ?_
  intro b hb
  exact hbridge b hb

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] in
theorem chartTensorRSOutputSlotCorrection_chartBasisVec_trivImage_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b : M, TensorRSSpace r s I b)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun y : M => TensorRSSpace r s I y) b (T b)))
    (j : Fin (Module.finrank ℝ E)) (l : Fin s) :
    ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l⟩).2)
      ((chartAt H α).source) := by
  classical
  have hbase_rs : (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet = (chartAt H α).source := by
    change (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
        (trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).baseSet = _
    have h_r : (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet =
          (trivializationAt E (TangentSpace I) α).baseSet := rfl
    have h_s : (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet =
          (trivializationAt E (TangentSpace I) α).baseSet := rfl
    rw [h_r, h_s, Set.inter_self]
    exact DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source α
  have hT_proj : ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, T b⟩).2)
      ((chartAt H α).source) := by
    have hsmooth_total :
        ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
          (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
            (E := fun y : M => TensorRSSpace r s I y) x (T x)) := hT
    have hrewrite := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (e := trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α)).mp hsmooth_total.contMDiffOn
    rw [hbase_rs] at hrewrite
    exact hrewrite
  have hSubst_proj : ContMDiffOn I 𝓘(ℝ, TensorRSModel s s ℝ E) ∞
      (fun b : M =>
        (trivializationAt (TensorRSModel s s ℝ E)
          (fun y : M => TensorRSSpace s s I y) α
          ⟨b, ((tensorSlotSubstCLM (I := I) s b
              (tangentSlotCLM (I := I) s l
                (chartLeviCivitaParallelCLM (I := I) g α b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
              : TensorRSSpace s s I b)⟩).2)
      ((chartAt H α).source) :=
    tensorSlotSubstCLM_chartLeviCivita_chartBasisVec_trivImage_contMDiffOn_chartSource
      (I := I) (M := M) g s α j l
  have hbridge : ∀ b ∈ (chartAt H α).source,
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α
          ⟨b, chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l⟩).2 =
        ((trivializationAt (TensorRSModel s s ℝ E)
            (fun y : M => TensorRSSpace s s I y) α
            ⟨b, ((tensorSlotSubstCLM (I := I) s b
                (tangentSlotCLM (I := I) s l
                  (chartLeviCivitaParallelCLM (I := I) g α b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
                : TensorRSSpace s s I b)⟩).2).comp
          ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α
            ⟨b, T b⟩).2) := by
    intro b hb
    have hunfold :
        chartTensorRSOutputSlotCorrection (I := I) r s g α
          (fun b' => T b')
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b l =
        ((show Tensor0SSpace s I b →L[ℝ] Tensor0SSpace s I b from
            ((tensorSlotSubstCLM (I := I) s b
              (tangentSlotCLM (I := I) s l
                (chartLeviCivitaParallelCLM (I := I) g α b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
              : TensorRSSpace s s I b)).comp
          (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          : TensorRSSpace r s I b) := by
      unfold chartTensorRSOutputSlotCorrection
      rfl
    rw [hunfold]
    exact triv_compOutput_eq_trivS_compL_trivT
      (I := I) (M := M) r s α (b := b) hb (Tb := T b)
      (Sb := ((tensorSlotSubstCLM (I := I) s b
        (tangentSlotCLM (I := I) s l
          (chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
        : TensorRSSpace s s I b))
  have hcomp : ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E) ∞
      (fun b : M =>
        ((trivializationAt (TensorRSModel s s ℝ E)
            (fun y : M => TensorRSSpace s s I y) α
            ⟨b, ((tensorSlotSubstCLM (I := I) s b
                (tangentSlotCLM (I := I) s l
                  (chartLeviCivitaParallelCLM (I := I) g α b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j))))
                : TensorRSSpace s s I b)⟩).2).comp
          ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α
            ⟨b, T b⟩).2))
      ((chartAt H α).source) := hSubst_proj.clm_comp hT_proj
  refine hcomp.congr ?_
  intro b hb
  exact hbridge b hb

end SlotCorrection

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/Tensor/SlotChartSmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/ChartLeviCivitaParallelCLMOpNorm.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter Finset
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartLeviCivitaParallelCLM_opNorm_le_factors
    (g : SmoothRiemannianMetric I M) (α b : M)
    (X : Π b' : M, TangentSpace I b')
    (C_J C_Jinv C_χ : ℝ)
    (hCJ : ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤ C_J) (_hCJ_nn : 0 ≤ C_J)
    (hCJinv : ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ≤ C_Jinv)
      (hCJinv_nn : 0 ≤ C_Jinv)
    (hCχ : ∀ Y : E, ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * ‖Y‖)
    (hCχ_nn : 0 ≤ C_χ) :
    ‖chartLeviCivitaParallelCLM (I := I) g α b X‖ ≤
      C_Jinv * C_χ * C_J * ‖X b‖ := by
  classical
  unfold chartLeviCivitaParallelCLM
  set Y : E := trivToE (I := I) α b (X b) with hY_def
  have h_comp_le :
      ‖(trivFromE (I := I) α b).comp
          (christoffelCorrection (I := I) g α b Y)‖ ≤
        ‖trivFromE (I := I) α b‖ *
          ‖christoffelCorrection (I := I) g α b Y‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h_trivFromE_norm :
      ‖trivFromE (I := I) α b‖ = ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ := rfl
  have h_trivFromE_le : ‖trivFromE (I := I) α b‖ ≤ C_Jinv := by
    rw [h_trivFromE_norm]; exact hCJinv
  have h_trivFromE_nn : 0 ≤ ‖trivFromE (I := I) α b‖ := norm_nonneg _
  have h_Y_le_triv :
      ‖Y‖ ≤ ‖trivToE (I := I) α b‖ * ‖X b‖ := by
    rw [hY_def]
    exact (trivToE (I := I) α b).le_opNorm (X b)
  have h_triv_J : ‖trivToE (I := I) α b‖ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ :=
    rfl
  have h_Xb_nn : 0 ≤ ‖X b‖ := norm_nonneg _
  have h_Y_le : ‖Y‖ ≤ C_J * ‖X b‖ := by
    refine h_Y_le_triv.trans ?_
    rw [h_triv_J]
    exact mul_le_mul_of_nonneg_right hCJ h_Xb_nn
  have h_χ_Y : ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * ‖Y‖ := hCχ Y
  have h_Y_nn : 0 ≤ ‖Y‖ := norm_nonneg _
  have h_χ_le : ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * (C_J * ‖X b‖) :=
    h_χ_Y.trans (mul_le_mul_of_nonneg_left h_Y_le hCχ_nn)
  have h_χ_nn : 0 ≤ ‖christoffelCorrection (I := I) g α b Y‖ := norm_nonneg _
  have h_step1 :
      ‖trivFromE (I := I) α b‖ *
          ‖christoffelCorrection (I := I) g α b Y‖ ≤
        C_Jinv * ‖christoffelCorrection (I := I) g α b Y‖ :=
    mul_le_mul_of_nonneg_right h_trivFromE_le h_χ_nn
  have h_step2 :
      C_Jinv * ‖christoffelCorrection (I := I) g α b Y‖ ≤
        C_Jinv * (C_χ * (C_J * ‖X b‖)) :=
    mul_le_mul_of_nonneg_left h_χ_le hCJinv_nn
  have h_rearrange :
      C_Jinv * (C_χ * (C_J * ‖X b‖)) = C_Jinv * C_χ * C_J * ‖X b‖ := by ring
  linarith

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/ChartLeviCivitaParallelCLMOpNorm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovariantDerivativeBounds/SlotCorrection/ChartComponentFormula.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSInputSlotCorrection_chartComp_formula
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (k : Fin r)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun i : Fin r =>
                (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                  (tangentLinearMapToModel
                    (tangentSlotCLM (I := I) r k
                      (chartLeviCivitaParallelCLM (I := I) g α b B) i))))))
        (fun j : Fin s =>
          chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j))) := by
  classical
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)]
  rw [tensorChartComponentProjection_apply]
  rw [chartRSTwistInv_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
      (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j)))) = _
  rw [chartTensorRSInputSlotCorrection_apply (I := I) r s g α T B b k
    (Tensor0SSpace.ofModel
      ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))
    (fun j : Fin s =>
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j))))]
  have hsubst :
      tensorSlotSubstCLM (I := I) r b
          (tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B))
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))) =
        Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun i : Fin r =>
              (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                (tangentLinearMapToModel
                  (tangentSlotCLM (I := I) r k
                    (chartLeviCivitaParallelCLM (I := I) g α b B) i)))) := by
    apply Tensor0SSpace.toModel_injective
    refine ContinuousMultilinearMap.ext ?_
    intro v
    change Tensor0SSpace.eval
        (tensorSlotSubstCLM (I := I) r b
          (tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B))
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i)) =
      ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun i : Fin r =>
          (chartTrivializationLinearMap (I := I) (M := M) α b).comp
            (tangentLinearMapToModel
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b B) i)))) v
    rw [tensorSlotSubstCLM_apply (I := I) r b
      (tangentSlotCLM (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b B))
      (Tensor0SSpace.ofModel
        ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i))]
    change ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
        (tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α b B) i
            ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i)))) = _
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
  rw [hsubst, Tensor0SSpace.toModel_apply_model_vector]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSOutputSlotCorrection_chartComp_formula
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (l : Fin s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
              (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
        (fun j : Fin s =>
          tangentLinearMapToModel
            (tangentSlotCLM (I := I) s l
              (chartLeviCivitaParallelCLM (I := I) g α b B) j)
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j)))) := by
  classical
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)]
  rw [tensorChartComponentProjection_apply]
  rw [chartRSTwistInv_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
      (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l
        (Tensor0SSpace.ofModel
          ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j)))) = _
  rw [chartTensorRSOutputSlotCorrection_apply (I := I) r s g α T B b l]
  change Tensor0SSpace.eval
      (T b (Tensor0SSpace.ofModel
        ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))))
      (fun j => tangentSlotCLM (I := I) s l
        (chartLeviCivitaParallelCLM (I := I) g α b B) j
          ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j))))) = _
  rw [Tensor0SSpace.toModel_apply_model_vector]
  congr 1

end Elliptic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovariantDerivativeBounds/SlotCorrection/ChartComponentFormula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovariantDerivativeBounds/SlotCorrection/Kernel.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance slotChartKernelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup
      (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance slotChartKernelNormedSpace (r s : ℕ) :
    NormedSpace ℝ
      (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) :=
  ContinuousLinearMap.toNormedSpace

private local instance slotChartKernelEndNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup
      ((Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) →L[ℝ]
        (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance slotChartKernelEndNormedSpace (r s : ℕ) :
    NormedSpace ℝ
      ((Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) →L[ℝ]
        (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)) :=
  ContinuousLinearMap.toNormedSpace

def slotInputConjCLM (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M)
    (i : Fin r) : E →L[ℝ] E :=
  if i = k then
    (chartTrivializationLinearMap (I := I) (M := M) α b).comp
      ((tangentLinearMapToModel (I := I)
          (chartLeviCivitaParallelCLM (I := I) g α b B)).comp
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b))
  else
    ContinuousLinearMap.id ℝ E

def slotOutputConjCLM (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M)
    (j : Fin s) : E →L[ℝ] E :=
  if j = l then
    (chartTrivializationLinearMap (I := I) (M := M) α b).comp
      ((tangentLinearMapToModel (I := I)
          (chartLeviCivitaParallelCLM (I := I) g α b B)).comp
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b))
  else
    ContinuousLinearMap.id ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma slotInputConjCLM_self (g : SmoothRiemannianMetric I M) (r : ℕ)
    (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M) :
    slotInputConjCLM (I := I) g r α B k b k =
      (chartTrivializationLinearMap (I := I) (M := M) α b).comp
        ((tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b B)).comp
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b)) := by
  unfold slotInputConjCLM
  simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma slotInputConjCLM_other (g : SmoothRiemannianMetric I M) (r : ℕ)
    (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M)
    {i : Fin r} (h : i ≠ k) :
    slotInputConjCLM (I := I) g r α B k b i = ContinuousLinearMap.id ℝ E := by
  unfold slotInputConjCLM
  simp [h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma slotOutputConjCLM_self (g : SmoothRiemannianMetric I M) (s : ℕ)
    (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M) :
    slotOutputConjCLM (I := I) g s α B l b l =
      (chartTrivializationLinearMap (I := I) (M := M) α b).comp
        ((tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b B)).comp
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b)) := by
  unfold slotOutputConjCLM
  simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma slotOutputConjCLM_other (g : SmoothRiemannianMetric I M) (s : ℕ)
    (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M)
    {j : Fin s} (h : j ≠ l) :
    slotOutputConjCLM (I := I) g s α B l b j = ContinuousLinearMap.id ℝ E := by
  unfold slotOutputConjCLM
  simp [h]

def inputSlotPrecompCLM (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M) :
    Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel r ℝ E :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (E := fun _ : Fin r => E) (F := ℝ)
    (slotInputConjCLM (I := I) g r α B k b)

def outputSlotPostcompCLM (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M) :
    Tensor0SModel s ℝ E →L[ℝ] Tensor0SModel s ℝ E :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (E := fun _ : Fin s => E) (F := ℝ)
    (slotOutputConjCLM (I := I) g s α B l b)

def inputSlotChartKernel (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M) :
    (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) →L[ℝ]
      (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) :=
  (ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
      (Tensor0SModel r ℝ E) (Tensor0SModel s ℝ E)).flip
    (inputSlotPrecompCLM (I := I) g r α B k b)

def outputSlotChartKernel (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M) :
    (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) →L[ℝ]
      (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) :=
  (ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
      (Tensor0SModel s ℝ E) (Tensor0SModel s ℝ E))
    (outputSlotPostcompCLM (I := I) g s α B l b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma inputSlotChartKernel_apply (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M)
    (S : Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) :
    inputSlotChartKernel (I := I) g r s α B k b S =
      S.comp (inputSlotPrecompCLM (I := I) g r α B k b) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma outputSlotChartKernel_apply (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M)
    (S : Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) :
    outputSlotChartKernel (I := I) g r s α B l b S =
      (outputSlotPostcompCLM (I := I) g s α B l b).comp S := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma slotInputConjCLM_compCLM_compCLM_chartJ
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (k : Fin r)
    (α' : Tensor0SModel r ℝ E) :
    (α'.compContinuousLinearMap
        (slotInputConjCLM (I := I) g r α B k b)).compContinuousLinearMap
      (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b) =
    α'.compContinuousLinearMap
      (fun i : Fin r => (chartTrivializationLinearMap (I := I) (M := M) α b).comp
        (tangentLinearMapToModel (I := I)
          (tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B) i))) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  have hfamily :
      (fun i : Fin r => (slotInputConjCLM (I := I) g r α B k b i).comp
          (chartTrivializationLinearMap (I := I) (M := M) α b)) =
      (fun i : Fin r => (chartTrivializationLinearMap (I := I) (M := M) α b).comp
          (tangentLinearMapToModel (I := I)
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b B) i))) := by
    funext i
    by_cases hik : i = k
    · subst hik
      rw [slotInputConjCLM_self, tangentSlotCLM_self]
      refine ContinuousLinearMap.ext ?_
      intro x
      change chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b B)
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b
              (chartTrivializationLinearMap (I := I) (M := M) α b x))) =
        chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b B) x)
      rw [chartJinv_chartJ (I := I) (M := M) α hb_base]
    · rw [slotInputConjCLM_other (I := I) g r α B k b hik,
        tangentSlotCLM_other (I := I) r k _ hik]
      refine ContinuousLinearMap.ext ?_
      intro x
      change chartTrivializationLinearMap (I := I) (M := M) α b x =
        chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentLinearMapToModel (I := I)
            (ContinuousLinearMap.id ℝ (TangentSpace I b)) x)
      rfl
  refine ContinuousMultilinearMap.ext ?_
  intro v
  have h_lhs_eq :
      (((α'.compContinuousLinearMap
            (slotInputConjCLM (I := I) g r α B k b)).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)) v : ℝ) =
      α' (fun i : Fin r =>
        (slotInputConjCLM (I := I) g r α B k b i)
          (chartTrivializationLinearMap (I := I) (M := M) α b (v i))) := by
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [h_lhs_eq]
  have hfam_at_v : (fun i : Fin r =>
      (slotInputConjCLM (I := I) g r α B k b i)
        (chartTrivializationLinearMap (I := I) (M := M) α b (v i))) =
      (fun i : Fin r => (chartTrivializationLinearMap (I := I) (M := M) α b)
        (tangentLinearMapToModel (I := I)
          (tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B) i) (v i))) := by
    funext i
    have hi := congrFun hfamily i
    have h_at_v := congrArg (fun (T : E →L[ℝ] E) => T (v i)) hi
    simp only [ContinuousLinearMap.comp_apply] at h_at_v
    exact h_at_v
  rw [hfam_at_v]
  exact (ContinuousMultilinearMap.compContinuousLinearMap_apply _ _ _).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma slotOutputConjCLM_compose_chartJinv
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (l : Fin s)
    (m : Fin s → E) (j : Fin s) :
    chartTrivializationLinearMapSymm (I := I) (M := M) α b
        (slotOutputConjCLM (I := I) g s α B l b j (m j)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) b
        (tangentSlotCLM (I := I) s l
          (chartLeviCivitaParallelCLM (I := I) g α b B) j
          ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b (m j)))) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  by_cases hjl : j = l
  · subst hjl
    rw [slotOutputConjCLM_self, tangentSlotCLM_self]
    change chartTrivializationLinearMapSymm (I := I) (M := M) α b
        (chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b B)
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b (m j)))) = _
    rw [chartJinv_chartJ (I := I) (M := M) α hb_base]
    rfl
  · rw [slotOutputConjCLM_other (I := I) g s α B l b hjl,
      tangentSlotCLM_other (I := I) s l _ hjl]
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSInputSlotCorrection_chart_kernel_factorization
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (k : Fin r) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
      (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k) =
    (inputSlotChartKernel (I := I) g r s α B k b)
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (T b)) := by
  classical
  refine ContinuousLinearMap.ext ?_
  intro α'
  refine ContinuousMultilinearMap.ext ?_
  intro w
  have hLHS_bridge :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
      r s α hb (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)
  have hRHS_bridge :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
      r s α hb (T b)
  have hLHS_eval :
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (chartTensorRSInputSlotCorrection (I := I) r s g α T B b k)
        α' w : ℝ) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            (α'.compContinuousLinearMap
              (fun i : Fin r =>
                (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                  (tangentLinearMapToModel (I := I)
                    (tangentSlotCLM (I := I) r k
                      (chartLeviCivitaParallelCLM (I := I) g α b B) i))))))
        (fun j : Fin s =>
          (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b (w j))) := by
    rw [hLHS_bridge, chartRSTwistInv_apply]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h_apply := chartTensorRSInputSlotCorrection_apply (I := I) r s g α T B b k
      (Tensor0SSpace.ofModel
        (α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b (w j)))
    have hsubst :
        (tensorSlotSubstCLM (I := I) r b
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b B))
            (Tensor0SSpace.ofModel
              (α'.compContinuousLinearMap
                (fun _ : Fin r =>
                  chartTrivializationLinearMap (I := I) (M := M) α b)))) =
        Tensor0SSpace.ofModel
          (α'.compContinuousLinearMap
            (fun i : Fin r =>
              (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                (tangentLinearMapToModel (I := I)
                  (tangentSlotCLM (I := I) r k
                    (chartLeviCivitaParallelCLM (I := I) g α b B) i)))) := by
      apply Tensor0SSpace.toModel_injective
      refine ContinuousMultilinearMap.ext ?_
      intro v
      change Tensor0SSpace.toModel
          (tensorSlotSubstCLM (I := I) r b
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b B))
            (Tensor0SSpace.ofModel
              (α'.compContinuousLinearMap
                (fun _ : Fin r =>
                  chartTrivializationLinearMap (I := I) (M := M) α b)))) v =
        Tensor0SSpace.toModel
          (Tensor0SSpace.ofModel
            (α'.compContinuousLinearMap
              (fun i : Fin r =>
                (chartTrivializationLinearMap (I := I) (M := M) α b).comp
                  (tangentLinearMapToModel (I := I)
                    (tangentSlotCLM (I := I) r k
                      (chartLeviCivitaParallelCLM (I := I) g α b B) i))))) v
      rw [Tensor0SSpace.toModel_ofModel,
        Tensor0SSpace.toModel_apply_model_vector]
      change Tensor0SSpace.eval
          (tensorSlotSubstCLM (I := I) r b
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b B))
            (Tensor0SSpace.ofModel
              (α'.compContinuousLinearMap
                (fun _ : Fin r =>
                  chartTrivializationLinearMap (I := I) (M := M) α b))))
          (fun i : Fin r =>
            (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i)) = _
      rw [tensorSlotSubstCLM_apply (I := I) r b
          (tangentSlotCLM (I := I) r k
            (chartLeviCivitaParallelCLM (I := I) g α b B))
          (Tensor0SSpace.ofModel
            (α'.compContinuousLinearMap
              (fun _ : Fin r =>
                chartTrivializationLinearMap (I := I) (M := M) α b)))
          (fun i : Fin r =>
            (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i))]
      change α' (fun i : Fin r =>
          chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b B) i
                ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm (v i))))) =
        α' (fun i : Fin r =>
          chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentLinearMapToModel (I := I)
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b B) i) (v i)))
      rfl
    rw [hsubst] at h_apply
    exact h_apply
  have hRHS_eval :
      ((inputSlotChartKernel (I := I) g r s α B k b)
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (T b)) α' w : ℝ) =
      (show ContinuousMultilinearMap ℝ
          (fun _ : Fin s => TangentSpace I b) ℝ from
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (α'.compContinuousLinearMap
            (fun i : Fin r => (chartTrivializationLinearMap (I := I) (M := M) α b).comp
              (tangentSlotCLM (I := I) r k
                (chartLeviCivitaParallelCLM (I := I) g α b B) i))))
        (fun j : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b (w j)) := by
    rw [inputSlotChartKernel_apply, ContinuousLinearMap.comp_apply,
      hRHS_bridge, chartRSTwistInv_apply]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hkey :=
      slotInputConjCLM_compCLM_compCLM_chartJ (I := I) (M := M) g r α B hb k α'
    have h_unfold_precomp :
        ((inputSlotPrecompCLM (I := I) g r α B k b) α').compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b) =
        α'.compContinuousLinearMap
          (fun i : Fin r => (chartTrivializationLinearMap (I := I) (M := M) α b).comp
            (tangentSlotCLM (I := I) r k
              (chartLeviCivitaParallelCLM (I := I) g α b B) i)) := by
      unfold inputSlotPrecompCLM
      rw [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      exact hkey
    rw [h_unfold_precomp]
    rfl
  exact hLHS_eval.trans hRHS_eval.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSOutputSlotCorrection_chart_kernel_factorization
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (B : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) (l : Fin s) :
    (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
      (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l) =
    (outputSlotChartKernel (I := I) g r s α B l b)
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (T b)) := by
  classical
  refine ContinuousLinearMap.ext ?_
  intro α'
  refine ContinuousMultilinearMap.ext ?_
  intro m
  have hLHS_bridge :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
      r s α hb (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)
  have hRHS_bridge :=
    triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
      r s α hb (T b)
  have hLHS_eval :
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (chartTensorRSOutputSlotCorrection (I := I) r s g α T B b l)
        α' m : ℝ) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            (α'.compContinuousLinearMap
              (fun _ : Fin r =>
                chartTrivializationLinearMap (I := I) (M := M) α b))))
        (fun j : Fin s =>
          tangentSlotCLM (I := I) s l
            (chartLeviCivitaParallelCLM (I := I) g α b B) j
            ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
              (chartTrivializationLinearMapSymm (I := I) (M := M) α b (m j)))) := by
    rw [hLHS_bridge, chartRSTwistInv_apply]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact chartTensorRSOutputSlotCorrection_apply (I := I) r s g α T B b l
      (Tensor0SSpace.ofModel
        (α'.compContinuousLinearMap
          (fun _ : Fin r =>
            chartTrivializationLinearMap (I := I) (M := M) α b)))
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b (m j)))
  have hRHS_eval :
      ((outputSlotChartKernel (I := I) g r s α B l b)
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (T b)) α' m : ℝ) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          (Tensor0SSpace.ofModel
            (α'.compContinuousLinearMap
              (fun _ : Fin r =>
                chartTrivializationLinearMap (I := I) (M := M) α b))))
        (fun j : Fin s =>
          tangentSlotCLM (I := I) s l
            (chartLeviCivitaParallelCLM (I := I) g α b B) j
            ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
              (chartTrivializationLinearMapSymm (I := I) (M := M) α b (m j)))) := by
    rw [outputSlotChartKernel_apply]
    rw [ContinuousLinearMap.comp_apply]
    rw [hRHS_bridge]
    unfold outputSlotPostcompCLM
    rw [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [chartRSTwistInv_apply]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    exact slotOutputConjCLM_compose_chartJinv (I := I) (M := M) g s α B hb l m j
  exact hLHS_eval.trans hRHS_eval.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartLCConj_eq_christoffelCorrectionCLM
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb : b ∈ (chartAt H α).source) :
    (chartTrivializationLinearMap (I := I) (M := M) α b).comp
        ((tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b X)).comp
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b)) =
      christoffelCorrectionCLM (I := I) g α X b := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  refine ContinuousLinearMap.ext ?_
  intro w
  rw [ContinuousLinearMap.comp_apply]
  change chartTrivializationLinearMap (I := I) (M := M) α b
      (tangentLinearMapToModel (I := I)
        (chartLeviCivitaParallelCLM (I := I) g α b X)
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b w)) = _
  rw [tangentLinearMapToModel_apply]
  rw [chartLeviCivitaParallelCLM_apply (I := I) g α b X
    ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
      (chartTrivializationLinearMapSymm (I := I) (M := M) α b w))]
  change trivToE (I := I) α b
      (trivFromE (I := I) α b
        (christoffelCorrection (I := I) g α b
          (trivToE (I := I) α b (X b))
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b w))) = _
  rw [trivToE_trivFromE (I := I) α hb_base]
  exact christoffelCorrection_eq_christoffelCorrectionCLM (I := I) g α X hb_base w

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLCConj_contMDiffOn_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M =>
        (chartTrivializationLinearMap (I := I) (M := M) α b).comp
          ((tangentLinearMapToModel (I := I)
              (chartLeviCivitaParallelCLM (I := I) g α b B.toFun)).comp
            (chartTrivializationLinearMapSymm (I := I) (M := M) α b)))
      ((chartAt H α).source) := by
  classical
  have hB_total : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E
        (E := fun y : M => TangentSpace I y) x (B.toFun x)) := B.contMDiff
  have hB_on : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (T% (B.toFun : Π x : M, TangentSpace I x))
      (chartLeviCivitaGoodSet (I := I) α) := hB_total.contMDiffOn
  have hχ_good : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α B.toFun)
      (chartLeviCivitaGoodSet (I := I) α) :=
    christoffelCorrectionCLM_contMDiffOn (I := I) g α hB_on
  have h_good_eq_source :
      chartLeviCivitaGoodSet (I := I) α = (chartAt H α).source := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α,
      extChartAt_source_eq_chartAt_source (I := I)]
  have hχ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (christoffelCorrectionCLM (I := I) g α B.toFun)
      ((chartAt H α).source) := by
    rw [← h_good_eq_source]; exact hχ_good
  refine hχ.congr ?_
  intro b hb
  exact chartLCConj_eq_christoffelCorrectionCLM (I := I) (M := M) g α B.toFun hb

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma goodSet_image_isOpen (α : M) :
    IsOpen ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
  chartLeviCivitaGoodSet_image_isOpen (I := I) α

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma goodSet_subset_chartSource (α : M) :
    chartLeviCivitaGoodSet (I := I) α ⊆ (chartAt H α).source := by
  intro b hb
  have h_eq :=
    chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α
  rw [h_eq, extChartAt_source_eq_chartAt_source (I := I)] at hb
  exact hb

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma extChartAt_mem_goodSet_image (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    extChartAt I α b ∈ (extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α :=
  ⟨b, hb, rfl⟩

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLCConj_chart_pulled_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContDiffOn ℝ ∞
      (fun y : E =>
        (chartTrivializationLinearMap (I := I) (M := M) α ((extChartAt I α).symm y)).comp
          ((tangentLinearMapToModel (I := I)
              (chartLeviCivitaParallelCLM (I := I) g α
                ((extChartAt I α).symm y) B.toFun)).comp
            (chartTrivializationLinearMapSymm (I := I) (M := M) α ((extChartAt I α).symm y))))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hcm := chartLCConj_contMDiffOn_chartSource (I := I) (M := M) g α B
  set hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  intro y hy
  rcases hy with ⟨x, hxS, rfl⟩
  have hx_source : x ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hxS
  set F : M → E →L[ℝ] E := fun b : M =>
    (chartTrivializationLinearMap (I := I) (M := M) α b).comp
      ((tangentLinearMapToModel (I := I)
          (chartLeviCivitaParallelCLM (I := I) g α b B.toFun)).comp
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b)) with hF_def
  have hF_at : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ F x := by
    have hopen_source : IsOpen (chartAt H α).source :=
      (chartAt H α).open_source
    exact hcm.contMDiffAt (hopen_source.mem_nhds hx_source)
  set φ := extChartAt I α
  have hxφ_source : x ∈ φ.source := by rw [extChartAt_source]; exact hx_source
  have hxφ_target : φ x ∈ φ.target := φ.map_source hxφ_source
  have hxφ_inv : φ.symm (φ x) = x := φ.left_inv hxφ_source
  have hsymm_on : ContMDiffOn 𝓘(ℝ, E) I (∞ : WithTop ℕ∞) φ.symm φ.target :=
    contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := α)
  have hsymm_at : ContMDiffWithinAt 𝓘(ℝ, E) I (∞ : WithTop ℕ∞)
      φ.symm φ.target (φ x) := hsymm_on (φ x) hxφ_target
  have hF_at' : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ F (φ.symm (φ x)) := by
    rw [hxφ_inv]; exact hF_at
  have hcomp_at : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (F ∘ φ.symm) φ.target (φ x) :=
    hF_at'.comp_contMDiffWithinAt (φ x) hsymm_at
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at hcomp_at
  refine hcomp_at.mono ?_
  intro z hz
  rcases hz with ⟨x', hx'_good, rfl⟩
  exact interior_subset
    (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx'_good)

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLCConj_chart_pulled_contDiffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContDiffAt ℝ ∞
      (fun y : E =>
        (chartTrivializationLinearMap (I := I) (M := M) α ((extChartAt I α).symm y)).comp
          ((tangentLinearMapToModel (I := I)
              (chartLeviCivitaParallelCLM (I := I) g α
                ((extChartAt I α).symm y) B.toFun)).comp
            (chartTrivializationLinearMapSymm (I := I) (M := M) α ((extChartAt I α).symm y))))
      (extChartAt I α b) := by
  classical
  have hOpen := goodSet_image_isOpen (I := I) (M := M) α
  have hmem : extChartAt I α b ∈
      (extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α :=
    extChartAt_mem_goodSet_image (I := I) (M := M) α hb
  exact (chartLCConj_chart_pulled_contDiffOn (I := I) (M := M) g α B).contDiffAt
    (hOpen.mem_nhds hmem)

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma slotInputConjCLM_chart_pulled_contDiffAt
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : Fin r)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (i : Fin r) :
    ContDiffAt ℝ ∞
      (fun y : E =>
        slotInputConjCLM (I := I) g r α B.toFun k
          ((extChartAt I α).symm y) i)
      (extChartAt I α b) := by
  classical
  by_cases hik : i = k
  · subst hik
    have heq : (fun y : E =>
        slotInputConjCLM (I := I) g r α B.toFun i ((extChartAt I α).symm y) i) =
      (fun y : E =>
        (chartTrivializationLinearMap (I := I) (M := M) α ((extChartAt I α).symm y)).comp
          ((tangentLinearMapToModel (I := I)
              (chartLeviCivitaParallelCLM (I := I) g α
                ((extChartAt I α).symm y) B.toFun)).comp
            (chartTrivializationLinearMapSymm (I := I) (M := M) α ((extChartAt I α).symm y)))) := by
      funext y
      exact slotInputConjCLM_self (I := I) g r α B.toFun i ((extChartAt I α).symm y)
    rw [heq]
    exact chartLCConj_chart_pulled_contDiffAt (I := I) (M := M) g α B hb
  · have heq : (fun y : E =>
        slotInputConjCLM (I := I) g r α B.toFun k ((extChartAt I α).symm y) i) =
      (fun _ : E => ContinuousLinearMap.id ℝ E) := by
      funext y
      exact slotInputConjCLM_other (I := I) g r α B.toFun k _ hik
    rw [heq]
    exact contDiffAt_const

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma slotOutputConjCLM_chart_pulled_contDiffAt
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l : Fin s)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (j : Fin s) :
    ContDiffAt ℝ ∞
      (fun y : E =>
        slotOutputConjCLM (I := I) g s α B.toFun l
          ((extChartAt I α).symm y) j)
      (extChartAt I α b) := by
  classical
  by_cases hjl : j = l
  · subst hjl
    have heq : (fun y : E =>
        slotOutputConjCLM (I := I) g s α B.toFun j ((extChartAt I α).symm y) j) =
      (fun y : E =>
        (chartTrivializationLinearMap (I := I) (M := M) α ((extChartAt I α).symm y)).comp
          ((tangentLinearMapToModel (I := I)
              (chartLeviCivitaParallelCLM (I := I) g α
                ((extChartAt I α).symm y) B.toFun)).comp
            (chartTrivializationLinearMapSymm (I := I) (M := M) α ((extChartAt I α).symm y)))) := by
      funext y
      exact slotOutputConjCLM_self (I := I) g s α B.toFun j ((extChartAt I α).symm y)
    rw [heq]
    exact chartLCConj_chart_pulled_contDiffAt (I := I) (M := M) g α B hb
  · have heq : (fun y : E =>
        slotOutputConjCLM (I := I) g s α B.toFun l ((extChartAt I α).symm y) j) =
      (fun _ : E => ContinuousLinearMap.id ℝ E) := by
      funext y
      exact slotOutputConjCLM_other (I := I) g s α B.toFun l _ hjl
    rw [heq]
    exact contDiffAt_const

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma inputSlotPrecompCLM_chart_pulled_contDiffAt
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : Fin r)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContDiffAt ℝ ∞
      (fun y : E =>
        inputSlotPrecompCLM (I := I) g r α B.toFun k
          ((extChartAt I α).symm y))
      (extChartAt I α b) := by
  classical
  set hmulti : ContinuousMultilinearMap ℝ (fun _ : Fin r => E →L[ℝ] E)
      ((ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin r => E) (fun _ : Fin r => E) ℝ with hmulti_def
  have hpi : ContDiffAt ℝ ∞
      (fun y : E =>
        fun i : Fin r => slotInputConjCLM (I := I) g r α B.toFun k
          ((extChartAt I α).symm y) i)
      (extChartAt I α b) := by
    refine contDiffAt_pi.mpr ?_
    intro i
    exact slotInputConjCLM_chart_pulled_contDiffAt (I := I) (M := M)
      g r α B k hb i
  have hcomposed :=
    (hmulti.contDiff (𝕜 := ℝ)).contDiffAt.comp (x := extChartAt I α b) hpi
  have h_eval :
      ∀ y : E,
        (hmulti
            (fun i : Fin r => slotInputConjCLM (I := I) g r α B.toFun k
              ((extChartAt I α).symm y) i)
          : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) =
        inputSlotPrecompCLM (I := I) g r α B.toFun k
          ((extChartAt I α).symm y) := by
    intro y
    refine ContinuousLinearMap.ext ?_
    intro w
    rfl
  refine hcomposed.congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall ?_
  intro y
  exact h_eval y

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma outputSlotPostcompCLM_chart_pulled_contDiffAt
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l : Fin s)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContDiffAt ℝ ∞
      (fun y : E =>
        outputSlotPostcompCLM (I := I) g s α B.toFun l
          ((extChartAt I α).symm y))
      (extChartAt I α b) := by
  classical
  set hmulti : ContinuousMultilinearMap ℝ (fun _ : Fin s => E →L[ℝ] E)
      ((ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin s => E) (fun _ : Fin s => E) ℝ with hmulti_def
  have hpi : ContDiffAt ℝ ∞
      (fun y : E =>
        fun j : Fin s => slotOutputConjCLM (I := I) g s α B.toFun l
          ((extChartAt I α).symm y) j)
      (extChartAt I α b) := by
    refine contDiffAt_pi.mpr ?_
    intro j
    exact slotOutputConjCLM_chart_pulled_contDiffAt (I := I) (M := M)
      g s α B l hb j
  have hcomposed :=
    (hmulti.contDiff (𝕜 := ℝ)).contDiffAt.comp (x := extChartAt I α b) hpi
  have h_eval :
      ∀ y : E,
        (hmulti
            (fun j : Fin s => slotOutputConjCLM (I := I) g s α B.toFun l
              ((extChartAt I α).symm y) j)
          : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
        outputSlotPostcompCLM (I := I) g s α B.toFun l
          ((extChartAt I α).symm y) := by
    intro y
    refine ContinuousLinearMap.ext ?_
    intro w
    rfl
  refine hcomposed.congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall ?_
  intro y
  exact h_eval y

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem inputSlotChartKernel_contDiffAt_chart_pulled
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : Fin r) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContDiffAt ℝ ∞
      (fun y : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                      ((extChartAt I α).symm y))
      (extChartAt I α b) := by
  classical
  have h_precomp := inputSlotPrecompCLM_chart_pulled_contDiffAt
    (I := I) (M := M) g r α B k hb
  have hL_smooth := ContinuousLinearMap.contDiff (n := ∞)
    (ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
      (Tensor0SModel r ℝ E) (Tensor0SModel s ℝ E)).flip
  have hcomposed := hL_smooth.contDiffAt.comp (x := extChartAt I α b) h_precomp
  refine hcomposed.congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall ?_
  intro y
  rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem outputSlotChartKernel_contDiffAt_chart_pulled
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (l : Fin s) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContDiffAt ℝ ∞
      (fun y : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                      ((extChartAt I α).symm y))
      (extChartAt I α b) := by
  classical
  have h_postcomp := outputSlotPostcompCLM_chart_pulled_contDiffAt
    (I := I) (M := M) g s α B l hb
  have hL_smooth := ContinuousLinearMap.contDiff (n := ∞)
    (ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
      (Tensor0SModel s ℝ E) (Tensor0SModel s ℝ E))
  have hcomposed := hL_smooth.contDiffAt.comp (x := extChartAt I α b) h_postcomp
  refine hcomposed.congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall ?_
  intro y
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartLCConj_opNorm_le (g : SmoothRiemannianMetric I M) (α b : M)
    (X : Π b' : M, TangentSpace I b') :
    ‖(chartTrivializationLinearMap (I := I) (M := M) α b).comp
        ((tangentLinearMapToModel (I := I)
            (chartLeviCivitaParallelCLM (I := I) g α b X)).comp
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b))‖ ≤
      ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
        (‖chartLeviCivitaParallelCLM (I := I) g α b X‖ *
          ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖) := by
  have hmodel_norm :
      ‖tangentLinearMapToModel (I := I)
        (chartLeviCivitaParallelCLM (I := I) g α b X)‖ =
      ‖chartLeviCivitaParallelCLM (I := I) g α b X‖ := by
    rfl
  refine ContinuousLinearMap.opNorm_comp_le _ _ |>.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_comp_le _ _ |>.trans ?_
  rw [hmodel_norm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma slotInputConjCLM_opNorm_le (g : SmoothRiemannianMetric I M)
    (r : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M)
    (i : Fin r) :
    ‖slotInputConjCLM (I := I) g r α B k b i‖ ≤
      max 1
        (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
            ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖)) := by
  classical
  by_cases hik : i = k
  · subst hik
    rw [slotInputConjCLM_self]
    refine le_trans (chartLCConj_opNorm_le (I := I) (M := M) g α b B) ?_
    exact le_max_right _ _
  · rw [slotInputConjCLM_other (I := I) g r α B k b hik]
    refine ContinuousLinearMap.norm_id_le.trans ?_
    exact le_max_left _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma slotOutputConjCLM_opNorm_le (g : SmoothRiemannianMetric I M)
    (s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M)
    (j : Fin s) :
    ‖slotOutputConjCLM (I := I) g s α B l b j‖ ≤
      max 1
        (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
            ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖)) := by
  classical
  by_cases hjl : j = l
  · subst hjl
    rw [slotOutputConjCLM_self]
    refine le_trans (chartLCConj_opNorm_le (I := I) (M := M) g α b B) ?_
    exact le_max_right _ _
  · rw [slotOutputConjCLM_other (I := I) g s α B l b hjl]
    refine ContinuousLinearMap.norm_id_le.trans ?_
    exact le_max_left _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma slotInputConjCLM_prod_opNorm_le (g : SmoothRiemannianMetric I M)
    (r : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M) :
    (∏ i : Fin r, ‖slotInputConjCLM (I := I) g r α B k b i‖) ≤
      (max 1
        (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
            ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖))) ^ r := by
  classical
  set M_b : ℝ := max 1
    (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
      (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖)) with hM_def
  have h_pow : M_b ^ r = ∏ _i : Fin r, M_b := by
    rw [Finset.prod_const]; simp
  rw [h_pow]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _; exact norm_nonneg _
  · intro i _; exact slotInputConjCLM_opNorm_le (I := I) (M := M) g r α B k b i

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma slotOutputConjCLM_prod_opNorm_le (g : SmoothRiemannianMetric I M)
    (s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M) :
    (∏ j : Fin s, ‖slotOutputConjCLM (I := I) g s α B l b j‖) ≤
      (max 1
        (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
            ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖))) ^ s := by
  classical
  set M_b : ℝ := max 1
    (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
      (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖)) with hM_def
  have h_pow : M_b ^ s = ∏ _j : Fin s, M_b := by
    rw [Finset.prod_const]; simp
  rw [h_pow]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _; exact norm_nonneg _
  · intro j _; exact slotOutputConjCLM_opNorm_le (I := I) (M := M) g s α B l b j

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma inputSlotPrecompCLM_opNorm_le (g : SmoothRiemannianMetric I M)
    (r : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M) :
    ‖inputSlotPrecompCLM (I := I) g r α B k b‖ ≤
      (max 1
        (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
            ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖))) ^ r := by
  classical
  unfold inputSlotPrecompCLM
  refine le_trans
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
      (𝕜 := ℝ) (E := fun _ : Fin r => E) ℝ _) ?_
  exact slotInputConjCLM_prod_opNorm_le (I := I) (M := M) g r α B k b

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma outputSlotPostcompCLM_opNorm_le (g : SmoothRiemannianMetric I M)
    (s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M) :
    ‖outputSlotPostcompCLM (I := I) g s α B l b‖ ≤
      (max 1
        (‖chartTrivializationLinearMap (I := I) (M := M) α b‖ *
          (‖chartLeviCivitaParallelCLM (I := I) g α b B‖ *
            ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖))) ^ s := by
  classical
  unfold outputSlotPostcompCLM
  refine le_trans
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
      (𝕜 := ℝ) (E := fun _ : Fin s => E) ℝ _) ?_
  exact slotOutputConjCLM_prod_opNorm_le (I := I) (M := M) g s α B l b

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma inputSlotChartKernel_opNorm_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (k : Fin r) (b : M) :
    ‖inputSlotChartKernel (I := I) g r s α B k b‖ ≤
      ‖inputSlotPrecompCLM (I := I) g r α B k b‖ := by
  classical
  unfold inputSlotChartKernel
  refine le_trans ((ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
    (Tensor0SModel r ℝ E) (Tensor0SModel s ℝ E)).flip.le_opNorm _) ?_
  rw [ContinuousLinearMap.opNorm_flip]
  have h_le := ContinuousLinearMap.norm_compL_le (𝕜 := ℝ)
    (E := Tensor0SModel r ℝ E) (Fₗ := Tensor0SModel r ℝ E)
    (Gₗ := Tensor0SModel s ℝ E)
  have h_nn : 0 ≤ ‖inputSlotPrecompCLM (I := I) g r α B k b‖ := norm_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right h_le h_nn) ?_
  rw [one_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma outputSlotChartKernel_opNorm_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (α : M) (B : Π b' : M, TangentSpace I b') (l : Fin s) (b : M) :
    ‖outputSlotChartKernel (I := I) g r s α B l b‖ ≤
      ‖outputSlotPostcompCLM (I := I) g s α B l b‖ := by
  classical
  unfold outputSlotChartKernel
  refine le_trans ((ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
    (Tensor0SModel s ℝ E) (Tensor0SModel s ℝ E)).le_opNorm _) ?_
  have h_le := ContinuousLinearMap.norm_compL_le (𝕜 := ℝ)
    (E := Tensor0SModel r ℝ E) (Fₗ := Tensor0SModel s ℝ E)
    (Gₗ := Tensor0SModel s ℝ E)
  have h_nn : 0 ≤ ‖outputSlotPostcompCLM (I := I) g s α B l b‖ := norm_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right h_le h_nn) ?_
  rw [one_mul]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem inputSlotChartKernel_chart_pulled_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : Fin r) :
    ContDiffOn ℝ ∞
      (fun y : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                      ((extChartAt I α).symm y))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hL_smooth := ContinuousLinearMap.contDiff (n := ∞)
    (ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
      (Tensor0SModel r ℝ E) (Tensor0SModel s ℝ E)).flip
  intro y hy
  obtain ⟨b, hb_good, hyb⟩ := hy
  subst hyb
  have h_precomp_at := inputSlotPrecompCLM_chart_pulled_contDiffAt
    (I := I) (M := M) g r α B k hb_good
  have hcomposed := hL_smooth.contDiffAt.comp (x := extChartAt I α b) h_precomp_at
  have h_at : ContDiffAt ℝ ∞
      (fun y : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                      ((extChartAt I α).symm y))
      (extChartAt I α b) := by
    refine hcomposed.congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall ?_
    intro y
    rfl
  exact h_at.contDiffWithinAt

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem outputSlotChartKernel_chart_pulled_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l : Fin s) :
    ContDiffOn ℝ ∞
      (fun y : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                      ((extChartAt I α).symm y))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hL_smooth := ContinuousLinearMap.contDiff (n := ∞)
    (ContinuousLinearMap.compL ℝ (Tensor0SModel r ℝ E)
      (Tensor0SModel s ℝ E) (Tensor0SModel s ℝ E))
  intro y hy
  obtain ⟨b, hb_good, hyb⟩ := hy
  subst hyb
  have h_postcomp_at := outputSlotPostcompCLM_chart_pulled_contDiffAt
    (I := I) (M := M) g s α B l hb_good
  have hcomposed := hL_smooth.contDiffAt.comp (x := extChartAt I α b) h_postcomp_at
  have h_at : ContDiffAt ℝ ∞
      (fun y : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                      ((extChartAt I α).symm y))
      (extChartAt I α b) := by
    refine hcomposed.congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall ?_
    intro y
    rfl
  exact h_at.contDiffWithinAt

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma inputSlotChartKernel_fderiv_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : Fin r) :
    ContinuousOn
      (fun y : E => ‖fderiv ℝ
        (fun y' : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                        ((extChartAt I α).symm y')) y‖)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hcd := inputSlotChartKernel_chart_pulled_contDiffOn (I := I) (M := M)
    g r s α B k
  have hOpen := goodSet_image_isOpen (I := I) (M := M) α
  have hfd_cd : ContDiffOn ℝ ∞
      (fderiv ℝ (fun y' : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                        ((extChartAt I α).symm y')))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
    have h_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by rw [ENat.coe_top_add_one]
    exact hcd.fderiv_of_isOpen hOpen h_le
  exact continuous_norm.comp_continuousOn hfd_cd.continuousOn

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma outputSlotChartKernel_fderiv_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l : Fin s) :
    ContinuousOn
      (fun y : E => ‖fderiv ℝ
        (fun y' : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                        ((extChartAt I α).symm y')) y‖)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hcd := outputSlotChartKernel_chart_pulled_contDiffOn (I := I) (M := M)
    g r s α B l
  have hOpen := goodSet_image_isOpen (I := I) (M := M) α
  have hfd_cd : ContDiffOn ℝ ∞
      (fderiv ℝ (fun y' : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                        ((extChartAt I α).symm y')))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
    have h_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by rw [ENat.coe_top_add_one]
    exact hcd.fderiv_of_isOpen hOpen h_le
  exact continuous_norm.comp_continuousOn hfd_cd.continuousOn

omit [NeZero (Module.finrank ℝ E)] in
theorem inputSlotChartKernel_fderiv_opNorm_uniform_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : Fin r) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {b : M}, b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α →
        ‖fderiv ℝ
            (fun y : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                            ((extChartAt I α).symm y))
            (extChartAt I α b)‖ ≤ K := by
  classical
  set K_set : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_set_def
  have hK_compact : IsCompact K_set :=
    pouTsupport_isCompact (I := I) (M := M) α
  have hcont := inputSlotChartKernel_fderiv_continuousOn (I := I) (M := M)
    g r s α B k
  have hK_sub : K_set ⊆ (chartAt H α).source :=
    (chartAtlasPOU_isSubordinate I M) α
  have hK_sub_good : K_set ⊆ chartLeviCivitaGoodSet (I := I) α := by
    intro b hb
    have h_eq :=
      chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α
    rw [h_eq, extChartAt_source_eq_chartAt_source (I := I)]
    exact hK_sub hb
  have hmaps : Set.MapsTo (extChartAt I α) K_set
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    fun b hb => ⟨b, hK_sub_good hb, rfl⟩
  have hφ_cm : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source :=
    contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)
  have hφ_cont : ContinuousOn (extChartAt I α) K_set :=
    (hφ_cm.continuousOn).mono hK_sub
  have hcont_M : ContinuousOn (fun b : M =>
      ‖fderiv ℝ
        (fun y : E => inputSlotChartKernel (I := I) g r s α B.toFun k
                        ((extChartAt I α).symm y)) (extChartAt I α b)‖) K_set :=
    hcont.comp hφ_cont hmaps
  obtain ⟨C, hC_mem⟩ := hK_compact.bddAbove_image hcont_M
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro b hb
  have hb_K : b ∈ K_set := hb.1
  have h := hC_mem ⟨b, hb_K, rfl⟩
  exact le_trans h (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] in
theorem outputSlotChartKernel_fderiv_opNorm_uniform_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l : Fin s) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {b : M}, b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          chartLeviCivitaGoodSet (I := I) α →
        ‖fderiv ℝ
            (fun y : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                            ((extChartAt I α).symm y))
            (extChartAt I α b)‖ ≤ K := by
  classical
  set K_set : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_set_def
  have hK_compact : IsCompact K_set :=
    pouTsupport_isCompact (I := I) (M := M) α
  have hcont := outputSlotChartKernel_fderiv_continuousOn (I := I) (M := M)
    g r s α B l
  have hK_sub : K_set ⊆ (chartAt H α).source :=
    (chartAtlasPOU_isSubordinate I M) α
  have hK_sub_good : K_set ⊆ chartLeviCivitaGoodSet (I := I) α := by
    intro b hb
    have h_eq :=
      chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α
    rw [h_eq, extChartAt_source_eq_chartAt_source (I := I)]
    exact hK_sub hb
  have hmaps : Set.MapsTo (extChartAt I α) K_set
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    fun b hb => ⟨b, hK_sub_good hb, rfl⟩
  have hφ_cm : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source :=
    contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)
  have hφ_cont : ContinuousOn (extChartAt I α) K_set :=
    (hφ_cm.continuousOn).mono hK_sub
  have hcont_M : ContinuousOn (fun b : M =>
      ‖fderiv ℝ
        (fun y : E => outputSlotChartKernel (I := I) g r s α B.toFun l
                        ((extChartAt I α).symm y)) (extChartAt I α b)‖) K_set :=
    hcont.comp hφ_cont hmaps
  obtain ⟨C, hC_mem⟩ := hK_compact.bddAbove_image hcont_M
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro b hb
  have hb_K : b ∈ K_set := hb.1
  have h := hC_mem ⟨b, hb_K, rfl⟩
  exact le_trans h (le_max_left _ _)

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovariantDerivativeBounds/SlotCorrection/Kernel.lean ======
