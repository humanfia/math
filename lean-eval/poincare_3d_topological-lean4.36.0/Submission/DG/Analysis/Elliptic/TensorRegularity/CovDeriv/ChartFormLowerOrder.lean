-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/IntrinsicComponent.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/SlotCorrectionComponent.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ComponentFormula.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ChartForm.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ChartFormLowerOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCurryFactor
import Submission.DG.Analysis.Elliptic.TensorRegularity.Defs
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Components.ChristoffelDecomp
import Submission.DG.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import Submission.DG.Analysis.Spectral.Tensor.Variational.PreHilbert

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/IntrinsicComponent.lean ======
section

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorRSChartE_section_repr_eq_tensorTrivProj
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) :
    tensorRSChartESectionRepr (I := I) r s α S.toSection =
      tensorTrivProj (I := I) (M := M) g r s S α :=
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorRSIntrinsicChartCLM_proj_eq_fderiv_component
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_chart : b ∈ (chartAt H α).source)
    (hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E))
    (v : TangentSpace I b) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          (tensorRSIntrinsicChartCLM (I := I) r s α S.toSection b v)) =
      fderiv ℝ
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
          (extChartAt I α).symm)
        (extChartAt I α b) (trivToE (I := I) α b v) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  have hb_baseRS : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    change b ∈ ((trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet)
    exact ⟨hb_base, hb_base⟩
  rw [tensorRSIntrinsicChartCLM_apply (I := I) r s α S.toSection b v]
  unfold tensorRSChartFiberFromModel
  rw [(trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt_symmL
      (R := ℝ) hb_baseRS]
  rw [tensorRSChartE_section_repr_eq_tensorTrivProj (I := I) (M := M) g r s S α]
  rw [tensorChartComponentRaw_partial_decomp (I := I) (M := M) g r s α S
    hb_chart hb_int Idx Jdx (trivToE (I := I) α b v)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem tensorRSIntrinsicChartCLM_component_eq_euclidPartial
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorRSIntrinsicChartCLM (I := I) r s α S.toSection
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))) =
      euclidPartial (E := E) k
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]
    exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  rw [tensorRSIntrinsicChartCLM_proj_eq_fderiv_component (I := I) (M := M)
    g r s S α Idx Jdx hb_chart hb_int (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)]
  have htriv_basis :
      trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
        DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k := by
    change trivToE (I := I) α b
        (trivFromE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) = _
    exact trivToE_trivFromE (I := I) α hb_base (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)
  rw [htriv_basis, DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply, hphi_b]
  rw [euclidPartial_def]
  have hpushed_eq :
      chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) =ᶠ[𝓝 y]
        ((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
            (extChartAt I α).symm) ∘ (toEuclidean (E := E)).symm) := by
    have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
      chartTargetEuclid_isOpen (I := I) (M := M) α
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) hz
  rw [Filter.EventuallyEq.fderiv_eq hpushed_eq]
  rw [(toEuclidean (E := E)).symm.comp_right_fderiv
    (f := tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
      (extChartAt I α).symm) (x := y)]
  rfl

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/IntrinsicComponent.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/SlotCorrectionComponent.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chartFrameBasisModel (α b : M) (r : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E)) :
    Tensor0SSpace r I b :=
  Tensor0SSpace.ofModel (I := I)
    ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
      (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartFrameBasisModel_apply (α b : M) (r : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (v : Fin r → TangentSpace I b) :
    chartFrameBasisModel (I := I) (M := M) α b r Idx v =
      ∏ k : Fin r,
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
          (chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) := by
  classical
  change ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
      (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
      (fun k : Fin r => tangentSpaceModelContinuousLinearEquiv (I := I) b (v k)) = _
  have h : ((dualCoordinateProductMultilinearMap (E := E) r Idx).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
        (fun k : Fin r => tangentSpaceModelContinuousLinearEquiv (I := I) b (v k)) =
      ∏ k : Fin r,
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
          (chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) := by
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      dualCovariantCMM_apply]
  exact h

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartFrameBasisModel_apply_chartFrameTuple (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) (r : ℕ)
    (Idx Jdx : Fin r → Fin (Module.finrank ℝ E)) :
    chartFrameBasisModel (I := I) (M := M) α b r Idx
        (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) =
      if Idx = Jdx then (1 : ℝ) else 0 := by
  classical
  rw [chartFrameBasisModel_apply]
  have hchartJ : ∀ k : Fin r,
      chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b)) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k) := by
    intro k
    have hcbf : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b =
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k))) := by
      unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber chartTrivializationLinearMapSymm
      rfl
    rw [hcbf]
    rw [(tangentSpaceModelContinuousLinearEquiv (I := I) b).apply_symm_apply]
    exact chartJ_chartJinv (I := I) (M := M) α hb ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx k))
  rw [Finset.prod_congr rfl (fun k _ => by rw [hchartJ k])]
  by_cases hEq : Idx = Jdx
  · subst hEq
    rw [ite_eq_left rfl]
    refine (Finset.prod_eq_one ?_).trans rfl
    intro k _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_left rfl]
  · rw [ite_eq_right hEq]
    have h_exists : ∃ k : Fin r, Idx k ≠ Jdx k := by
      by_contra h_all
      exact hEq (funext fun k => by
        by_contra hne
        exact h_all ⟨k, hne⟩)
    obtain ⟨k₀, hk₀⟩ := h_exists
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact ite_eq_right hk₀.symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma sum_chartFrame_coord_eq (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (w : TangentSpace I b) :
    ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
          (chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b w)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b = w := by
  classical
  have hbasis : ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
          (chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b w)) •
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p =
      chartTrivializationLinearMap (I := I) (M := M) α b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b w) := by
    have hrep := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr
      (chartTrivializationLinearMap (I := I) (M := M) α b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b w))
    rw [show (∑ p : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
            (chartTrivializationLinearMap (I := I) (M := M) α b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b w)) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p) =
        ∑ p : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (chartTrivializationLinearMap (I := I) (M := M) α b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b w))) p •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p from
      Finset.sum_congr rfl (fun p _ => by rw [Module.Basis.coord_apply])]
    exact hrep
  have hcbf : ∀ p : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b =
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)) := by
    intro p
    unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber chartTrivializationLinearMapSymm
    rfl
  calc ∑ p : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
              (chartTrivializationLinearMap (I := I) (M := M) α b
                (tangentSpaceModelContinuousLinearEquiv (I := I) b w)) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b
      = ∑ p : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
              (chartTrivializationLinearMap (I := I) (M := M) α b
                (tangentSpaceModelContinuousLinearEquiv (I := I) b w)) •
            (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
              (chartTrivializationLinearMapSymm (I := I) (M := M) α b
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)) := by
        exact Finset.sum_congr rfl (fun p _ => by rw [hcbf p])
    _ = (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            (∑ p : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
                  (chartTrivializationLinearMap (I := I) (M := M) α b
                    (tangentSpaceModelContinuousLinearEquiv (I := I) b w)) •
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)) := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl (fun p _ => by rw [map_smul, map_smul])
    _ = (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b
          (chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b w))) := by
        rw [hbasis]
    _ = (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) b w) := by
      rw [chartJinv_chartJ (I := I) (M := M) α hb]
    _ = w := (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply w

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensor0S_eq_sum_chartFrameBasis (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) (r : ℕ)
    (f : Tensor0SSpace r I b) :
    f = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          f (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) •
            chartFrameBasisModel (I := I) (M := M) α b r Idx := by
  classical
  refine tensor0SSpace_ext r b (fun v => ?_)
  have hv_eq : v =
      fun k : Fin r => ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
            (chartTrivializationLinearMap (I := I) (M := M) α b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b := by
    funext k
    exact (sum_chartFrame_coord_eq (I := I) (M := M) α hb (v k)).symm
  change Tensor0SSpace.eval f v =
    Tensor0SSpace.eval
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        f (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) •
          chartFrameBasisModel (I := I) (M := M) α b r Idx) v
  conv_lhs => rw [hv_eq]
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
      (fun k : Fin r => ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
            (chartTrivializationLinearMap (I := I) (M := M) α b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b) = _
  rw [ContinuousMultilinearMap.map_sum
    (f := tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
    (g := fun (k : Fin r) (p : Fin (Module.finrank ℝ E)) =>
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
        (chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) •
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b)]
  have h_pull : ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
        (fun k : Fin r =>
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
              (chartTrivializationLinearMap (I := I) (M := M) α b
                (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) =
        (∏ k : Fin r, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
            (chartTrivializationLinearMap (I := I) (M := M) α b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k)))) *
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
            (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) := by
    intro Idx
    have hpull := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f).toMultilinearMap.map_smul_univ
      (c := fun k : Fin r => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
        (chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))))
      (m := fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)
    have hpull' :
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
          (fun k : Fin r =>
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
                (chartTrivializationLinearMap (I := I) (M := M) α b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) =
          (∏ k : Fin r, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
              (chartTrivializationLinearMap (I := I) (M := M) α b
                (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k)))) •
            (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
              (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) := hpull
    rw [hpull']
    rfl
  rw [show ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
          (fun k : Fin r =>
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
                (chartTrivializationLinearMap (I := I) (M := M) α b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k))) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        (∏ k : Fin r, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
            (chartTrivializationLinearMap (I := I) (M := M) α b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k)))) *
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b f)
            (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) from
    Finset.sum_congr rfl (fun Idx _ => h_pull Idx)]
  change (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      (∏ k : Fin r, ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx k))
          (chartTrivializationLinearMap (I := I) (M := M) α b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b (v k)))) *
        f (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)) =
    Tensor0SSpace.eval
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        f (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) •
          chartFrameBasisModel (I := I) (M := M) α b r Idx) v
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.sum_apply]
  refine Finset.sum_congr rfl (fun Idx _ => ?_)
  change _ = Tensor0SSpace.eval
    (f (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) •
      chartFrameBasisModel (I := I) (M := M) α b r Idx) v
  rw [Tensor0SSpace.eval_smul]
  have hframe := chartFrameBasisModel_apply (I := I) (M := M) α b r Idx v
  change Tensor0SSpace.eval
      (chartFrameBasisModel (I := I) (M := M) α b r Idx) v = _ at hframe
  rw [hframe, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma tensorSlotSubstCLM_eval (n : ℕ) (b : M)
    (Φ : Fin n → (TangentSpace I b →L[ℝ] TangentSpace I b))
    (τ : Tensor0SSpace n I b) (m : Fin n → TangentSpace I b) :
    (tensorSlotSubstCLM (I := I) n b Φ τ) m =
      τ (fun i : Fin n => Φ i (m i)) :=
  tensorSlotSubstCLM_apply (I := I) n b Φ τ m

noncomputable def chartFrameMatrixEntry (α b : M)
    (Ψ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (p q : Fin (Module.finrank ℝ E)) : ℝ :=
  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
    (chartTrivializationLinearMap (I := I) (M := M) α b
      (tangentSpaceModelContinuousLinearEquiv (I := I) b
        (Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b))))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartFrameMatrixEntry_def (α b : M)
    (Ψ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (p q : Fin (Module.finrank ℝ E)) :
    chartFrameMatrixEntry (I := I) (M := M) α b Ψ p q =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
        (chartTrivializationLinearMap (I := I) (M := M) α b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b)))) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma slotCLM_chartFrameVec_eq (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (Ψ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (q : Fin (Module.finrank ℝ E)) :
    Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b) =
      ∑ p : Fin (Module.finrank ℝ E),
        chartFrameMatrixEntry (I := I) (M := M) α b Ψ p q •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b := by
  classical
  have h := sum_chartFrame_coord_eq (I := I) (M := M) α hb
    (Ψ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b))
  rw [← h]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [chartFrameMatrixEntry_def]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensor0S_apply_slotTransform_chartFrameBasis_eq_sum (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) (s : ℕ)
    (σ : Tensor0SSpace s I b)
    (Φ : Fin s → (TangentSpace I b →L[ℝ] TangentSpace I b))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    σ (fun j : Fin s =>
        Φ j (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b)) =
      ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
        (∏ j : Fin s,
            chartFrameMatrixEntry (I := I) (M := M) α b (Φ j)
              (Jdx' j) (Jdx j)) *
          σ (fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx' j) b) := by
  classical
  have hslot_eq : (fun j : Fin s =>
        Φ j (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b)) =
      fun j : Fin s => ∑ p : Fin (Module.finrank ℝ E),
        chartFrameMatrixEntry (I := I) (M := M) α b (Φ j) p (Jdx j) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b := by
    funext j
    exact slotCLM_chartFrameVec_eq (I := I) (M := M) α hb (Φ j) (Jdx j)
  change Tensor0SSpace.eval σ
      (fun j : Fin s => Φ j (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b)) = _
  rw [hslot_eq]
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b σ)
      (fun j : Fin s => ∑ p : Fin (Module.finrank ℝ E),
        chartFrameMatrixEntry (I := I) (M := M) α b (Φ j) p (Jdx j) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b) = _
  rw [ContinuousMultilinearMap.map_sum
    (f := tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b σ)
    (g := fun (j : Fin s) (p : Fin (Module.finrank ℝ E)) =>
      chartFrameMatrixEntry (I := I) (M := M) α b (Φ j) p (Jdx j) •
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p b)]
  refine Finset.sum_congr rfl (fun Jdx' _ => ?_)
  have hpull := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b σ).toMultilinearMap.map_smul_univ
    (c := fun j : Fin s =>
      chartFrameMatrixEntry (I := I) (M := M) α b (Φ j) (Jdx' j) (Jdx j))
    (m := fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx' j) b)
  have hpull' :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b σ)
        (fun j : Fin s =>
          chartFrameMatrixEntry (I := I) (M := M) α b (Φ j) (Jdx' j) (Jdx j) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx' j) b) =
        (∏ j : Fin s,
            chartFrameMatrixEntry (I := I) (M := M) α b (Φ j)
              (Jdx' j) (Jdx j)) •
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b σ)
            (fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx' j) b) := hpull
  rw [hpull', smul_eq_mul]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorSlotSubstCLM_proj_eq (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) (r : ℕ)
    (Φ : Fin r → (TangentSpace I b →L[ℝ] TangentSpace I b))
    (τ : Tensor0SSpace r I b)
    (Idx : Fin r → Fin (Module.finrank ℝ E)) :
    (tensorSlotSubstCLM (I := I) r b Φ τ)
        (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) =
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        (∏ i : Fin r,
            chartFrameMatrixEntry (I := I) (M := M) α b (Φ i)
              (Idx' i) (Idx i)) *
          τ (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx' k) b) := by
  classical
  rw [tensorSlotSubstCLM_eval (I := I) r b Φ τ
    (fun k : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)]
  exact tensor0S_apply_slotTransform_chartFrameBasis_eq_sum (I := I) (M := M) α hb r τ Φ Idx

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma coord_christoffelCorrection_eq
    (g : SmoothRiemannianMetric I M) (α b : M) (Y : E)
    (v : TangentSpace I b) (p : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
        (christoffelCorrection (I := I) g α b Y v) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α b v)) i *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j *
            chartChristoffel (I := I) g α i j p (extChartAt I α b) := by
  classical
  rw [christoffelCorrection_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_sum]
  rw [Finset.sum_eq_single p]
  · rw [map_smul, smul_eq_mul]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_left rfl, mul_one]
  · intro k' _ hk'
    rw [map_smul, smul_eq_mul]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right hk', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartJ_chartLeviCivitaParallelCLM
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (X : Π b' : M, TangentSpace I b') (v : TangentSpace I b) :
    chartTrivializationLinearMap (I := I) (M := M) α b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (chartLeviCivitaParallelCLM (I := I) g α b X v)) =
      christoffelCorrection (I := I) g α b
        (trivToE (I := I) α b (X b)) v := by
  classical
  rw [chartLeviCivitaParallelCLM_apply]
  change chartTrivializationLinearMap (I := I) (M := M) α b
      (tangentSpaceModelContinuousLinearEquiv (I := I) b
        ((tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            (christoffelCorrection (I := I) g α b
              (trivToE (I := I) α b (X b)) v)))) = _
  rw [(tangentSpaceModelContinuousLinearEquiv (I := I) b).apply_symm_apply]
  exact chartJ_chartJinv (I := I) (M := M) α hb _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartLeviCivitaParallelCLM_coordEntry_eq_chartChristoffel
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (m : Fin (Module.finrank ℝ E))
    (p q : Fin (Module.finrank ℝ E)) :
    chartFrameMatrixEntry (I := I) (M := M) α b
        (chartLeviCivitaParallelCLM (I := I) g α b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)) p q =
      chartChristoffel (I := I) g α q m p (extChartAt I α b) := by
  classical
  rw [chartFrameMatrixEntry_def]
  rw [chartJ_chartLeviCivitaParallelCLM (I := I) (M := M) g α hb
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b)]
  rw [coord_christoffelCorrection_eq (I := I) g α b
    (trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b) p]
  have htriv_of : ∀ n' : Fin (Module.finrank ℝ E),
      trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n' b) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) n' := by
    intro n'
    change chartTrivializationLinearMap (I := I) (M := M) α b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n' b) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) n'
    have hcbf : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n' b =
        chartTrivializationLinearMapSymm (I := I) (M := M) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) n') := by
      unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber chartTrivializationLinearMapSymm
      rfl
    rw [hcbf]
    exact chartJ_chartJinv (I := I) (M := M) α hb ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) n')
  have hv_coord : ∀ i : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b))) i =
        if q = i then (1 : ℝ) else 0 := by
    intro i
    rw [htriv_of q, Module.Basis.repr_self, Finsupp.single_apply]
  have hY_coord : ∀ j : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))) j =
        if m = j then (1 : ℝ) else 0 := by
    intro j
    rw [htriv_of m, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => by
      rw [hv_coord i, hY_coord j]))]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single m]
    · rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [ite_eq_right (Ne.symm hi), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLeviCivitaParallelCLM_coordEntry_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (p q : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartFrameMatrixEntry (I := I) (M := M) α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartLeviCivitaParallelCLM (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m))
          p q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.congr (chartChristoffelEuclid_contDiffOn (I := I) (M := M)
    g α q m p) ?_
  intro y hy
  have hb_chart : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hphi_b : extChartAt I α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_pre
  rw [chartLeviCivitaParallelCLM_coordEntry_eq_chartChristoffel (I := I) (M := M)
    g α hb_base m p q]
  rw [hphi_b, chartChristoffelEuclid_def]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartFrameMatrixEntry_id (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (p q : Fin (Module.finrank ℝ E)) :
    chartFrameMatrixEntry (I := I) (M := M) α b
        (ContinuousLinearMap.id ℝ (TangentSpace I b)) p q =
      if q = p then (1 : ℝ) else 0 := by
  classical
  rw [chartFrameMatrixEntry_def]
  have hid : (ContinuousLinearMap.id ℝ (TangentSpace I b))
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b) =
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b := rfl
  rw [hid]
  have htriv : chartTrivializationLinearMap (I := I) (M := M) α b
      (tangentSpaceModelContinuousLinearEquiv (I := I) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b)) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q := by
    have hcbf : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q b =
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q)) := by
      unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber chartTrivializationLinearMapSymm
      rfl
    rw [hcbf]
    rw [(tangentSpaceModelContinuousLinearEquiv (I := I) b).apply_symm_apply]
    exact chartJ_chartJinv (I := I) (M := M) α hb ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q)
  rw [htriv, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_eq_chartFrame
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) {b : M}
    (hb : b ∈ (chartAt H α).source)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx b =
      (S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        (chartFrameBasisModel (I := I) (M := M) α b r Idx)
        (fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b) := by
  classical
  rw [tensorChartComponentRaw_def]
  unfold tensorTrivProj
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb (S.toSection b)]
  rw [tensorChartComponentProjection_apply, chartRSTwistInv_apply]
  rfl

noncomputable def inputSlotCoeff
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∏ i : Fin r,
      chartFrameMatrixEntry (I := I) (M := M) α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m))
          i)
        (Idx i) (Idx' i)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma inputSlotCoeff_eq_entry_mul_const
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y =
      chartFrameMatrixEntry (I := I) (M := M) α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartLeviCivitaParallelCLM (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m))
          (Idx k) (Idx' k) *
        ∏ i ∈ Finset.univ.erase k,
          (if Idx' i = Idx i then (1 : ℝ) else 0) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  unfold inputSlotCoeff
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · rw [tangentSlotCLM_self]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi_ne : i ≠ k := Finset.ne_of_mem_erase hi
    rw [tangentSlotCLM_other (I := I) r k _ hi_ne,
      chartFrameMatrixEntry_id (I := I) (M := M) α hb_base]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem inputSlotCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hconst : ContDiffOn ℝ ∞
      (fun _ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∏ i ∈ Finset.univ.erase k,
          (if Idx' i = Idx i then (1 : ℝ) else 0))
      (chartTargetEuclid (I := I) (M := M) α) := contDiffOn_const
  refine ContDiffOn.congr
    ((chartLeviCivitaParallelCLM_coordEntry_contDiffOn (I := I) (M := M)
        g α m (Idx k) (Idx' k)).mul hconst) ?_
  intro y hy
  rw [inputSlotCoeff_eq_entry_mul_const (I := I) (M := M) g r α m k Idx Idx' hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma inputSlotCoeff_eq_chartFrameProj
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {b : M} (hb_def : b = (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :
    inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y =
      (tensorSlotSubstCLM (I := I) r b
        (tangentSlotCLM (I := I) r k
          (chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)))
        (chartFrameBasisModel (I := I) (M := M) α b r Idx))
        (fun i : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx' i) b) := by
  classical
  subst hb_def
  rw [tensorSlotSubstCLM_eval (I := I) r
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    (tangentSlotCLM (I := I) r k
      (chartLeviCivitaParallelCLM (I := I) g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)))
    (chartFrameBasisModel (I := I) (M := M) α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) r Idx)
    (fun i : Fin r => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx' i)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))]
  rw [chartFrameBasisModel_apply]
  unfold inputSlotCoeff
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [chartFrameMatrixEntry_def]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSInputSlotCorrection_component_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTensorRSInputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k)) =
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  set Sb : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b := S.toSection b
    with hSb_def
  set ψIdx : Tensor0SSpace r I b :=
    tensorSlotSubstCLM (I := I) r b
      (tangentSlotCLM (I := I) r k
        (chartLeviCivitaParallelCLM (I := I) g α b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)))
      (chartFrameBasisModel (I := I) (M := M) α b r Idx) with hψIdx_def
  have htuple : (fun i : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)))) =
      (fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b) := by
    funext j
    show (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
        (chartTrivializationLinearMapSymm (I := I) (M := M) α b
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx j))) =
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b
    unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber chartTrivializationLinearMapSymm
    rfl
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb_chart _, tensorChartComponentProjection_apply, chartRSTwistInv_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change Tensor0SSpace.toModel (Sb ψIdx)
      (fun i : Fin s =>
        chartTrivializationLinearMapSymm (I := I) (M := M) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i))) =
    ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
      inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
        tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b
  have hψexp : ψIdx =
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y •
          chartFrameBasisModel (I := I) (M := M) α b r Idx' := by
    refine (tensor0S_eq_sum_chartFrameBasis (I := I) (M := M) α hb_base r ψIdx).trans ?_
    refine Finset.sum_congr rfl (fun Idx' _ => ?_)
    refine congrArg (fun c : ℝ => c •
      chartFrameBasisModel (I := I) (M := M) α b r Idx') ?_
    rw [hψIdx_def]
    exact (inputSlotCoeff_eq_chartFrameProj (I := I) (M := M) g r α m k Idx Idx'
      hb_def).symm
  rw [hψexp, map_sum Sb]
  rw [Tensor0SSpace.toModel_apply_model_vector]
  change Tensor0SSpace.eval
      (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        Sb (inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y •
          chartFrameBasisModel (I := I) (M := M) α b r Idx'))
      (fun i : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)))) = _
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.sum_apply]
  refine Finset.sum_congr rfl (fun Idx' _ => ?_)
  change Tensor0SSpace.eval
      (Sb (inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y •
        chartFrameBasisModel (I := I) (M := M) α b r Idx'))
      (fun i : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (Jdx i)))) = _
  rw [map_smul Sb, Tensor0SSpace.eval_smul, smul_eq_mul]
  congr 1
  rw [tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g r s S α
    hb_chart Idx' Jdx, htuple, hSb_def]
  rfl

noncomputable def outputSlotCoeff
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∏ j : Fin s,
      chartFrameMatrixEntry (I := I) (M := M) α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (tangentSlotCLM (I := I) s l
          (chartLeviCivitaParallelCLM (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m))
          j)
        (Jdx' j) (Jdx j)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma outputSlotCoeff_eq_entry_mul_const
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y =
      chartFrameMatrixEntry (I := I) (M := M) α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartLeviCivitaParallelCLM (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m))
          (Jdx' l) (Jdx l) *
        ∏ j ∈ Finset.univ.erase l,
          (if Jdx j = Jdx' j then (1 : ℝ) else 0) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  unfold outputSlotCoeff
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  congr 1
  · rw [tangentSlotCLM_self]
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj_ne : j ≠ l := Finset.ne_of_mem_erase hj
    rw [tangentSlotCLM_other (I := I) s l _ hj_ne,
      chartFrameMatrixEntry_id (I := I) (M := M) α hb_base]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem outputSlotCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hconst : ContDiffOn ℝ ∞
      (fun _ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∏ j ∈ Finset.univ.erase l,
          (if Jdx j = Jdx' j then (1 : ℝ) else 0))
      (chartTargetEuclid (I := I) (M := M) α) := contDiffOn_const
  refine ContDiffOn.congr
    ((chartLeviCivitaParallelCLM_coordEntry_contDiffOn (I := I) (M := M)
        g α m (Jdx' l) (Jdx l)).mul hconst) ?_
  intro y hy
  rw [outputSlotCoeff_eq_entry_mul_const (I := I) (M := M) g s α m l Jdx Jdx' hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma outputSlotCoeff_eq_chartFrameProj
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {b : M} (hb_def : b = (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :
    outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y =
      ∏ j : Fin s,
        chartFrameMatrixEntry (I := I) (M := M) α b
          (tangentSlotCLM (I := I) s l
            (chartLeviCivitaParallelCLM (I := I) g α b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m))
            j)
          (Jdx' j) (Jdx j) := by
  classical
  subst hb_def
  unfold outputSlotCoeff
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartTensorRSOutputSlotCorrection_component_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTensorRSOutputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) l)) =
      ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
        outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx'
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb_chart
  set Sb : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b := S.toSection b
    with hSb_def
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb_chart _, tensorChartComponentProjection_apply, chartRSTwistInv_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (tensorSlotSubstCLM (I := I) s b
        (tangentSlotCLM (I := I) s l
          (chartLeviCivitaParallelCLM (I := I) g α b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)))
        (Sb (chartFrameBasisModel (I := I) (M := M) α b r Idx)))
      (fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b) =
    ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
      outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
        tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx' b
  rw [tensorSlotSubstCLM_eval (I := I) s b
    (tangentSlotCLM (I := I) s l
      (chartLeviCivitaParallelCLM (I := I) g α b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)))
    (Sb (chartFrameBasisModel (I := I) (M := M) α b r Idx))
    (fun j : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx j) b)]
  rw [tensor0S_apply_slotTransform_chartFrameBasis_eq_sum (I := I) (M := M) α hb_base s
    (Sb (chartFrameBasisModel (I := I) (M := M) α b r Idx))
    (tangentSlotCLM (I := I) s l
      (chartLeviCivitaParallelCLM (I := I) g α b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)))
    Jdx]
  refine Finset.sum_congr rfl (fun Jdx' _ => ?_)
  rw [← outputSlotCoeff_eq_chartFrameProj (I := I) (M := M) g s α m l Jdx Jdx'
    hb_def,
    tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g r s S α
      hb_chart Idx Jdx', hSb_def]

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/SlotCorrectionComponent.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ComponentFormula.lean ======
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


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def covDerivLowerOrderCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (∑ k : Fin r,
        inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
          (if Jdx' = Jdx then (1 : ℝ) else 0))
      - ∑ l : Fin s,
          outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
            (if Idx' = Idx then (1 : ℝ) else 0)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covDerivLowerOrderCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx' y =
      (∑ k : Fin r,
          inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
            (if Jdx' = Jdx then (1 : ℝ) else 0))
        - ∑ l : Fin s,
            outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
              (if Idx' = Idx then (1 : ℝ) else 0) := rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivLowerOrderCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hinput : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ k : Fin r,
          inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
            (if Jdx' = Jdx then (1 : ℝ) else 0))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine ContDiffOn.sum (fun k _ => ?_)
    exact (inputSlotCoeff_contDiffOn (I := I) (M := M) g r α m k Idx Idx').mul
      contDiffOn_const
  have houtput : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ l : Fin s,
          outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
            (if Idx' = Idx then (1 : ℝ) else 0))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine ContDiffOn.sum (fun l _ => ?_)
    exact (outputSlotCoeff_contDiffOn (I := I) (M := M) g s α m l Jdx Jdx').mul
      contDiffOn_const
  have hsub := hinput.sub houtput
  refine hsub.congr (fun y _ => ?_)
  rw [covDerivLowerOrderCoeff_def]

noncomputable def wrappedComponentProj
    (r s : ℕ) (α b : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    TensorRSSpace r s I b →L[ℝ] ℝ :=
  (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma wrappedComponentProj_apply
    (r s : ℕ) (α b : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (T : TensorRSSpace r s I b) :
    wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx T =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          T) := rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma wrappedComponentProj_intrinsic_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    wrappedComponentProj (I := I) (M := M) r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
        (tensorRSIntrinsicChartCLM (I := I) r s α S.toSection
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) =
      euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y := by
  rw [wrappedComponentProj_apply]
  exact tensorRSIntrinsicChartCLM_component_eq_euclidPartial
    (I := I) (M := M) g r s S α Idx Jdx m hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma wrappedComponentProj_inputSlot_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    wrappedComponentProj (I := I) (M := M) r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
        (chartTensorRSInputSlotCorrection (I := I) r s g α S.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k) =
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  rw [wrappedComponentProj_apply]
  exact chartTensorRSInputSlotCorrection_component_eq
    (I := I) (M := M) g r s S α m k Idx Jdx hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma wrappedComponentProj_outputSlot_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    wrappedComponentProj (I := I) (M := M) r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
        (chartTensorRSOutputSlotCorrection (I := I) r s g α S.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) l) =
      ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
        outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx'
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  rw [wrappedComponentProj_apply]
  exact chartTensorRSOutputSlotCorrection_component_eq
    (I := I) (M := M) g r s S α m l Idx Jdx hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma inputSlot_sum_reindex
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) (k : Fin r)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (b : M) :
    (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        inputSlotCoeff (I := I) (M := M) g r α m k Idx Idx' y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        inputSlotCoeff (I := I) (M := M) g r α m k Idx p.1 y *
          (if p.2 = Jdx then (1 : ℝ) else 0) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2 b := by
  classical
  refine Eq.symm ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun Idx' _ => ?_)
  rw [Finset.sum_eq_single Jdx]
  · rw [ite_eq_left rfl, mul_one]
  · intro Jdx' _ hJdx'
    rw [ite_eq_right hJdx', mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ Jdx) h

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma outputSlot_sum_reindex
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) (l : Fin s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (b : M) :
    (∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
        outputSlotCoeff (I := I) (M := M) g s α m l Jdx Jdx' y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx' b) =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        outputSlotCoeff (I := I) (M := M) g s α m l Jdx p.2 y *
          (if p.1 = Idx then (1 : ℝ) else 0) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2 b := by
  classical
  refine Eq.symm ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single Idx]
  · refine Finset.sum_congr rfl (fun Jdx' _ => ?_)
    rw [ite_eq_left rfl, mul_one]
  · intro Idx' _ hIdx'
    refine Finset.sum_eq_zero (fun Jdx' _ => ?_)
    rw [ite_eq_right hIdx', mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ Idx) h

noncomputable def covDerivLowerOrderTerm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
    covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
      tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covDerivLowerOrderTerm_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma sum_inputSlot_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (∑ k : Fin r,
        wrappedComponentProj (I := I) (M := M) r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
          (chartTensorRSInputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k)) =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        (∑ k : Fin r,
            inputSlotCoeff (I := I) (M := M) g r α m k Idx p.1 y *
              (if p.2 = Jdx then (1 : ℝ) else 0)) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hstep : (∑ k : Fin r,
        wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx
          (chartTensorRSInputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b k)) =
      ∑ k : Fin r,
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          inputSlotCoeff (I := I) (M := M) g r α m k Idx p.1 y *
            (if p.2 = Jdx then (1 : ℝ) else 0) *
            tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2 b := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [wrappedComponentProj_inputSlot_eq (I := I) (M := M) g r s S α m k
      Idx Jdx hy]
    exact inputSlot_sum_reindex (I := I) (M := M) g r s S α m k Idx Jdx y b
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma sum_outputSlot_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (∑ l : Fin s,
        wrappedComponentProj (I := I) (M := M) r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
          (chartTensorRSOutputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) l)) =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        (∑ l : Fin s,
            outputSlotCoeff (I := I) (M := M) g s α m l Jdx p.2 y *
              (if p.1 = Idx then (1 : ℝ) else 0)) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hstep : (∑ l : Fin s,
        wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx
          (chartTensorRSOutputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b l)) =
      ∑ l : Fin s,
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          outputSlotCoeff (I := I) (M := M) g s α m l Jdx p.2 y *
            (if p.1 = Idx then (1 : ℝ) else 0) *
            tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2 b := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [wrappedComponentProj_outputSlot_eq (I := I) (M := M) g r s S α m l
      Idx Jdx hy]
    exact outputSlot_sum_reindex (I := I) (M := M) g r s S α m l Idx Jdx y b
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma inputSlot_sub_outputSlot_eq_lowerOrderTerm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (∑ k : Fin r,
        wrappedComponentProj (I := I) (M := M) r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
          (chartTensorRSInputSlotCorrection (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k))
      - (∑ l : Fin s,
          wrappedComponentProj (I := I) (M := M) r s α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
            (chartTensorRSOutputSlotCorrection (I := I) r s g α S.toSection
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) l)) =
      covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y := by
  classical
  rw [sum_inputSlot_eq (I := I) (M := M) g r s S α m Idx Jdx hy,
    sum_outputSlot_eq (I := I) (M := M) g r s S α m Idx Jdx hy,
    covDerivLowerOrderTerm_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [covDerivLowerOrderCoeff_def, ← sub_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma wrappedComponentProj_covDeriv_split
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (b : M) :
    wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx
        (chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b) =
      wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx
          (tensorRSIntrinsicChartCLM (I := I) r s α S.toSection b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))
        + (∑ k : Fin r,
            wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx
              (chartTensorRSInputSlotCorrection (I := I) r s g α S.toSection
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b k))
        - (∑ l : Fin s,
            wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx
              (chartTensorRSOutputSlotCorrection (I := I) r s g α S.toSection
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b l)) := by
  classical
  rw [chartTensorRSCovariantDerivative_def]
  rw [map_sub, map_add, map_sum, map_sum]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
theorem covDerivComponent_eq_euclidPartial_add_lowerOrder
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) =
      euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y
        + covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  rw [← wrappedComponentProj_apply (I := I) (M := M) r s α b Idx Jdx]
  rw [wrappedComponentProj_covDeriv_split (I := I) (M := M) g r s S α m
    Idx Jdx b]
  rw [wrappedComponentProj_intrinsic_eq (I := I) (M := M) g r s S α m
    Idx Jdx hy]
  rw [add_sub_assoc]
  rw [inputSlot_sub_outputSlot_eq_lowerOrderTerm (I := I) (M := M) g r s S α m
    Idx Jdx hy]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivComponent_lowerOrder_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (hraw : ∀ (Idx' : Fin r → Fin (Module.finrank ℝ E))
        (Jdx' : Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx'))
        (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞
      (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hsummand : ∀ p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
            tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) := by
    intro p
    have hcoeff : ContDiffOn ℝ ∞
        (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2)
        (chartTargetEuclid (I := I) (M := M) α) :=
      covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m
        Idx p.1 Jdx p.2
    have hrawfac : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) := by
      refine (hraw p.1 p.2).congr (fun y hy => ?_)
      exact (chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2) hy).symm
    exact hcoeff.mul hrawfac
  have hsum :
      ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
              tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) :=
    ContDiffOn.sum (fun p _ => hsummand p)
  exact hsum

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covDerivComponent_lowerOrder_eq_linearCombination
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
          tensorChartComponentRaw (I := I) (M := M) g r s S α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :=
  covDerivLowerOrderTerm_def (I := I) (M := M) g r s S α m Idx Jdx y

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ComponentFormula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ChartForm.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def covChartMetricGram
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
      (tensorChartBasisElement (E := E) r s P.1 P.2)
      (tensorChartBasisElement (E := E) r s Q.1 Q.2)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covChartMetricGram_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covChartMetricGram (I := I) (M := M) g r s α P Q y =
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (tensorChartBasisElement (E := E) r s P.1 P.2)
        (tensorChartBasisElement (E := E) r s Q.1 Q.2) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covChartMetricGram_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covChartMetricGram (I := I) (M := M) g r s α P Q y =
      covChartMetricGram (I := I) (M := M) g r s α Q P y := by
  rw [covChartMetricGram_def, covChartMetricGram_def]
  exact chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    (tensorChartBasisElement (E := E) r s P.1 P.2)
    (tensorChartBasisElement (E := E) r s Q.1 Q.2)

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGram_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) :
    ContDiffOn ℝ ∞ (covChartMetricGram (I := I) (M := M) g r s α P Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hbase : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (tensorChartBasisElement (E := E) r s Q.1 Q.2))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    chartTensorInnerPointwise_rs_model_contMDiffOn (I := I) (M := M) g r s α
      (tensorChartBasisElement (E := E) r s P.1 P.2)
      (tensorChartBasisElement (E := E) r s Q.1 Q.2)
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((fun b : M =>
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2)
            (tensorChartBasisElement (E := E) r s Q.1 Q.2)) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hbase.comp hsymm (fun _ hy =>
      DifferentialGeometry.Tensor.Coordinates.extChartAt_symm_mem_trivializationAt_baseSet
        (I := I) α hy)
  have hcontDiff_E : ContDiffOn ℝ ∞
      ((fun b : M =>
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2)
            (tensorChartBasisElement (E := E) r s Q.1 Q.2)) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hcomp_eucl : ContDiffOn ℝ ∞
      (((fun b : M =>
            chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2)) ∘
          (extChartAt I α).symm) ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hcontDiff_E.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
  exact hcomp_eucl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartTensorInnerPointwise_rs_model_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (X Y : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b X Y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
            (tensorChartComponentProjection (E := E) r s P.1 P.2 X *
              tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y) := by
  classical
  have hX : X = ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      tensorChartComponentProjection (E := E) r s P.1 P.2 X •
        tensorChartBasisElement (E := E) r s P.1 P.2 := by
    rw [Fintype.sum_prod_type
      (f := fun P : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)) =>
        tensorChartComponentProjection (E := E) r s P.1 P.2 X •
          tensorChartBasisElement (E := E) r s P.1 P.2)]
    exact tensorRSModel_eq_sum_basis (E := E) r s X
  have hY : Y = ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
        tensorChartBasisElement (E := E) r s Q.1 Q.2 := by
    rw [Fintype.sum_prod_type
      (f := fun Q : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)) =>
        tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
          tensorChartBasisElement (E := E) r s Q.1 Q.2)]
    exact tensorRSModel_eq_sum_basis (E := E) r s Y
  conv_lhs => rw [hX]
  rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          tensorChartComponentProjection (E := E) r s P.1 P.2 X •
            tensorChartBasisElement (E := E) r s P.1 P.2) Y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        tensorChartComponentProjection (E := E) r s P.1 P.2 X *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2) Y from ?_]
  · refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2) Y =
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) from by rw [← hY]]
    rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) =
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y *
            chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) from ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      ring
    · induction (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)))) using Finset.induction with
      | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          rw [show (0 : TensorRSModel r s ℝ E) =
              (0 : ℝ) • tensorChartBasisElement (E := E) r s P.1 P.2 from
            (zero_smul ℝ _).symm]
          rw [chartTensorInnerPointwise_rs_model_smul_right, zero_mul]
      | insert Q A hQ ih =>
          rw [Finset.sum_insert hQ, Finset.sum_insert hQ]
          rw [chartTensorInnerPointwise_rs_model_add_right,
            chartTensorInnerPointwise_rs_model_smul_right, ih]
  · induction (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))) using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : TensorRSModel r s ℝ E) =
            (0 : ℝ) • (0 : TensorRSModel r s ℝ E) from
          (smul_zero (0 : ℝ)).symm]
        rw [chartTensorInnerPointwise_rs_model_smul_left, zero_mul]
    | insert P A hP ih =>
        rw [Finset.sum_insert hP, Finset.sum_insert hP]
        rw [chartTensorInnerPointwise_rs_model_add_left,
          chartTensorInnerPointwise_rs_model_smul_left, ih]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_toModel_eq_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (chartAt H α).source)
    (X Y : TensorRSSpace r s I b) :
    tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel X) (TensorRSSpace.toModel Y) =
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b X)
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          Y) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb X]
  rw [triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb Y]
  rw [chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise (I := I) (M := M)
    g r s α hb_base
    (chartRSTwistInv (I := I) (M := M) α b r s (TensorRSSpace.toModel X))
    (chartRSTwistInv (I := I) (M := M) α b r s (TensorRSSpace.toModel Y))]
  rw [chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb_base r s
    (TensorRSSpace.toModel X)]
  rw [chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb_base r s
    (TensorRSSpace.toModel Y)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorInnerPointwise_toModel_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (chartAt H α).source)
    (X Y : TensorRSSpace r s I b) :
    tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel X) (TensorRSSpace.toModel Y) =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
            (wrappedComponentProj (I := I) (M := M) r s α b P.1 P.2 X *
              wrappedComponentProj (I := I) (M := M) r s α b Q.1 Q.2 Y) := by
  classical
  rw [tensorInnerPointwise_toModel_eq_chart (I := I) (M := M) g r s α hb X Y]
  rw [chartTensorInnerPointwise_rs_model_eq_component_sum (I := I) (M := M)
    g r s α b
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b X)
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b Y)]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [wrappedComponentProj_apply, wrappedComponentProj_apply]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartTensorRSCovariantDerivative_locality
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X Y : Π b' : M, TangentSpace I b') (b : M)
    (hXY : X b = Y b) :
    chartTensorRSCovariantDerivative (I := I) r s g α T X b =
      chartTensorRSCovariantDerivative (I := I) r s g α T Y b := by
  classical
  have hparallel : chartLeviCivitaParallelCLM (I := I) g α b X =
      chartLeviCivitaParallelCLM (I := I) g α b Y := by
    unfold chartLeviCivitaParallelCLM
    rw [hXY]
  rw [chartTensorRSCovariantDerivative_def, chartTensorRSCovariantDerivative_def,
    hXY]
  have hinput : (∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α T X b k) =
      ∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α T Y b k := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold chartTensorRSInputSlotCorrection
    rw [hparallel]
  have houtput : (∑ l : Fin s,
        chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l) =
      ∑ l : Fin s,
        chartTensorRSOutputSlotCorrection (I := I) r s g α T Y b l := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold chartTensorRSOutputSlotCorrection
    rw [hparallel]
  rw [hinput, houtput]

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorCovDerivAt (I := I) (M := M) g r s S b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)) =
      chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b := by
  classical
  obtain ⟨Xfield, hXfield⟩ :=
    ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) b
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)
  have hXfield' : Xfield.toFun b = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b := hXfield
  have hagree := chartTensorRSCovariantDerivative_eq_abstract_on_chartLeviCivitaGoodSet (I := I)
    (M := M)
    g r s α S.toSection Xfield hb
  have hloc := chartTensorRSCovariantDerivative_locality (I := I) r s g α
    S.toSection Xfield.toFun (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b hXfield'
  calc tensorCovDerivAt (I := I) (M := M) g r s S b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))
      = TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g) (fun y : M => S.toSection y) b
          (Xfield.toFun b) := by
        rw [tensorCovDerivAt_def,
          (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply,
          hXfield']
    _ = chartTensorRSCovariantDerivative (I := I) r s g α
          (fun y : M => S.toSection y) Xfield.toFun b := hagree.symm
    _ = chartTensorRSCovariantDerivative (I := I) r s g α
          (fun y : M => S.toSection y) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b :=
        hloc

noncomputable def covPrincipalIntegrand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
      ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P.1 P.2)) y *
                euclidPartial (E := E) l
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s T α Q.1 Q.2)) y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalIntegrand_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covPrincipalIntegrand (I := I) (M := M) g r s S T α y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                  euclidPartial (E := E) l
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α Q.1 Q.2)) y := rfl

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalIntegrand_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covPrincipalIntegrand (I := I) (M := M) g r s S T α y =
      covPrincipalIntegrand (I := I) (M := M) g r s T S α y := by
  classical
  rw [covPrincipalIntegrand_def, covPrincipalIntegrand_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [covChartMetricGram_symm (I := I) (M := M) g r s α Q P y]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show chartInvGramEuclid (I := I) g α l k y =
      chartInvGramEuclid (I := I) g α k l y from ?_]
  · ring
  · rw [chartInvGramEuclid_def, chartInvGramEuclid_def, chartInvGramOnE_def,
      chartInvGramOnE_def]
    have hHerm : (chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).IsHermitian := by
      unfold chartInvGramMatrix
      exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).inv
    have hsymm := hHerm.apply k l
    rw [star_trivial] at hsymm
    exact hsymm

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_chart_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y) *
                  (euclidPartial (E := E) l
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]
    exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [extChartAt_source]; exact hb_chart
    · rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
    · exact hb_int
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
  rw [← chartTensorCovDerivPointwiseInner_eq_tensorCovDerivPointwiseInner
    (I := I) (M := M) g α r s S T hb_base]
  unfold chartTensorCovDerivPointwiseInner
  have hcov_S : ∀ i : Fin (Module.finrank ℝ E),
      tensorCovDerivAt (I := I) (M := M) g r s S b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)) =
        chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i) b := fun i =>
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
      g r s S α i hb_good
  have hcov_T : ∀ j : Fin (Module.finrank ℝ E),
      tensorCovDerivAt (I := I) (M := M) g r s T b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)) =
        chartTensorRSCovariantDerivative (I := I) r s g α T.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b := fun j =>
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
      g r s T α j hb_good
  have hG_entry : ∀ i j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j =
        chartInvGramEuclid (I := I) g α i j y := by
    intro i j
    rw [chartInvGramEuclid_def, chartInvGramOnE_def]
    show (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j =
      chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y)) i j
    rw [chartInvGramMatrix]
  have hsum_rewrite :
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j *
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s S b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b))))
              (TensorRSSpace.toModel
                (tensorCovDerivAt (I := I) (M := M) g r s T b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))))) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramEuclid (I := I) g α i j y *
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (chartTensorRSCovariantDerivative (I := I) r s g α
                  S.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i) b))
              (TensorRSSpace.toModel
                (chartTensorRSCovariantDerivative (I := I) r s g α
                  T.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hcov_S i, hcov_T j, hG_entry i j]
  rw [hsum_rewrite]
  have hinner_expand : ∀ i j : Fin (Module.finrank ℝ E),
      tensorInnerPointwise (I := I) (M := M) g r s b
          (TensorRSSpace.toModel
            (chartTensorRSCovariantDerivative (I := I) r s g α
              S.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i) b))
          (TensorRSSpace.toModel
            (chartTensorRSCovariantDerivative (I := I) r s g α
              T.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b)) =
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                (tensorChartBasisElement (E := E) r s P.1 P.2)
                (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
              ((euclidPartial (E := E) i
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y +
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s S α i P.1 P.2 y) *
                (euclidPartial (E := E) j
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α Q.1 Q.2)) y +
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α j Q.1 Q.2 y)) := by
    intro i j
    rw [tensorInnerPointwise_toModel_eq_component_sum (I := I) (M := M)
      g r s α hb_chart
      (chartTensorRSCovariantDerivative (I := I) r s g α
        S.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i) b)
      (chartTensorRSCovariantDerivative (I := I) r s g α
        T.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b)]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    have hSproj : wrappedComponentProj (I := I) (M := M) r s α b P.1 P.2
          (chartTensorRSCovariantDerivative (I := I) r s g α
            S.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i) b) =
        euclidPartial (E := E) i
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α P.1 P.2)) y +
          covDerivLowerOrderTerm (I := I) (M := M) g r s S α i P.1 P.2 y := by
      rw [wrappedComponentProj_apply]
      exact covDerivComponent_eq_euclidPartial_add_lowerOrder (I := I) (M := M)
        g r s S α i P.1 P.2 hy
    have hTproj : wrappedComponentProj (I := I) (M := M) r s α b Q.1 Q.2
          (chartTensorRSCovariantDerivative (I := I) r s g α
            T.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b) =
        euclidPartial (E := E) j
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s T α Q.1 Q.2)) y +
          covDerivLowerOrderTerm (I := I) (M := M) g r s T α j Q.1 Q.2 y := by
      rw [wrappedComponentProj_apply]
      exact covDerivComponent_eq_euclidPartial_add_lowerOrder (I := I) (M := M)
        g r s T α j Q.1 Q.2 hy
    rw [hSproj, hTproj]
  have hLHS : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramEuclid (I := I) g α i j y *
          tensorInnerPointwise (I := I) (M := M) g r s b
            (TensorRSSpace.toModel
              (chartTensorRSCovariantDerivative (I := I) r s g α
                S.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i) b))
            (TensorRSSpace.toModel
              (chartTensorRSCovariantDerivative (I := I) r s g α
                T.toSection (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j) b))) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            chartInvGramEuclid (I := I) g α i j y *
              chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                  (tensorChartBasisElement (E := E) r s P.1 P.2)
                  (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                ((euclidPartial (E := E) i
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α i P.1 P.2 y) *
                  (euclidPartial (E := E) j
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α j Q.1 Q.2 y)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hinner_expand i j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    ring
  rw [hLHS]
  have hRHS : (∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y) *
                  (euclidPartial (E := E) l
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y)) =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α i j y *
              chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                  (tensorChartBasisElement (E := E) r s P.1 P.2)
                  (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                ((euclidPartial (E := E) i
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α i P.1 P.2 y) *
                  (euclidPartial (E := E) j
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α j Q.1 Q.2 y)) := by
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [covChartMetricGram_def, ← hb_def, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hRHS]
  set termFun :
      (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) →
        ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))) ×
        ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))) → ℝ :=
    fun ij PQ =>
      chartInvGramEuclid (I := I) g α ij.1 ij.2 y *
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s PQ.1.1 PQ.1.2)
            (tensorChartBasisElement (E := E) r s PQ.2.1 PQ.2.2) *
          ((euclidPartial (E := E) ij.1
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α PQ.1.1 PQ.1.2)) y +
              covDerivLowerOrderTerm (I := I) (M := M)
                g r s S α ij.1 PQ.1.1 PQ.1.2 y) *
            (euclidPartial (E := E) ij.2
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s T α PQ.2.1 PQ.2.2)) y +
              covDerivLowerOrderTerm (I := I) (M := M)
                g r s T α ij.2 PQ.2.1 PQ.2.2 y)) with htermFun_def
  have hLHS_prod :
      (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          ∑ PQ : ((Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E))) ×
                  ((Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E))),
            termFun ij PQ) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              chartInvGramEuclid (I := I) g α i j y *
                chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                    (tensorChartBasisElement (E := E) r s P.1 P.2)
                    (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                  ((euclidPartial (E := E) i
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α i P.1 P.2 y) *
                    (euclidPartial (E := E) j
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α j Q.1 Q.2 y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type]
  have hRHS_prod :
      (∑ PQ : ((Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E))) ×
                ((Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E))),
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            termFun ij PQ) =
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α i j y *
                chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                    (tensorChartBasisElement (E := E) r s P.1 P.2)
                    (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                  ((euclidPartial (E := E) i
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α i P.1 P.2 y) *
                    (euclidPartial (E := E) j
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α j Q.1 Q.2 y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [← hLHS_prod, ← hRHS_prod, Finset.sum_comm]

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ChartForm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ChartFormLowerOrder.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def covLowerOrderIntegrand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
      ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y
                  + covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      euclidPartial (E := E) l
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y
                  + covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covLowerOrderIntegrand_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covLowerOrderIntegrand (I := I) (M := M) g r s S T α y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y *
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y
                    + covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        euclidPartial (E := E) l
                          (chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M)
                              g r s T α Q.1 Q.2)) y
                    + covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α l Q.1 Q.2 y) := rfl

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_chart_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      covPrincipalIntegrand (I := I) (M := M) g r s S T α y +
        covLowerOrderIntegrand (I := I) (M := M) g r s S T α y := by
  classical
  rw [tensorCovDerivPointwiseInner_chart_eq_component_sum (I := I) (M := M)
    g r s S T α hy]
  rw [covPrincipalIntegrand_def, covLowerOrderIntegrand_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartPushedRaw_tensorChartComponentRaw_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hraw_source : ContMDiffOn I 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
      ((chartAt H α).source) :=
    tensorChartComponentRaw_contMDiffOn_chart_source (I := I) (M := M)
      g r s S α Idx Jdx
  have hraw_extsrc : ContMDiffOn I 𝓘(ℝ) ∞
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
      ((extChartAt I α).source) := by
    rw [extChartAt_source]; exact hraw_source
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
      (extChartAt I α).source := fun y hy => (extChartAt I α).map_target hy
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hraw_extsrc.comp hsymm hmaps
  have hcontDiff_E : ContDiffOn ℝ ∞
      ((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hcomp_eucl : ContDiffOn ℝ ∞
      (((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
          (extChartAt I α).symm) ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hcontDiff_E.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
  refine hcomp_eucl.congr (fun z hz => ?_)
  exact chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) hz

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem euclidPartial_chartPushedRaw_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (euclidPartial (E := E) k
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) with hu_def
  have hu : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s S α Idx Jdx
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
          L (EuclideanSpace.single k 1)) ∘ (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rw [hu_def]
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderIntegrand_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    ContDiffOn ℝ ∞
      (covLowerOrderIntegrand (I := I) (M := M) g r s S T α)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hrawS : ∀ (Idx' : Fin r → Fin (Module.finrank ℝ E))
      (Jdx' : Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx'))
        (chartTargetEuclid (I := I) (M := M) α) := fun Idx' Jdx' =>
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s S α Idx' Jdx'
  have hrawT : ∀ (Idx' : Fin r → Fin (Module.finrank ℝ E))
      (Jdx' : Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx'))
        (chartTargetEuclid (I := I) (M := M) α) := fun Idx' Jdx' =>
    chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s T α Idx' Jdx'
  have hsummand : ∀ P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y *
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y
                    + covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        euclidPartial (E := E) l
                          (chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M)
                              g r s T α Q.1 Q.2)) y
                    + covDerivLowerOrderTerm (I := I) (M := M)
                          g r s S α k P.1 P.2 y *
                        covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α l Q.1 Q.2 y))
        (chartTargetEuclid (I := I) (M := M) α) := by
    intro P Q
    have hgram : ContDiffOn ℝ ∞
        (covChartMetricGram (I := I) (M := M) g r s α P Q)
        (chartTargetEuclid (I := I) (M := M) α) :=
      covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
    have hinner : ∀ k l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            chartInvGramEuclid (I := I) g α k l y *
              (euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α l Q.1 Q.2 y
                + covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y *
                    euclidPartial (E := E) l
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y
                + covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y *
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y))
          (chartTargetEuclid (I := I) (M := M) α) := by
      intro k l
      have hGinv : ContDiffOn ℝ ∞ (chartInvGramEuclid (I := I) g α k l)
          (chartTargetEuclid (I := I) (M := M) α) :=
        chartInvGramEuclid_contDiffOn (I := I) (M := M) g α k l
      have hSpartial : ContDiffOn ℝ ∞
          (euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α P.1 P.2)))
          (chartTargetEuclid (I := I) (M := M) α) :=
        euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
          g r s S α k P.1 P.2
      have hTpartial : ContDiffOn ℝ ∞
          (euclidPartial (E := E) l
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s T α Q.1 Q.2)))
          (chartTargetEuclid (I := I) (M := M) α) :=
        euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
          g r s T α l Q.1 Q.2
      have hSlo : ContDiffOn ℝ ∞
          (covDerivLowerOrderTerm (I := I) (M := M) g r s S α k P.1 P.2)
          (chartTargetEuclid (I := I) (M := M) α) :=
        covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M)
          g r s S α k P.1 P.2 hrawS
      have hTlo : ContDiffOn ℝ ∞
          (covDerivLowerOrderTerm (I := I) (M := M) g r s T α l Q.1 Q.2)
          (chartTargetEuclid (I := I) (M := M) α) :=
        covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M)
          g r s T α l Q.1 Q.2 hrawT
      exact hGinv.mul (((hSpartial.mul hTlo).add (hSlo.mul hTpartial)).add
        (hSlo.mul hTlo))
    have hklsum : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y
                  + covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      euclidPartial (E := E) l
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y
                  + covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α k P.1 P.2 y *
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α l Q.1 Q.2 y))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => hinner k l))
    exact hgram.mul hklsum
  have hsum : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramEuclid (I := I) g α k l y *
                    (euclidPartial (E := E) k
                          (chartPushedRaw I α
                            (tensorChartComponentRaw (I := I) (M := M)
                              g r s S α P.1 P.2)) y *
                        covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α l Q.1 Q.2 y
                      + covDerivLowerOrderTerm (I := I) (M := M)
                            g r s S α k P.1 P.2 y *
                          euclidPartial (E := E) l
                            (chartPushedRaw I α
                              (tensorChartComponentRaw (I := I) (M := M)
                                g r s T α Q.1 Q.2)) y
                      + covDerivLowerOrderTerm (I := I) (M := M)
                            g r s S α k P.1 P.2 y *
                          covDerivLowerOrderTerm (I := I) (M := M)
                            g r s T α l Q.1 Q.2 y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => hsummand P Q))
  exact hsum

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covLowerOrderIntegrand_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M) :
    Set.EqOn (covLowerOrderIntegrand (I := I) (M := M) g r s S T α)
      (fun y => tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) -
          covPrincipalIntegrand (I := I) (M := M) g r s S T α y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  have h := tensorCovDerivPointwiseInner_chart_eq (I := I) (M := M)
    g r s S T α hy
  change covLowerOrderIntegrand (I := I) (M := M) g r s S T α y =
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) -
      covPrincipalIntegrand (I := I) (M := M) g r s S T α y
  rw [h]
  ring

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderIntegrand_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covLowerOrderIntegrand (I := I) (M := M) g r s S T α y =
      covLowerOrderIntegrand (I := I) (M := M) g r s T S α y := by
  classical
  rw [covLowerOrderIntegrand_def, covLowerOrderIntegrand_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [covChartMetricGram_symm (I := I) (M := M) g r s α Q P y]
  refine congrArg (HMul.hMul _) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show chartInvGramEuclid (I := I) g α l k y =
      chartInvGramEuclid (I := I) g α k l y from ?_]
  · ring
  · rw [chartInvGramEuclid_def, chartInvGramEuclid_def, chartInvGramOnE_def,
      chartInvGramOnE_def]
    have hHerm : (chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).IsHermitian := by
      unfold chartInvGramMatrix
      exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).inv
    have hsymm := hHerm.apply k l
    rw [star_trivial] at hsymm
    exact hsymm

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ChartFormLowerOrder.lean ======
