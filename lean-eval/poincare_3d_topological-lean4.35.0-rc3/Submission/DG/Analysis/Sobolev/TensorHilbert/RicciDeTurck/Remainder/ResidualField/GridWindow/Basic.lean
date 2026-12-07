-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/BackgroundDecomposition/DoubleTraceContraction.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/BackgroundDecomposition/Conversion.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.InputSlotSymmetrization
import Submission.DG.Analysis.Sobolev.BoundedFactorProductGrid
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient
import Submission.DG.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.MultilinearIdentities
import Submission.DG.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.FibreNormBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/BackgroundDecomposition/DoubleTraceContraction.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section bgrConversion

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable (g₀ g₁ : SmoothRiemannianMetric I M)

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma movingMetricDoubleTraceField_self_eq (s : ℕ) :
    secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₀ s = cometricDoubleTraceField
      (I := I) g₀ s := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [cometricDoubleTraceField_toSection]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotInsertEndoCc_add_local (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    endoSlotZeroCcTensor (I := I) (M := M) g₀ s (A + B) =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ s A +
        endoSlotZeroCcTensor (I := I) (M := M) g₀ s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((endoSlotZeroCcTensor (I := I) (M := M) g₀ s A +
        endoSlotZeroCcTensor (I := I) (M := M) g₀ s B).toSection x) =
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ s A).toSection x +
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ s B).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [add_apply]
  simp only [slotInsertEndoCc_toSection]
  rw [show ((A + B) x) = A x + B x from by rw [ContMDiffSection.coe_add]; rfl]
  rw [slotInsertEndoFib_add_left, add_apply]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma metricComparisonEndomorphismField_diff_split_local :
    metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ =
      metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ := by
  apply ContMDiffSection.ext
  intro x
  rw [show ((metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) x) =
      metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ x +
        metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x from by
    rw [ContMDiffSection.coe_add]; rfl]
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphismField_apply, add_apply]
  rw [show (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ x) = metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
    from rfl]
  rw [metricComparisonEndomorphismField_apply]
  rw [metricComparisonEndomorphism_eq_diff_add_id (I := I) g₀ g₁ x v]
  rw [show metricComparisonEndomorphism (I := I) g₀ g₀ x v = v from by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma operatorFieldComposition_slotInsert_id_eq (s c : ℕ) (Φ : SmoothCcTensor g₀ (s + 1) c) :
    ccOperatorFieldComp (I := I) (M := M) g₀ (s + 1) (s + 1) c Φ
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ s
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)) = Φ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((ccOperatorFieldComp (I := I) (M := M) g₀ (s + 1) (s + 1) c Φ
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ s
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) D =
      ((show Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace c I x from Φ.toSection x)
        (slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) D)) from by
    rw [operatorFieldComposition_toSection]
    rfl]
  refine congrArg _ ?_
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [slotInsertEndoFib_apply_eval]
  rw [show tangentLinearMapToModel
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) (m 0) = m 0 from by
    rw [tangentLinearMapToModel_apply, metricComparisonEndomorphismField_apply,
      metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM,
      ContinuousLinearEquiv.apply_symm_apply]]
  rw [Function.update_eq_self]

set_option backward.isDefEq.respectTransparency false in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma movingMetricDoubleTraceField_eq_trace_fullRaised (s : ℕ) :
    secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s =
      ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
        (cometricDoubleTraceField (I := I) g₀ s)
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro Z
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s).toSection x) Z) mm =
      ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E) mm)) := by
    rw [show ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s).toSection x) Z) =
        cometricDoubleTraceFib (I := I) g₁ s x Z from rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) g₁ s x Z]
    rw [modelDoubleTrace_apply (E := E) s (cometricLmodel (I := I) g₁ x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x) (Tensor0SSpace.toModel Z) mm]
    with_unfolding_all rfl
  rw [hLHS]
  have hRHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) Z) mm =
      ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons (show E from metricComparisonEndomorphism (I := I) g₀ g₁ x
              (smoothOrthoFrame (I := I) g₀ x a x))
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x a x : TangentSpace I x) : E) mm)) := by
    rw [show ((show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) Z) =
        cometricDoubleTraceFib (I := I) g₀ s x
          (slotInsertEndoFib (I := I) (M := M) (s + 2) 0 x
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ x) Z) from by
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [cometricDoubleTraceFib_toModel (I := I) g₀ s x]
    rw [modelDoubleTrace_apply (E := E) s (cometricLmodel (I := I) g₀ x)]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel
        (slotInsertEndoFib (I := I) (M := M) (s + 2) 0 x
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁ x) Z)) mm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slotInsertEndoFib_apply_eval]
    rw [Fin.update_cons_zero]
    rfl
  rw [hRHS]
  have hGrep : ∀ a : Fin (Module.finrank ℝ E),
      (show E from metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x)) =
        ∑ c : Fin (Module.finrank ℝ E),
          (g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x) (smoothOrthoFrame (I := I) g₁ x c x)) •
            (smoothOrthoFrame (I := I) g₁ x c x : E) := by
    intro a
    have h1 := tangent_eq_sum_inner_smoothOrthoFrame (I := I) (M := M) g₁ x
      (metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x))
    rw [show (show E from metricComparisonEndomorphism (I := I) g₀ g₁ x
        (smoothOrthoFrame (I := I) g₀ x a x)) =
        metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x) from rfl]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x c x)
      (metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x))]
    rw [show g₁.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x (smoothOrthoFrame (I := I) g₀ x a x))
        (smoothOrthoFrame (I := I) g₁ x c x) =
        g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
          (smoothOrthoFrame (I := I) g₁ x c x) from by
      rw [metricComparisonEndomorphism_apply]
      rw [inverseMetricSharpFib_inner (I := I) g₁ x
        (g0FlatCLM (I := I) g₀ x (smoothOrthoFrame (I := I) g₀ x a x))
        (smoothOrthoFrame (I := I) g₁ x c x)]
      rw [show cotangentToDualLinear (I := I) (x := x)
          (g0FlatCLM (I := I) g₀ x (smoothOrthoFrame (I := I) g₀ x a x))
          (smoothOrthoFrame (I := I) g₁ x c x) =
          cotangentToDual (I := I) (x := x)
            (g0FlatCLM (I := I) g₀ x (smoothOrthoFrame (I := I) g₀ x a x))
            (smoothOrthoFrame (I := I) g₁ x c x) from rfl]
      rw [cotangentToDual_g0FlatCLM]]
  symm
  calc (∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Z
          (Fin.cons (show E from metricComparisonEndomorphism (I := I) g₀ g₁ x
              (smoothOrthoFrame (I := I) g₀ x a x))
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x a x : TangentSpace I x) : E) mm)))
      = ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
          (g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x)) *
          Tensor0SSpace.toModel Z
            (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E)
              (Fin.cons ((smoothOrthoFrame (I := I) g₀ x a x : TangentSpace I x) : E) mm)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hGrep a]
        exact toModel_cons_sum_smul (E := E) (Tensor0SSpace.toModel Z)
          (Module.finrank ℝ E)
          (fun c => g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x))
          (fun c => (smoothOrthoFrame (I := I) g₁ x c x : E))
          (Fin.cons ((smoothOrthoFrame (I := I) g₀ x a x : TangentSpace I x) : E) mm)
    _ = ∑ c : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
          (g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x)) *
          Tensor0SSpace.toModel Z
            (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E)
              (Fin.cons ((smoothOrthoFrame (I := I) g₀ x a x : TangentSpace I x) : E) mm)) :=
        Finset.sum_comm
    _ = ∑ c : Fin (Module.finrank ℝ E),
          Tensor0SSpace.toModel Z
            (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E)
              (Fin.cons ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E) mm)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsum := toModel_cons_cons_sum_smul (E := E) (Tensor0SSpace.toModel Z)
          ((smoothOrthoFrame (I := I) g₁ x c x : TangentSpace I x) : E)
          (Module.finrank ℝ E)
          (fun a => g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₁ x c x))
          (fun a => (smoothOrthoFrame (I := I) g₀ x a x : E)) mm
        rw [← hsum]
        have hrep0 := tangent_eq_sum_inner_smoothOrthoFrame (I := I) (M := M) g₀ x
          (smoothOrthoFrame (I := I) g₁ x c x)
        with_unfolding_all exact
          (congrArg (fun u : TangentSpace I x =>
            Tensor0SSpace.toModel Z
              (Fin.cons (smoothOrthoFrame (I := I) g₁ x c x) (Fin.cons u mm))) hrep0.symm)

set_option backward.isDefEq.respectTransparency false in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma movingMetricDoubleTraceField_cross_split (s : ℕ) :
    secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s =
      ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
        (cometricDoubleTraceField (I := I) g₀ s)
        (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) +
      cometricDoubleTraceField (I := I) g₀ s := by
  rw [movingMetricDoubleTraceField_eq_trace_fullRaised (I := I) (M := M) g₀ g₁ s]
  rw [metricComparisonEndomorphismField_diff_split_local (I := I) (M := M) g₀ g₁]
  rw [slotInsertEndoCc_add_local (I := I) (M := M) g₀ (s + 1)]
  rw [operatorFieldComposition_add_right (I := I) (M := M) g₀ (s + 2) (s + 2) s
    (cometricDoubleTraceField (I := I) g₀ s)]
  rw [operatorFieldComposition_slotInsert_id_eq (I := I) (M := M) g₀ (s + 1) s
    (cometricDoubleTraceField (I := I) g₀ s)]

def secondMetricPairTraceOperator : SmoothCcTensor g₀ 6 2 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 6 4 2
    (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)
    (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 4)

set_option backward.isDefEq.respectTransparency false in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma secondMetricPairTraceOperator_apply_toModel (X : SmoothCcTensor g₀ 0 4) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) v =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] *
          unitModel (I := I) (M := M) g₀ 4 X x
            ![v 0, v 1, tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] := by
  classical
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel D ![w 1, w 3] *
          unitModel (I := I) (M := M) g₀ 4 X x ![w 4, w 5, w 0, w 2] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr ricciContractionRemainderSlotPerm
            ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x)) D) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) ricciContractionRemainderSlotPerm
      ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [slotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
      (fun i => w (ricciContractionRemainderSlotPerm i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) =
      cometricDoubleTraceFib (I := I) g₁ 2 x
        (cometricDoubleTraceFib (I := I) g₁ 4 x Y) from by
    rw [hY_def]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₁ 4 x Y))
    (fun j => (v j : E))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₁ x)]
  with_unfolding_all
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel Y)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x b x))
          (fun j => (v j : E))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hYval]
  rfl

def riemannCometricDoubleTraceContraction : SmoothCcTensor g₀ 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 (Equiv.swap (1 : Fin 6) 3)
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma bgRTermWeight_toModel (x : M) (D : Tensor0SSpace 2 I x)
    (m : Fin 4 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀).toSection x) D) m =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![(smoothOrthoFrame (I := I) g₀ x e x : E), (m 1 : E)] *
          g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x (m 0) (m 2) (m 3))
            (smoothOrthoFrame (I := I) g₀ x e x) := by
  classical
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 (Equiv.swap (1 : Fin 6) 3)
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) D with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel D ![w 0, w 3] *
          unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x ![w 2, w 1, w 4, w 5] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 (Equiv.swap (1 : Fin 6) 3)
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr (Equiv.swap (1 : Fin 6) 3)
            ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x)) D) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (Equiv.swap (1 : Fin 6) 3)
      ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [slotExtendIter_two_toModel (I := I) (M := M) g₀
      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x D
      (fun i => w ((Equiv.swap (1 : Fin 6) 3) i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> simp [Equiv.swap_apply_def]
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> simp [Equiv.swap_apply_def]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
      (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀).toSection x) D) =
      cometricDoubleTraceFib (I := I) g₀ 4 x Y from by
    rw [hY_def, riemannCometricDoubleTraceContraction]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₀ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₀ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y) (fun j => (m j : E))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  change Tensor0SSpace.toModel D
      ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E), (m 1 : E)] *
      unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![(m 0 : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
          (m 2 : E), (m 3 : E)] = _
  rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
    ![(m 0 : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
      (m 2 : E), (m 3 : E)]]
  rfl

lemma exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricDoubleTraceField_window (s : ℕ) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ u, 0 ≤ C u) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (u K : ℕ) (_huK : u ≤ K) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) x
            ((iteratedCovGrad (I := I) g₀ (s + 2) s u
              (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s)).toSection x) ≤
          C u * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) K (u + 1) := by
  classical
  obtain ⟨CΛ, hCΛ_nn, hCΛ⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  set KD : ℕ → ℝ := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ (s + 2) (s + u)
      (iteratedCovGrad (I := I) g₀ (s + 2) s u (cometricDoubleTraceField (I := I) g₀ s))).choose
    with hKD_def
  have hKD_nn : ∀ u, 0 ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ (s + 2) (s + u)
      (iteratedCovGrad (I := I) g₀ (s + 2) s u
        (cometricDoubleTraceField (I := I) g₀ s))).choose_spec.1
  have hKD : ∀ u (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) y
          ((iteratedCovGrad (I := I) g₀ (s + 2) s u
            (cometricDoubleTraceField (I := I) g₀ s)).toSection y) ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ (s + 2) (s + u)
      (iteratedCovGrad (I := I) g₀ (s + 2) s u
        (cometricDoubleTraceField (I := I) g₀ s))).choose_spec.2
  refine ⟨fun u => 2 * (diagonalGridGrowthFactor (E := E) u *
      ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
        ∑ u₂ ∈ Finset.range (u + 1 - u₁), (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) +
      2 * KD u, fun u => by
    have h1 : 0 ≤ diagonalGridGrowthFactor (E := E) u *
        ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
          ∑ u₂ ∈ Finset.range (u + 1 - u₁), (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂ :=
      mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) u)
        (Finset.sum_nonneg fun u₁ _ => mul_nonneg (hKD_nn u₁)
          (Finset.sum_nonneg fun u₂ _ => mul_nonneg (by positivity) (hCΛ_nn u₂)))
    have h2 := hKD_nn u
    linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound u K huK x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := Combinatorics.boundedFactorGridWindow b K (u + 1) with hW_def
  have hW_nn : 0 ≤ W := Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
  have hW_one : 1 ≤ W := Combinatorics.one_le_boundedFactorGridWindow b hb_nn (by omega)
  have hsec : (iteratedCovGrad (I := I) g₀ (s + 2) s u
      (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s)).toSection x =
      (iteratedCovGrad (I := I) g₀ (s + 2) s u
        (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x +
      (iteratedCovGrad (I := I) g₀ (s + 2) s u
        (cometricDoubleTraceField (I := I) g₀ s)).toSection x := by
    rw [show secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s =
        ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) +
        cometricDoubleTraceField (I := I) g₀ s from
      movingMetricDoubleTraceField_cross_split (I := I) (M := M) g₀ g₁ s]
    rw [iteratedCovGrad_add (I := I) g₀ (s + 2) s u _ _, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ (s + 2) (s + u) x _ _) ?_
  have hSI : ∀ u₂ : ℕ, u₂ ≤ u →
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + u₂) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) u₂
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
        ((Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W := by
    intro u₂ hu₂
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀
      (s + 1) (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) u₂ x) ?_
    have hgrid := hCΛ g₁ P htie hδ_le hδ0 hbound u₂ x
    have hgw : (∑ n ∈ Finset.range (u₂ + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n u₂,
          ∏ m : Fin n, b (e m)) ≤ W := by
      rw [show (∑ n ∈ Finset.range (u₂ + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n u₂,
            ∏ m : Fin n, b (e m)) =
          Combinatorics.antidiagonalTupleGrid b u₂ from rfl]
      exact Combinatorics.antidiagonalTupleGrid_le_boundedFactorGridWindow b hb_nn
        (by omega) (by omega)
    calc (Module.finrank ℝ E : ℝ) ^ (s + 1) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + u₂) x
            ((iteratedCovGrad (I := I) g₀ 1 1 u₂
              (endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ (Module.finrank ℝ E : ℝ) ^ (s + 1) * (CΛ u₂ *
            ∑ n ∈ Finset.range (u₂ + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n u₂,
                ∏ m : Fin n, b (e m)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hgrid
      _ ≤ (Module.finrank ℝ E : ℝ) ^ (s + 1) * (CΛ u₂ * W) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgw (hCΛ_nn u₂)) (by positivity)
      _ = ((Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W := by ring
  have hQ : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) x
      ((iteratedCovGrad (I := I) g₀ (s + 2) s u
        (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
          (cometricDoubleTraceField (I := I) g₀ s)
          (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) u *
        ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
          ∑ u₂ ∈ Finset.range (u + 1 - u₁),
            (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W := by
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I)
      (M := M) g₀ u (s + 2) (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
      (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) x) ?_
    calc diagonalGridGrowthFactor (E := E) u *
          ∑ u₁ ∈ Finset.range (u + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u₁) x
                ((iteratedCovGrad (I := I) g₀ (s + 2) s u₁
                  (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
              ∑ u₂ ∈ Finset.range (u + 1 - u₁),
                riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + u₂) x
                  ((iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) u₂
                    (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        ≤ diagonalGridGrowthFactor (E := E) u *
            ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
              ∑ u₂ ∈ Finset.range (u + 1 - u₁),
                (((Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u₁ hu₁ => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) u)
          refine mul_le_mul (hKD u₁ x) (Finset.sum_le_sum fun u₂ hu₂ => ?_)
            (Finset.sum_nonneg fun u₂ _ =>
              riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) ((s + 2) + u₂) x _)
            (hKD_nn u₁)
          rw [Finset.mem_range] at hu₁ hu₂
          exact hSI u₂ (by omega)
      _ = (diagonalGridGrowthFactor (E := E) u *
            ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
              ∑ u₂ ∈ Finset.range (u + 1 - u₁),
                (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W := by
          have hstep : ∀ u₁ : ℕ, (KD u₁ *
              ∑ u₂ ∈ Finset.range (u + 1 - u₁),
                (((Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W)) =
              (KD u₁ * ∑ u₂ ∈ Finset.range (u + 1 - u₁),
                (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W := by
            intro u₁
            rw [← Finset.sum_mul]
            ring
          rw [Finset.sum_congr rfl fun u₁ _ => hstep u₁, ← Finset.sum_mul]
          ring
  have hCDT : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) x
      ((iteratedCovGrad (I := I) g₀ (s + 2) s u
        (cometricDoubleTraceField (I := I) g₀ s)).toSection x) ≤ KD u * W := by
    calc riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) s u
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x)
        ≤ KD u := hKD u x
      _ = KD u * 1 := by ring
      _ ≤ KD u * W := mul_le_mul_of_nonneg_left hW_one (hKD_nn u)
  calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) s u
          (ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
            (cometricDoubleTraceField (I := I) g₀ s)
            (endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + u) x
        ((iteratedCovGrad (I := I) g₀ (s + 2) s u
          (cometricDoubleTraceField (I := I) g₀ s)).toSection x)
      ≤ 2 * ((diagonalGridGrowthFactor (E := E) u *
            ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
              ∑ u₂ ∈ Finset.range (u + 1 - u₁),
                (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) * W) + 2 * (KD u * W) := by
        have hnn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) (s + u) x
          ((iteratedCovGrad (I := I) g₀ (s + 2) s u
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x)
        linarith [hQ, hCDT]
    _ = (2 * (diagonalGridGrowthFactor (E := E) u *
          ∑ u₁ ∈ Finset.range (u + 1), KD u₁ *
            ∑ u₂ ∈ Finset.range (u + 1 - u₁),
              (Module.finrank ℝ E : ℝ) ^ (s + 1) * CΛ u₂) + 2 * KD u) * W := by ring

lemma exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricPairTraceOperator_window {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ u, 0 ≤ C u) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (u K : ℕ) (_huK : u ≤ K) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
            ((iteratedCovGrad (I := I) g₀ 6 2 u
              (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C u * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) K (u + 1) := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricDoubleTraceField_window (I := I) (M := M) g₀ 2 hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricDoubleTraceField_window (I := I) (M := M) g₀ 4 hδ₀
  refine ⟨fun u => diagonalGridGrowthFactor (E := E) u *
      ∑ u₁ ∈ Finset.range (u + 1), C2 u₁ *
        ∑ u₂ ∈ Finset.range (u + 1 - u₁),
          C4 u₂ * Combinatorics.windowPairCellCount (u₁ + 1) (u₂ + 1),
    fun u => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) u)
      (Finset.sum_nonneg fun u₁ _ => mul_nonneg (hC2_nn u₁)
        (Finset.sum_nonneg fun u₂ _ => mul_nonneg (hC4_nn u₂)
          (Combinatorics.windowPairCellCount_nonneg _ _))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound u K huK x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I)
    (M := M) g₀ u 6 4 2 (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)
    (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 4) x) ?_
  calc diagonalGridGrowthFactor (E := E) u *
        ∑ u₁ ∈ Finset.range (u + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u₁) x
              ((iteratedCovGrad (I := I) g₀ 4 2 u₁
                (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)).toSection x) *
            ∑ u₂ ∈ Finset.range (u + 1 - u₁),
              riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u₂) x
                ((iteratedCovGrad (I := I) g₀ 6 4 u₂
                  (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 4)).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) u *
          ∑ u₁ ∈ Finset.range (u + 1),
            (C2 u₁ * Combinatorics.boundedFactorGridWindow b K (u₁ + 1)) *
            ∑ u₂ ∈ Finset.range (u + 1 - u₁),
              (C4 u₂ * Combinatorics.boundedFactorGridWindow b K (u₂ + 1)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u₁ hu₁ => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) u)
        rw [Finset.mem_range] at hu₁
        refine mul_le_mul (hC2 g₁ P htie hδ_le hδ0 hbound u₁ K (by omega) x)
          (Finset.sum_le_sum fun u₂ hu₂ => ?_)
          (Finset.sum_nonneg fun u₂ _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 (4 + u₂) x _)
          (mul_nonneg (hC2_nn u₁)
            (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _))
        rw [Finset.mem_range] at hu₂
        exact hC4 g₁ P htie hδ_le hδ0 hbound u₂ K (by omega) x
    _ ≤ (diagonalGridGrowthFactor (E := E) u *
          ∑ u₁ ∈ Finset.range (u + 1), C2 u₁ *
            ∑ u₂ ∈ Finset.range (u + 1 - u₁),
              C4 u₂ * Combinatorics.windowPairCellCount (u₁ + 1) (u₂ + 1)) *
          Combinatorics.boundedFactorGridWindow b K (u + 1) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) u)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u₁ hu₁ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun u₂ hu₂ => ?_
        rw [Finset.mem_range] at hu₁ hu₂
        calc C2 u₁ * Combinatorics.boundedFactorGridWindow b K (u₁ + 1) *
              (C4 u₂ * Combinatorics.boundedFactorGridWindow b K (u₂ + 1))
            = (C2 u₁ * C4 u₂) *
                (Combinatorics.boundedFactorGridWindow b K (u₁ + 1) *
                  Combinatorics.boundedFactorGridWindow b K (u₂ + 1)) := by ring
          _ ≤ (C2 u₁ * C4 u₂) *
                (Combinatorics.windowPairCellCount (u₁ + 1) (u₂ + 1) *
                  Combinatorics.boundedFactorGridWindow b K ((u₁ + 1) + (u₂ + 1) - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC2_nn u₁) (hC4_nn u₂))
              exact Combinatorics.boundedFactorGridWindow_mul_le b hb_nn K (u₁ + 1) (u₂ + 1)
                (by omega) (by omega)
          _ ≤ (C2 u₁ * C4 u₂) *
                (Combinatorics.windowPairCellCount (u₁ + 1) (u₂ + 1) *
                  Combinatorics.boundedFactorGridWindow b K (u + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC2_nn u₁) (hC4_nn u₂))
              refine mul_le_mul_of_nonneg_left ?_
                (Combinatorics.windowPairCellCount_nonneg _ _)
              exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega)
          _ = C2 u₁ * (C4 u₂ * Combinatorics.windowPairCellCount (u₁ + 1) (u₂ + 1)) *
                Combinatorics.boundedFactorGridWindow b K (u + 1) := by ring

end bgrConversion

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/BackgroundDecomposition/DoubleTraceContraction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/BackgroundDecomposition/Conversion.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section bgrConversion

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable (g₀ g₁ : SmoothRiemannianMetric I M)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma metricDifferenceCcTensor_eq_ccTensor02Symm (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) :
    metricDifferenceCcTensor (I := I) (M := M) g₀ g₁ = ccTensor02Symm (I := I) g₀ P := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [show metricDifferenceCcTensor (I := I) (M := M) g₀ g₁ =
      metricCcTensor (I := I) (M := M) g₀ g₁ - metricCcTensor (I := I) (M := M) g₀ g₀ from rfl]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_sub (I := I) (M := M) g₀ 2
    (metricCcTensor (I := I) (M := M) g₀ g₁) (metricCcTensor (I := I) (M := M) g₀ g₀) x]
  rw [sub_apply]
  rw [metricCcTensor_unitModel_apply (I := I) (M := M) g₀ g₁ x m,
    metricCcTensor_unitModel_apply (I := I) (M := M) g₀ g₀ x m]
  rw [show unitModel (I := I) (M := M) g₀ 2 (ccTensor02Symm (I := I) g₀ P) x m =
      unitModel (I := I) (M := M) g₀ 2 (ccTensor02Symm (I := I) g₀ P) x ![m 0, m 1] from by
    refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl]
  rw [unitModel_eq_ccTensorBilin_pt (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) x (m 0)
    (m 1)]
  rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P x (m 0) (m 1)]
  rw [htie x (m 0) (m 1)]
  ring

def ricciContractionWeightA (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))

def ricciContractionWeightB (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 ricciContractionWeightBPerm
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma ricciContractionWeight_unitModel_gen (σ : Equiv.Perm (Fin 6))
    (S : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))) x m =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 2 S x
            ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 0)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 1))] *
          unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
            ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 2)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 3)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 4)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 5))] := by
  classical
  set R4 : SmoothCcTensor g₀ 0 4 := riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀ with hR4_def
  set Sval : Tensor0SSpace 2 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
      (unitTensor (I := I) (M := M) x) with hSval_def
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4) S)).toSection x)
      (unitTensor (I := I) (M := M) x) with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel Sval ![(w (σ 0) : E), (w (σ 1) : E)] *
          unitModel (I := I) (M := M) g₀ 4 R4 x
            ![(w (σ 2) : E), (w (σ 3) : E), (w (σ 4) : E), (w (σ 5) : E)] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4) S)).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr σ
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4) S).toSection x))
          (unitTensor (I := I) (M := M) x)) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) σ
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4) S).toSection x)
      (unitTensor (I := I) (M := M) x)]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4) S).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4).toSection x) Sval) from by
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [slotExtendIter_two_toModel (I := I) (M := M) g₀ R4 x Sval (fun i => w (σ i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · rw [show unitModel (I := I) (M := M) g₀ 4 R4 x
          (fun k : Fin 4 => ((fun i => w (σ i)) (Fin.natAdd 2 k) : E)) =
          unitModel (I := I) (M := M) g₀ 4 R4 x
            ![(w (σ 2) : E), (w (σ 3) : E), (w (σ 4) : E), (w (σ 5) : E)] from by
        refine congrArg _ ?_
        funext k
        fin_cases k <;> rfl]
  rw [show unitModel (I := I) (M := M) g₀ 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2 R4) S))) x =
      Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₀ 4 x Y) from by
    rw [unitModel, hY_def]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₀ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₀ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y) m]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  rfl

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma ricciContractionWeights_unitModel_eq_kernel (S : SmoothCcTensor g₀ 0 2) (x : M)
    (p q v0 v1 : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        (ricciContractionWeightA (I := I) (M := M) g₀ S +
          ricciContractionWeightB (I := I) (M := M) g₀ S) x
        ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (LeviCivita (I := I) g₀) x v0 p q) v1 +
        smoothCcTensorBilinForm (I := I) g₀ S x q
          (riemannOp (LeviCivita (I := I) g₀) x v0 p v1) := by
  classical
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add (I := I) (M := M) g₀ 4
    (ricciContractionWeightA (I := I) (M := M) g₀ S) (ricciContractionWeightB (I := I) (M := M) g₀ S) x,
    add_apply]
  have hA : unitModel (I := I) (M := M) g₀ 4 (ricciContractionWeightA (I := I) (M := M) g₀ S) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (LeviCivita (I := I) g₀) x v0 p q) v1 := by
    rw [show ricciContractionWeightA (I := I) (M := M) g₀ S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S)) from rfl]
    rw [ricciContractionWeight_unitModel_gen (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 6) 3) S x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    rw [tensorBilinearPairing_expand_left (I := I) (M := M) g₀ S x
      (riemannOp (LeviCivita (I := I) g₀) x v0 p q) v1]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 2 S x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 1))] =
        unitModel (I := I) (M := M) g₀ 2 S x
          ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E), (v1 : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 5))] =
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x v0 p q)
          (smoothOrthoFrame (I := I) g₀ x e x) := by
      rw [show (![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 5))] : Fin 4 → E) =
          ![(v0 : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (p : E), (q : E)] from by
        funext k
        fin_cases k <;> rfl]
      have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) v0,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g₀ x e x),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) p,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) q]
      with_unfolding_all
        exact hr
    rw [h1, h2]
    rw [unitModel_eq_ccTensorBilin_pt (I := I) (M := M) g₀ S x
      (smoothOrthoFrame (I := I) g₀ x e x) v1]
    ring
  have hB : unitModel (I := I) (M := M) g₀ 4 (ricciContractionWeightB (I := I) (M := M) g₀ S) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x q (riemannOp (LeviCivita (I := I) g₀) x v0 p v1) := by
    rw [show ricciContractionWeightB (I := I) (M := M) g₀ S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 ricciContractionWeightBPerm
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S)) from rfl]
    rw [ricciContractionWeight_unitModel_gen (I := I) (M := M) g₀ ricciContractionWeightBPerm S x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    rw [tensorBilinearPairing_expand_right (I := I) (M := M) g₀ S x q
      (riemannOp (LeviCivita (I := I) g₀) x v0 p v1)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 2 S x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 1))] =
        unitModel (I := I) (M := M) g₀ 2 S x
          ![(q : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 5))] =
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x v0 p v1)
          (smoothOrthoFrame (I := I) g₀ x e x) := by
      rw [show (![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 5))] : Fin 4 → E) =
          ![(v0 : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (p : E), (v1 : E)] from by
        funext k
        fin_cases k <;> rfl]
      have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) v0,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g₀ x e x),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) p,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) v1]
      with_unfolding_all
        exact hr
    rw [h1, h2]
    rw [show unitModel (I := I) (M := M) g₀ 2 S x
        ![(q : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] =
        smoothCcTensorBilinForm (I := I) g₀ S x q (smoothOrthoFrame (I := I) g₀ x e x) from
      unitModel_eq_ccTensorBilin_pt (I := I) (M := M) g₀ S x q
        (smoothOrthoFrame (I := I) g₀ x e x)]
    ring
  rw [hA, hB]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma ricciContractionRemainderField_eq_decomposition (S : SmoothCcTensor g₀ 0 2) :
    ricciContractionRemainderField (I := I) (M := M) g₀ g₁ S =
      (-(1 / 2) : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (ricciContractionWeightA (I := I) (M := M) g₀ S +
                ricciContractionWeightB (I := I) (M := M) g₀ S))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 2 2 x
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  have hRHSsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (((-(1 / 2) : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (ricciContractionWeightA (I := I) (M := M) g₀ S +
                ricciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x)) D) =
      (-(1 / 2) : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (ricciContractionWeightA (I := I) (M := M) g₀ S +
                ricciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x) D) := by
    rw [show ((((-(1 / 2) : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (ricciContractionWeightA (I := I) (M := M) g₀ S +
                ricciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x)) =
        (-(1 / 2) : ℝ) •
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (ricciContractionWeightA (I := I) (M := M) g₀ S +
                  ricciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hRHSsmul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [secondMetricPairTraceOperator_apply_toModel (I := I) (M := M) g₀ g₁
    (ricciContractionWeightA (I := I) (M := M) g₀ S + ricciContractionWeightB (I := I) (M := M) g₀ S) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciContractionRemainderField (I := I) (M := M) g₀ g₁ S).toSection x) D) =
      ricciContractionBiContrFib (I := I) g₀ g₁ S x D from rfl]
  rw [show ricciContractionBiContrFib (I := I) g₀ g₁ S x =
      ricciContractionBiContrFibFixedFrame (I := I) g₀ S (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  rw [ricciContractionBiContrFibFixedFrame_toModel (I := I) g₀ S (smoothOrthoFrame (I := I) g₁ x) x D v]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  have hkernel := ricciContractionKernelBilin_apply (I := I) g₀ S x
    (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x) v0 v1
  with_unfolding_all
    change
      D.toModel
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x)
              (smoothOrthoFrame (I := I) g₁ x a x),
            (tangentSpaceModelContinuousLinearEquiv (I := I) x)
              (smoothOrthoFrame (I := I) g₁ x b x)] *
          ricciContractionKernelBilin (I := I) g₀ S x
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x) v0 v1 =
        (-(1 / 2) : ℝ) *
          (D.toModel
              ![(tangentSpaceModelContinuousLinearEquiv (I := I) x)
                  (smoothOrthoFrame (I := I) g₁ x a x),
                (tangentSpaceModelContinuousLinearEquiv (I := I) x)
                  (smoothOrthoFrame (I := I) g₁ x b x)] *
            unitModel (I := I) (M := M) g₀ 4
              (ricciContractionWeightA (I := I) (M := M) g₀ S +
                ricciContractionWeightB (I := I) (M := M) g₀ S) x
              ![v 0, v 1,
                (tangentSpaceModelContinuousLinearEquiv (I := I) x)
                  (smoothOrthoFrame (I := I) g₁ x a x),
                (tangentSpaceModelContinuousLinearEquiv (I := I) x)
                  (smoothOrthoFrame (I := I) g₁ x b x)])
  rw [hkernel]
  have hfold : unitModel (I := I) (M := M) g₀ 4
      (ricciContractionWeightA (I := I) (M := M) g₀ S + ricciContractionWeightB (I := I) (M := M) g₀ S) x
      ![v 0, v 1,
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₁ x a x),
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₁ x b x)] =
      smoothCcTensorBilinForm (I := I) g₀ S x
          (riemannOp (LeviCivita (I := I) g₀) x v0 (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x)) v1 +
        smoothCcTensorBilinForm (I := I) g₀ S x (smoothOrthoFrame (I := I) g₁ x b x)
          (riemannOp (LeviCivita (I := I) g₀) x v0 (smoothOrthoFrame (I := I) g₁ x a x)
            v1) := by
    have h := ricciContractionWeights_unitModel_eq_kernel g₀ S x
      (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
      v0 v1
    with_unfolding_all
      exact h
  rw [hfold]
  ring

lemma exists_riemannianFiberNormSq_iteratedCovGrad_ricciContractionWeight_boundedFactorGridWindow_le
    (σ : Equiv.Perm (Fin 6))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ w, 0 ≤ C w) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (w K : ℕ) (_hwK : w ≤ K) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
                (cometricDoubleTraceField (I := I) g₀ 4)
                (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
                  (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
                    (ccTensor02Symm (I := I) g₀ P))))).toSection x) ≤
          C w * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) K (w + 1) := by
  classical
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set KD : ℕ → ℝ := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (4 + u)
      (iteratedCovGrad (I := I) g₀ 6 4 u (cometricDoubleTraceField (I := I) g₀ 4))).choose
    with hKD_def
  have hKD_nn : ∀ u, 0 ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (4 + u)
      (iteratedCovGrad (I := I) g₀ 6 4 u
        (cometricDoubleTraceField (I := I) g₀ 4))).choose_spec.1
  have hKD : ∀ u (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u) y
          ((iteratedCovGrad (I := I) g₀ 6 4 u
            (cometricDoubleTraceField (I := I) g₀ 4)).toSection y) ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (4 + u)
      (iteratedCovGrad (I := I) g₀ 6 4 u
        (cometricDoubleTraceField (I := I) g₀ 4))).choose_spec.2
  set KS : ℕ → ℝ := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (6 + u)
      (iteratedCovGrad (I := I) g₀ 2 6 u
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))).choose with hKS_def
  have hKS_nn : ∀ u, 0 ≤ KS u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (6 + u)
      (iteratedCovGrad (I := I) g₀ 2 6 u
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))).choose_spec.1
  have hKS : ∀ u (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + u) y
          ((iteratedCovGrad (I := I) g₀ 2 6 u
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection y) ≤ KS u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (6 + u)
      (iteratedCovGrad (I := I) g₀ 2 6 u
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))).choose_spec.2
  refine ⟨fun w => diagonalGridGrowthFactor (E := E) w *
      ∑ w₁ ∈ Finset.range (w + 1), KD w₁ *
        ∑ w₂ ∈ Finset.range (w + 1 - w₁),
          diagonalGridGrowthFactor (E := E) w₂ *
            ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1),
    fun w => by
      refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w)
        (Finset.sum_nonneg fun w₁ _ => mul_nonneg (hKD_nn w₁)
          (Finset.sum_nonneg fun w₂ _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w₂)
            (Finset.sum_nonneg fun w₃ _ => mul_nonneg (hKS_nn w₃)
              (Finset.sum_nonneg fun w₄ _ => by positivity)))), ?_⟩
  intro P δ hδ_le hδ0 hbound w K hwK x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := Combinatorics.boundedFactorGridWindow b K (w + 1) with hW_def
  have hW_nn : 0 ≤ W := Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
  have hW_one : 1 ≤ W := Combinatorics.one_le_boundedFactorGridWindow b hb_nn (by omega)
  have hS : ∀ w₄ : ℕ, w₄ ≤ w →
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + w₄) x
          ((iteratedCovGrad (I := I) g₀ 0 2 w₄
            (ccTensor02Symm (I := I) g₀ P)).toSection x) ≤ (fr ^ 2 + 1) * W := by
    intro w₄ hw₄
    match w₄, hw₄ with
    | 0, _ =>
        rw [iteratedCovGrad_zero]
        have hδ1 : δ ^ 2 ≤ 1 := by nlinarith
        have h0 := riemannianFiberNormSq_ccTensor02Symm_zero_le_of_ball (I := I) (M := M) g₀ P hδ0 hbound x
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
              ((ccTensor02Symm (I := I) (M := M) g₀ P).toSection x)
            ≤ fr ^ 2 * δ ^ 2 := h0
          _ ≤ fr ^ 2 * 1 := by
              refine mul_le_mul_of_nonneg_left hδ1 ?_
              positivity
          _ ≤ (fr ^ 2 + 1) * 1 := by nlinarith
          _ ≤ (fr ^ 2 + 1) * W := by
              refine mul_le_mul_of_nonneg_left hW_one ?_
              positivity
    | (k + 1), hw₄ =>
        refine le_trans (riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_pointwise (I := I) (M := M) g₀ P
          (k + 1) x) ?_
        calc b (k + 1)
            ≤ Combinatorics.antidiagonalTupleGrid b (k + 1) :=
              single_b_le_grid b hb_nn (k + 1) (by omega)
          _ ≤ Combinatorics.boundedFactorGridWindow b K (w + 1) :=
              Combinatorics.antidiagonalTupleGrid_le_boundedFactorGridWindow b hb_nn
                (by omega) (by omega)
          _ ≤ (fr ^ 2 + 1) * W := by
              rw [← hW_def]
              nlinarith [hW_nn]
  have hBase : ∀ w₂ : ℕ, w₂ ≤ w →
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w₂) x
          ((iteratedCovGrad (I := I) g₀ 0 6 w₂
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
                (ccTensor02Symm (I := I) g₀ P)))).toSection x) ≤
        (diagonalGridGrowthFactor (E := E) w₂ *
          ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
            ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W := by
    intro w₂ hw₂
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 0 6 σ _
      w₂ x]
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I)
      (M := M) g₀ w₂ 0 2 6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
      (ccTensor02Symm (I := I) g₀ P) x) ?_
    calc diagonalGridGrowthFactor (E := E) w₂ *
          ∑ w₃ ∈ Finset.range (w₂ + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w₃) x
                ((iteratedCovGrad (I := I) g₀ 2 6 w₃
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + w₄) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 w₄
                    (ccTensor02Symm (I := I) g₀ P)).toSection x)
        ≤ diagonalGridGrowthFactor (E := E) w₂ *
            ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), ((fr ^ 2 + 1) * W) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w₃ hw₃ => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) w₂)
          rw [Finset.mem_range] at hw₃
          refine mul_le_mul (hKS w₃ x) (Finset.sum_le_sum fun w₄ hw₄ => ?_)
            (Finset.sum_nonneg fun w₄ _ =>
              riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + w₄) x _)
            (hKS_nn w₃)
          rw [Finset.mem_range] at hw₄
          exact hS w₄ (by omega)
      _ = (diagonalGridGrowthFactor (E := E) w₂ *
            ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W := by
          have hstep : ∀ w₃ : ℕ, (KS w₃ *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), ((fr ^ 2 + 1) * W)) =
              (KS w₃ * ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W := by
            intro w₃
            rw [← Finset.sum_mul]
            ring
          rw [Finset.sum_congr rfl fun w₃ _ => hstep w₃, ← Finset.sum_mul]
          ring
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I)
    (M := M) g₀ w 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
        (ccTensor02Symm (I := I) g₀ P))) x) ?_
  calc diagonalGridGrowthFactor (E := E) w *
        ∑ w₁ ∈ Finset.range (w + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + w₁) x
              ((iteratedCovGrad (I := I) g₀ 6 4 w₁
                (cometricDoubleTraceField (I := I) g₀ 4)).toSection x) *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w₂) x
                ((iteratedCovGrad (I := I) g₀ 0 6 w₂
                  (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
                    (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
                      (ccTensor02Symm (I := I) g₀ P)))).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) w *
          ∑ w₁ ∈ Finset.range (w + 1), KD w₁ *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              ((diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun w₁ hw₁ => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) w)
        rw [Finset.mem_range] at hw₁
        refine mul_le_mul (hKD w₁ x) (Finset.sum_le_sum fun w₂ hw₂ => ?_)
          (Finset.sum_nonneg fun w₂ _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (6 + w₂) x _)
          (hKD_nn w₁)
        rw [Finset.mem_range] at hw₂
        exact hBase w₂ (by omega)
    _ = (diagonalGridGrowthFactor (E := E) w *
          ∑ w₁ ∈ Finset.range (w + 1), KD w₁ *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W := by
        have hstep : ∀ w₁ : ℕ, (KD w₁ *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              ((diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W)) =
            (KD w₁ * ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), KS w₃ *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃), (fr ^ 2 + 1)) * W := by
          intro w₁
          rw [← Finset.sum_mul]
          ring
        rw [Finset.sum_congr rfl fun w₁ _ => hstep w₁, ← Finset.sum_mul]
        ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma bgRCommCoeffField_eq_decomposition (g : SmoothRiemannianMetric I M) :
    ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g 2)
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 2 2 x
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g).toSection x) D) =
      backgroundRiemannBiContrFib (I := I) g₀ g x D from rfl]
  rw [show backgroundRiemannBiContrFib (I := I) g₀ g x =
      backgroundRiemannBiContrFibFixedFrame (I := I) g₀ (smoothOrthoFrame (I := I) g x) x from rfl]
  rw [backgroundRiemannBiContrFibFixedFrame_toModel (I := I) g₀ (smoothOrthoFrame (I := I) g x) x D
    (fun j => (v j : E))]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g 2)
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀)).toSection x) D) =
      cometricDoubleTraceFib (I := I) g 2 x
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀).toSection x) D) from by
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀).toSection x) D))
    (fun j => (v j : E))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bgRTermWeight_toModel (I := I) (M := M) g₀ x D]
  change Tensor0SSpace.toModel D
      (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1))
        (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g x c x))
          (fun i : Fin 0 => i.elim0))) =
    ∑ e : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x)
              (smoothOrthoFrame (I := I) g₀ x e x))
            (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x)
                (smoothOrthoFrame (I := I) g x c x))
              (fun i : Fin 0 => i.elim0))) *
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1)
          (smoothOrthoFrame (I := I) g₀ x e x)
  have hu_exp : (tangentSpaceModelContinuousLinearEquiv (I := I) x)
      (riemannOp (LeviCivita (I := I) g₀) x
        (smoothOrthoFrame (I := I) g x c x) v0 v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1)
          (smoothOrthoFrame (I := I) g₀ x e x) •
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₀ x e x) := by
    simpa only [map_sum, map_smul] using congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I) x)
      (orthoFrame_expansion_at_center (I := I) (M := M) g₀ x
        (riemannOp (LeviCivita (I := I) g₀) x
          (smoothOrthoFrame (I := I) g x c x) v0 v1))
  rw [hu_exp]
  rw [toModel_cons_sum_smul (E := E) (Tensor0SSpace.toModel D)
    (Module.finrank ℝ E)
    (fun e => g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
        (smoothOrthoFrame (I := I) g x c x) v0 v1)
      (smoothOrthoFrame (I := I) g₀ x e x))
    (fun e => (tangentSpaceModelContinuousLinearEquiv (I := I) x)
      (smoothOrthoFrame (I := I) g₀ x e x))
    (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (smoothOrthoFrame (I := I) g x c x))
      (fun i : Fin 0 => i.elim0))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm]


open DifferentialGeometry.Integral.DivergenceTheorem in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma sharpRaisedKoszulVec_ccTensor02Symm_eq_connectionDifference (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (u ζ : TangentSpace I x) :
    sharpRaisedKoszulVec (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) x u ζ =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x u ζ := by
  rw [sharpRaisedKoszulVec, metricSharp_def, LinearEquiv.symm_apply_eq]
  apply LinearMap.ext
  intro z
  rw [show (metricFlatMap (I := I) g₁ x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x u ζ)) z =
      g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x u ζ) z from rfl]
  rw [linearizedKoszulCovec_apply (I := I) g₀ (ccTensor02Symm (I := I) g₀ P) x u ζ z]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ P htie x u ζ z]
  with_unfolding_all
    rfl

section NormedKoszulCovectorConnectionDifferenceIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g₀ g₁ : SmoothRiemannianMetric I M)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (a b c : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) c,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) a,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) b] =
      g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a b) c := by
  rw [koszulCovecCc_unitModel (I := I) (M := M) g₀ P x a b c]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ P htie x a b c]
  rfl

end NormedKoszulCovectorConnectionDifferenceIdentity

section NormedKoszulConnectionDifferenceContractionWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g₀ g₁ : SmoothRiemannianMetric I M)

def koszulConnectionDifferenceContractionWeight (σ : Equiv.Perm (Fin 6)) (P : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)))

end NormedKoszulConnectionDifferenceContractionWeight

section NormedKoszulConnectionDifferenceContractionIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g₀ g₁ : SmoothRiemannianMetric I M)

omit [SigmaCompactSpace M] in
lemma koszulConnectionDifferenceContractionWeight_unitModel (σ : Equiv.Perm (Fin 6))
    (P : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)))) x m =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
            ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 0)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 1)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 2))] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 3)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 4)),
              ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
                (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) m) :
                  Fin 6 → E) (σ 5))] := by
  classical
  set κ3 : SmoothCcTensor g₀ 0 3 := koszulCovecCc (I := I) g₀ P with hκ3_def
  set Cval : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁).toSection x)
      (unitTensor (I := I) (M := M) x) with hCval_def
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))).toSection x)
      (unitTensor (I := I) (M := M) x) with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel Cval ![(w (σ 0) : E), (w (σ 1) : E), (w (σ 2) : E)] *
          unitModel (I := I) (M := M) g₀ 3 κ3 x
            ![(w (σ 3) : E), (w (σ 4) : E), (w (σ 5) : E)] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr σ
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x))
          (unitTensor (I := I) (M := M) x)) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) σ
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
      (unitTensor (I := I) (M := M) x)]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3).toSection x) Cval) from by
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [slotExtendIter_three_toModel (I := I) (M := M) g₀ κ3 x Cval (fun i => w (σ i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · rw [show unitModel (I := I) (M := M) g₀ 3 κ3 x
          (fun k : Fin 3 => ((fun i => w (σ i)) (Fin.natAdd 3 k) : E)) =
          unitModel (I := I) (M := M) g₀ 3 κ3 x
            ![(w (σ 3) : E), (w (σ 4) : E), (w (σ 5) : E)] from by
        refine congrArg _ ?_
        funext k
        fin_cases k <;> rfl]
  rw [show unitModel (I := I) (M := M) g₀ 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)))) x =
      Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₀ 4 x Y) from by
    rw [unitModel, hY_def]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₀ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₀ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y) m]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  rfl

end NormedKoszulConnectionDifferenceContractionIdentity

omit [SigmaCompactSpace M] in
private lemma sharpGradKoszulKernel_contractionWeights_unitModel (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (p q v0 v1 : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)) x
        ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      sharpGradKoszulKernelBilin (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) x p q v0 v1 := by
  classical
  have hM1 : unitModel (I := I) (M := M) g₀ 4
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E), (p : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
    rw [show koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelPositivePermutation
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) from rfl]
    rw [koszulConnectionDifferenceContractionWeight_unitModel (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositivePermutation 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositivePermutation 1)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositivePermutation 2))] =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
          ![(q : E), (v0 : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositivePermutation 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositivePermutation 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositivePermutation 5))] =
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
          ![(v1 : E), (p : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    rw [h1, h2]
    congr 1
    have h12 := connectionDifferenceLowered_unitModel_value (I := I) (M := M) g₀ g₁ x
      ![q, v0, smoothOrthoFrame (I := I) g₀ x e x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h12
    exact h12
  have hM2 : unitModel (I := I) (M := M) g₀ 4
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (p : E), (v1 : E)] := by
    rw [show koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelPositiveKoszulSwapPermutation
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) from rfl]
    rw [koszulConnectionDifferenceContractionWeight_unitModel (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositiveKoszulSwapPermutation 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositiveKoszulSwapPermutation 1)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositiveKoszulSwapPermutation 2))] =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
          ![(q : E), (v0 : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositiveKoszulSwapPermutation 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositiveKoszulSwapPermutation 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelPositiveKoszulSwapPermutation 5))] =
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
          ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (p : E), (v1 : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    rw [h1, h2]
    congr 1
    have h12 := connectionDifferenceLowered_unitModel_value (I := I) (M := M) g₀ g₁ x
      ![q, v0, smoothOrthoFrame (I := I) g₀ x e x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h12
    exact h12
  have hM3 : unitModel (I := I) (M := M) g₀ 4
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E), (v0 : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
    rw [show koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelNegativePermutation
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) from rfl]
    rw [koszulConnectionDifferenceContractionWeight_unitModel (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativePermutation 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativePermutation 1)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativePermutation 2))] =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
          ![(q : E), (p : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativePermutation 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativePermutation 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativePermutation 5))] =
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
          ![(v1 : E), (v0 : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    rw [h1, h2]
    congr 1
    have h12 := connectionDifferenceLowered_unitModel_value (I := I) (M := M) g₀ g₁ x
      ![q, p, smoothOrthoFrame (I := I) g₀ x e x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h12
    exact h12
  have hM4 : unitModel (I := I) (M := M) g₀ 4
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (v0 : E), (v1 : E)] := by
    rw [show koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelNegativeKoszulSwapPermutation
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) from rfl]
    rw [koszulConnectionDifferenceContractionWeight_unitModel (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativeKoszulSwapPermutation 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativeKoszulSwapPermutation 1)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativeKoszulSwapPermutation 2))] =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
          ![(q : E), (p : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativeKoszulSwapPermutation 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativeKoszulSwapPermutation 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sharpGradKoszulKernelNegativeKoszulSwapPermutation 5))] =
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
          ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (v0 : E), (v1 : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    rw [h1, h2]
    congr 1
    have h12 := connectionDifferenceLowered_unitModel_value (I := I) (M := M) g₀ g₁ x
      ![q, p, smoothOrthoFrame (I := I) g₀ x e x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h12
    exact h12
  have hexp : ∀ r s : TangentSpace I x,
      ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s : TangentSpace I x) : E) =
        ∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)
            (smoothOrthoFrame (I := I) g₀ x e x) •
          ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) := by
    intro r s
    rw [show (∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)
          (smoothOrthoFrame (I := I) g₀ x e x) •
        ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)) =
        ((∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)
            (smoothOrthoFrame (I := I) g₀ x e x) •
          smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) from rfl]
    conv_lhs => rw [orthoFrame_expansion_at_center (I := I) (M := M) g₀ x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)]
  have hT1 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E), (p : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
    rw [← koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x p
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) v1]
    conv_lhs => rw [hexp q v0]
    exact toModel_vec3_slot2_sum_smul (E := E)
      (unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x)
      (Module.finrank ℝ E)
      (fun e => g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
        (smoothOrthoFrame (I := I) g₀ x e x))
      (fun e => ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E))
      ((v1 : TangentSpace I x) : E) ((p : TangentSpace I x) : E)
  have hT2 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (p : E), (v1 : E)] := by
    rw [g₁.symm x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v1)]
    rw [← koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x p v1
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)]
    conv_lhs => rw [hexp q v0]
    exact toModel_vec3_slot0_sum_smul (E := E)
      (unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x)
      (Module.finrank ℝ E)
      (fun e => g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
        (smoothOrthoFrame (I := I) g₀ x e x))
      (fun e => ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E))
      ((p : TangentSpace I x) : E) ((v1 : TangentSpace I x) : E)
  have hT3 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E), (v0 : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
    rw [← koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x v0
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p) v1]
    conv_lhs => rw [hexp q p]
    exact toModel_vec3_slot2_sum_smul (E := E)
      (unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x)
      (Module.finrank ℝ E)
      (fun e => g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
        (smoothOrthoFrame (I := I) g₀ x e x))
      (fun e => ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E))
      ((v1 : TangentSpace I x) : E) ((v0 : TangentSpace I x) : E)
  have hT4 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0 v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (v0 : E), (v1 : E)] := by
    rw [g₁.symm x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0 v1)]
    rw [← koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x v0 v1
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)]
    conv_lhs => rw [hexp q p]
    exact toModel_vec3_slot0_sum_smul (E := E)
      (unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x)
      (Module.finrank ℝ E)
      (fun e => g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
        (smoothOrthoFrame (I := I) g₀ x e x))
      (fun e => ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E))
      ((v0 : TangentSpace I x) : E) ((v1 : TangentSpace I x) : E)
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_sub (I := I) (M := M) g₀ 4
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
      koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
      koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P) x]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add (I := I) (M := M) g₀ 4
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P)
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) x]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add (I := I) (M := M) g₀ 4
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P)
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P) x]
  rw [sub_apply, add_apply,
    add_apply]
  rw [hM1, hM2, hM3, hM4]
  rw [sharpGradKoszulKernelBilin_apply (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) x p q v0 v1]
  rw [sharpRaisedKoszulVec_ccTensor02Symm_eq_connectionDifference (I := I) (M := M) g₀ g₁ P htie x q v0,
    sharpRaisedKoszulVec_ccTensor02Symm_eq_connectionDifference (I := I) (M := M) g₀ g₁ P htie x q p]
  rw [hT1, hT2, hT3, hT4]

omit [SigmaCompactSpace M] in
lemma sharpGradKoszulResidualField_eq_decomposition (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) :
    ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) =
      (2 : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 2 2 x
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  have hRHSsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (((2 : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))))).toSection x)) D) =
      (2 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))))).toSection x)
                    D) := by
    rw [show ((((2 : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))))).toSection x)) =
        (2 : ℝ) •
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                    koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                  (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                    koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))))).toSection x)
                      from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hRHSsmul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [secondMetricPairTraceOperator_apply_toModel (I := I) (M := M) g₀ g₁
    ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
        (ccTensor02Symm (I := I) g₀ P)).toSection x) D) =
      sharpGradKoszulBiContrFib (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) x D from rfl]
  rw [show sharpGradKoszulBiContrFib (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) x =
      sharpGradKoszulBiContrFibFixedFrame (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P)
        (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  rw [sharpGradKoszulBiContrFibFixedFrame_toModel (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P)
    (smoothOrthoFrame (I := I) g₁ x) x D v]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  have hv0Model : (v0 : E) = v 0 := by
    with_unfolding_all
      exact (tangentSpaceModelContinuousLinearEquiv (I := I) x).apply_symm_apply (v 0)
  have hv1Model : (v1 : E) = v 1 := by
    with_unfolding_all
      exact (tangentSpaceModelContinuousLinearEquiv (I := I) x).apply_symm_apply (v 1)
  have haModel :
      ((smoothOrthoFrame (I := I) g₁ x a x : TangentSpace I x) : E) =
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₁ x a x) := by
    with_unfolding_all
      rfl
  have hbModel :
      ((smoothOrthoFrame (I := I) g₁ x b x : TangentSpace I x) : E) =
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₁ x b x) := by
    with_unfolding_all
      rfl
  have hfold : unitModel (I := I) (M := M) g₀ 4
      ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)) x
      ![v 0, v 1,
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₁ x a x),
        (tangentSpaceModelContinuousLinearEquiv (I := I) x)
          (smoothOrthoFrame (I := I) g₁ x b x)] =
      sharpGradKoszulKernelBilin (I := I) g₀ g₁ (ccTensor02Symm (I := I) g₀ P) x
        (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
        v0 v1 := by
    have h := sharpGradKoszulKernel_contractionWeights_unitModel (I := I) (M := M) g₀ g₁ P htie x
      (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
      v0 v1
    rw [hv0Model, hv1Model, haModel, hbModel] at h
    exact h
  have hD : Tensor0SSpace.toModel D
        ![(smoothOrthoFrame (I := I) g₁ x a x : TangentSpace I x),
          (smoothOrthoFrame (I := I) g₁ x b x : TangentSpace I x)] =
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g₁ x a x),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g₁ x b x)] := by
    apply congrArg (Tensor0SSpace.toModel D)
    funext i
    fin_cases i
    · exact haModel
    · exact hbModel
  rw [hD]
  rw [hfold]
  with_unfolding_all
    rw [hv0Model, hv1Model]

section NormedKoszulConnectionDifferenceContractionGrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g₀ : SmoothRiemannianMetric I M)

lemma koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow
    (σ : Equiv.Perm (Fin 6))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ w, 0 ≤ C w) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (w K : ℕ) (_hwK : w + 1 ≤ K) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
                (cometricDoubleTraceField (I := I) g₀ 4)
                (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
                  (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                    (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                      (koszulCovecCc (I := I) g₀ P))
                    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))))).toSection x) ≤
          C w * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) K (w + 3) := by
  classical
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  set KD : ℕ → ℝ := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (4 + u)
      (iteratedCovGrad (I := I) g₀ 6 4 u (cometricDoubleTraceField (I := I) g₀ 4))).choose
    with hKD_def
  have hKD_nn : ∀ u, 0 ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (4 + u)
      (iteratedCovGrad (I := I) g₀ 6 4 u
        (cometricDoubleTraceField (I := I) g₀ 4))).choose_spec.1
  have hKD : ∀ u (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u) y
          ((iteratedCovGrad (I := I) g₀ 6 4 u
            (cometricDoubleTraceField (I := I) g₀ 4)).toSection y) ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 (4 + u)
      (iteratedCovGrad (I := I) g₀ 6 4 u
        (cometricDoubleTraceField (I := I) g₀ 4))).choose_spec.2
  refine ⟨fun w => diagonalGridGrowthFactor (E := E) w *
      ∑ w₁ ∈ Finset.range (w + 1), KD w₁ *
        ∑ w₂ ∈ Finset.range (w + 1 - w₁),
          diagonalGridGrowthFactor (E := E) w₂ *
            ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2),
    fun w => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w)
      (Finset.sum_nonneg fun w₁ _ => mul_nonneg (hKD_nn w₁)
        (Finset.sum_nonneg fun w₂ _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w₂)
          (Finset.sum_nonneg fun w₃ _ =>
            mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hfr_nn 3))
              (Finset.sum_nonneg fun w₄ _ => mul_nonneg (hCA_nn w₄)
                (Combinatorics.windowPairCellCount_nonneg _ _))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound w K hwK x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hκ : ∀ w₃ : ℕ, w₃ ≤ w →
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₃) x
          ((iteratedCovGrad (I := I) g₀ 3 6 w₃
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovecCc (I := I) g₀ P))).toSection x) ≤
        (10 * fr ^ 3) * Combinatorics.boundedFactorGridWindow b K (w₃ + 2) := by
    intro w₃ hw₃
    rw [show slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P) =
        slotExtend (I := I) (M := M) g₀ 2 5 (slotExtend (I := I) (M := M) g₀ 1 4
          (slotExtend (I := I) (M := M) g₀ 0 3 (koszulCovecCc (I := I) g₀ P))) from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 5
      (slotExtend (I := I) (M := M) g₀ 1 4
        (slotExtend (I := I) (M := M) g₀ 0 3 (koszulCovecCc (I := I) g₀ P))) w₃ x) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 4
        (slotExtend (I := I) (M := M) g₀ 0 3 (koszulCovecCc (I := I) g₀ P)) w₃ x)
      hfr_nn) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 3
        (koszulCovecCc (I := I) g₀ P) w₃ x) hfr_nn) hfr_nn) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_pointwise (I := I) (M := M) g₀ P w₃ x)
        hfr_nn) hfr_nn) hfr_nn) ?_
    have hb1 : b (w₃ + 1) ≤ Combinatorics.boundedFactorGridWindow b K (w₃ + 2) := by
      refine le_trans (single_b_le_grid b hb_nn (w₃ + 1) (by omega)) ?_
      exact Combinatorics.antidiagonalTupleGrid_le_boundedFactorGridWindow b hb_nn
        (by omega) (by omega)
    calc fr * (fr * (fr * (10 * b (w₃ + 1))))
        = (10 * fr ^ 3) * b (w₃ + 1) := by ring
      _ ≤ (10 * fr ^ 3) * Combinatorics.boundedFactorGridWindow b K (w₃ + 2) := by
          refine mul_le_mul_of_nonneg_left hb1 ?_
          exact mul_nonneg (by norm_num) (pow_nonneg hfr_nn 3)
  have hcdl : ∀ w₄ : ℕ, w₄ ≤ w →
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₄) x
          ((iteratedCovGrad (I := I) g₀ 0 3 w₄
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) ≤
        CA w₄ * Combinatorics.boundedFactorGridWindow b K (w₄ + 2) := by
    intro w₄ hw₄
    rw [riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceLowered_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ w₄ x]
    refine le_trans (hCA g₁ P htie hδ_le hδ0 hbound w₄ x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCA_nn w₄)
    have heq : (∑ k ∈ Finset.range (w₄ + 2), Combinatorics.antidiagonalTupleGrid b k) =
        Combinatorics.boundedFactorGridWindow b (w₄ + 1) (w₄ + 2) := by
      rw [Combinatorics.boundedFactorGridWindow]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b (by omega)
    calc (∑ k ∈ Finset.range (w₄ + 2), Combinatorics.antidiagonalTupleGrid b k)
        = Combinatorics.boundedFactorGridWindow b (w₄ + 1) (w₄ + 2) := heq
      _ ≤ Combinatorics.boundedFactorGridWindow b K (w₄ + 2) :=
          Combinatorics.boundedFactorGridWindow_mono b hb_nn (by omega) (le_refl _)
  have hbase : ∀ w₂ : ℕ, w₂ ≤ w →
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w₂) x
          ((iteratedCovGrad (I := I) g₀ 0 6 w₂
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovecCc (I := I) g₀ P))
                (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)))).toSection x) ≤
        (diagonalGridGrowthFactor (E := E) w₂ *
          ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
            ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
              CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
          Combinatorics.boundedFactorGridWindow b K (w₂ + 3) := by
    intro w₂ hw₂
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 0 6 σ _
      w₂ x]
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I)
      (M := M) g₀ w₂ 0 3 6
      (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x) ?_
    calc diagonalGridGrowthFactor (E := E) w₂ *
          ∑ w₃ ∈ Finset.range (w₂ + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₃) x
                ((iteratedCovGrad (I := I) g₀ 3 6 w₃
                  (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                    (koszulCovecCc (I := I) g₀ P))).toSection x) *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₄) x
                  ((iteratedCovGrad (I := I) g₀ 0 3 w₄
                    (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
        ≤ diagonalGridGrowthFactor (E := E) w₂ *
            ∑ w₃ ∈ Finset.range (w₂ + 1),
              ((10 * fr ^ 3) * Combinatorics.boundedFactorGridWindow b K (w₃ + 2)) *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                (CA w₄ * Combinatorics.boundedFactorGridWindow b K (w₄ + 2)) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w₃ hw₃ => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) w₂)
          rw [Finset.mem_range] at hw₃
          refine mul_le_mul (hκ w₃ (by omega)) (Finset.sum_le_sum fun w₄ hw₄ => ?_)
            (Finset.sum_nonneg fun w₄ _ =>
              riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + w₄) x _)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hfr_nn 3))
              (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _))
          rw [Finset.mem_range] at hw₄
          exact hcdl w₄ (by omega)
      _ ≤ (diagonalGridGrowthFactor (E := E) w₂ *
            ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
              ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
            Combinatorics.boundedFactorGridWindow b K (w₂ + 3) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) w₂)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun w₃ hw₃ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun w₄ hw₄ => ?_
          rw [Finset.mem_range] at hw₃ hw₄
          calc (10 * fr ^ 3) * Combinatorics.boundedFactorGridWindow b K (w₃ + 2) *
                (CA w₄ * Combinatorics.boundedFactorGridWindow b K (w₄ + 2))
              = ((10 * fr ^ 3) * CA w₄) *
                  (Combinatorics.boundedFactorGridWindow b K (w₃ + 2) *
                    Combinatorics.boundedFactorGridWindow b K (w₄ + 2)) := by ring
            _ ≤ ((10 * fr ^ 3) * CA w₄) *
                  (Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2) *
                    Combinatorics.boundedFactorGridWindow b K
                      ((w₃ + 2) + (w₄ + 2) - 1)) := by
                refine mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hfr_nn 3))
                    (hCA_nn w₄))
                exact Combinatorics.boundedFactorGridWindow_mul_le b hb_nn K (w₃ + 2)
                  (w₄ + 2) (by omega) (by omega)
            _ ≤ ((10 * fr ^ 3) * CA w₄) *
                  (Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2) *
                    Combinatorics.boundedFactorGridWindow b K (w₂ + 3)) := by
                refine mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hfr_nn 3))
                    (hCA_nn w₄))
                refine mul_le_mul_of_nonneg_left ?_
                  (Combinatorics.windowPairCellCount_nonneg _ _)
                exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _)
                  (by omega)
            _ = (10 * fr ^ 3) *
                  (CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
                  Combinatorics.boundedFactorGridWindow b K (w₂ + 3) := by ring
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I)
    (M := M) g₀ w 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) x) ?_
  calc diagonalGridGrowthFactor (E := E) w *
        ∑ w₁ ∈ Finset.range (w + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + w₁) x
              ((iteratedCovGrad (I := I) g₀ 6 4 w₁
                (cometricDoubleTraceField (I := I) g₀ 4)).toSection x) *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w₂) x
                ((iteratedCovGrad (I := I) g₀ 0 6 w₂
                  (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
                    (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                      (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                        (koszulCovecCc (I := I) g₀ P))
                      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)))).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) w *
          ∑ w₁ ∈ Finset.range (w + 1), KD w₁ *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              ((diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                    CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
                Combinatorics.boundedFactorGridWindow b K (w + 3)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun w₁ hw₁ => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) w)
        rw [Finset.mem_range] at hw₁
        refine mul_le_mul (hKD w₁ x) (Finset.sum_le_sum fun w₂ hw₂ => ?_)
          (Finset.sum_nonneg fun w₂ _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (6 + w₂) x _)
          (hKD_nn w₁)
        rw [Finset.mem_range] at hw₂
        refine le_trans (hbase w₂ (by omega)) ?_
        refine mul_le_mul_of_nonneg_left
          (Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega))
          (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w₂)
            (Finset.sum_nonneg fun w₃ _ =>
              mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hfr_nn 3))
                (Finset.sum_nonneg fun w₄ _ => mul_nonneg (hCA_nn w₄)
                  (Combinatorics.windowPairCellCount_nonneg _ _))))
    _ = (diagonalGridGrowthFactor (E := E) w *
          ∑ w₁ ∈ Finset.range (w + 1), KD w₁ *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                    CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
          Combinatorics.boundedFactorGridWindow b K (w + 3) := by
        have hstep : ∀ w₁ : ℕ, (KD w₁ *
            ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              ((diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                    CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
                Combinatorics.boundedFactorGridWindow b K (w + 3))) =
            (KD w₁ * ∑ w₂ ∈ Finset.range (w + 1 - w₁),
              diagonalGridGrowthFactor (E := E) w₂ *
                ∑ w₃ ∈ Finset.range (w₂ + 1), (10 * fr ^ 3) *
                  ∑ w₄ ∈ Finset.range (w₂ + 1 - w₃),
                    CA w₄ * Combinatorics.windowPairCellCount (w₃ + 2) (w₄ + 2)) *
              Combinatorics.boundedFactorGridWindow b K (w + 3) := by
          intro w₁
          rw [← Finset.sum_mul]
          ring
        rw [Finset.sum_congr rfl fun w₁ _ => hstep w₁, ← Finset.sum_mul]
        ring

end NormedKoszulConnectionDifferenceContractionGrid

end bgrConversion

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/BackgroundDecomposition/Conversion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/Basic.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le tensorInnerPointwise_smul_left
    tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section NormedScalarHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
private theorem iteratedCovGrad_smul_real (g : SmoothRiemannianMetric I M) (r s j : ℕ) (c : ℝ)
    (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_smul_value (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (x : M) (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

end NormedScalarHelpers


theorem riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroBackgroundRCommCoeffDiff_gridWindow_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
                - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x)
                  ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricDoubleTraceField_window (I := I) (M := M) g₀ 2 hδ₀
  set KD : ℕ → ℝ := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + u)
      (iteratedCovGrad (I := I) g₀ 4 2 u (cometricDoubleTraceField (I := I) g₀ 2))).choose
    with hKD_def
  have hKD_nn : ∀ u, 0 ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + u)
      (iteratedCovGrad (I := I) g₀ 4 2 u
        (cometricDoubleTraceField (I := I) g₀ 2))).choose_spec.1
  have hKD : ∀ u (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) y
          ((iteratedCovGrad (I := I) g₀ 4 2 u
            (cometricDoubleTraceField (I := I) g₀ 2)).toSection y) ≤ KD u := fun u =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + u)
      (iteratedCovGrad (I := I) g₀ 4 2 u
        (cometricDoubleTraceField (I := I) g₀ 2))).choose_spec.2
  set KW : ℕ → ℝ := fun w =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (4 + w)
      (iteratedCovGrad (I := I) g₀ 2 4 w
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀))).choose
    with hKW_def
  have hKW_nn : ∀ w, 0 ≤ KW w := fun w =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (4 + w)
      (iteratedCovGrad (I := I) g₀ 2 4 w
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀))).choose_spec.1
  have hKW : ∀ w (y : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + w) y
          ((iteratedCovGrad (I := I) g₀ 2 4 w
            (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀)).toSection y) ≤ KW w := fun w =>
    (exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (4 + w)
      (iteratedCovGrad (I := I) g₀ 2 4 w
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀))).choose_spec.2
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ u ∈ Finset.range (i + 1), (2 * C2 u + 2 * KD u) *
        ∑ w ∈ Finset.range (i + 1 - u), KW w,
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun u _ => mul_nonneg
        (by have := hC2_nn u; have := hKD_nn u; linarith)
        (Finset.sum_nonneg fun w _ => hKW_nn w)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hdiff : ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
      - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2 - cometricDoubleTraceField
          (I := I) g₀ 2)
        (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀) := by
    rw [operatorFieldComposition_sub_left (I := I) (M := M) g₀ 2 4 2
      (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)
        (cometricDoubleTraceField (I := I) g₀ 2)
      (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀)]
    rw [← bgRCommCoeffField_eq_decomposition (I := I) (M := M) g₀ g₁]
    rw [← movingMetricDoubleTraceField_self_eq (I := I) (M := M) g₀ 2]
    rw [← bgRCommCoeffField_eq_decomposition (I := I) (M := M) g₀ g₀]
  rw [hdiff]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I)
    (M := M) g₀ i 2 4 2
    (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2 - cometricDoubleTraceField
      (I := I) g₀ 2)
    (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀) x) ?_
  have hW_nn : 0 ≤ Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) :=
    Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
  have hAd : ∀ u : ℕ, u ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
          ((iteratedCovGrad (I := I) g₀ 4 2 u
            (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2
              - cometricDoubleTraceField (I := I) g₀ 2)).toSection x) ≤
        (2 * C2 u + 2 * KD u) * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
    intro u hu
    have hsec : (iteratedCovGrad (I := I) g₀ 4 2 u
        (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2
          - cometricDoubleTraceField (I := I) g₀ 2)).toSection x =
        (iteratedCovGrad (I := I) g₀ 4 2 u
          (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)).toSection x -
        (iteratedCovGrad (I := I) g₀ 4 2 u
          (cometricDoubleTraceField (I := I) g₀ 2)).toSection x := by
      rw [sub_eq_add_neg (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)
        (cometricDoubleTraceField (I := I) g₀ 2)]
      rw [iteratedCovGrad_add (I := I) g₀ 4 2 u _ _,
        iteratedCovGrad_neg (I := I) g₀ 4 2 u _, SmoothCcTensor.toSection_add]
      rw [show (((iteratedCovGrad (I := I) g₀ 4 2 u
            (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)).toSection +
          (-(iteratedCovGrad (I := I) g₀ 4 2 u
            (cometricDoubleTraceField (I := I) g₀ 2))).toSection) x) =
          (iteratedCovGrad (I := I) g₀ 4 2 u
            (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)).toSection x +
          (-(iteratedCovGrad (I := I) g₀ 4 2 u
            (cometricDoubleTraceField (I := I) g₀ 2))).toSection x from rfl]
      rw [show ((-(iteratedCovGrad (I := I) g₀ 4 2 u
          (cometricDoubleTraceField (I := I) g₀ 2))).toSection x) =
          -((iteratedCovGrad (I := I) g₀ 4 2 u
            (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) from by
        rw [SmoothCcTensor.toSection_neg]; rfl]
      rw [← sub_eq_add_neg]
    rw [hsec]
    refine le_trans (riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g₀ 4 (2 + u) x _ _) ?_
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
        ((iteratedCovGrad (I := I) g₀ 4 2 u
          (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)).toSection x) ≤
        C2 u * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
      refine le_trans (hC2 g₁ P htie hδ_le hδ0 hbound u (i + 1) (by omega) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hC2_nn u)
      exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega)
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
        ((iteratedCovGrad (I := I) g₀ 4 2 u
          (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) ≤
        KD u * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
            ((iteratedCovGrad (I := I) g₀ 4 2 u
              (cometricDoubleTraceField (I := I) g₀ 2)).toSection x)
          ≤ KD u := hKD u x
        _ = KD u * 1 := by ring
        _ ≤ KD u * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (hKD_nn u)
            exact Combinatorics.one_le_boundedFactorGridWindow b hb_nn (by omega)
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
          ((iteratedCovGrad (I := I) g₀ 4 2 u
            (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2)).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
          ((iteratedCovGrad (I := I) g₀ 4 2 u
            (cometricDoubleTraceField (I := I) g₀ 2)).toSection x)
        ≤ 2 * (C2 u * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) +
            2 * (KD u * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) := by
          linarith [h1, h2]
      _ = (2 * C2 u + 2 * KD u) * Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
          ring
  calc diagonalGridGrowthFactor (E := E) i *
        ∑ u ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + u) x
              ((iteratedCovGrad (I := I) g₀ 4 2 u
                (secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ 2
                  - cometricDoubleTraceField (I := I) g₀ 2)).toSection x) *
            ∑ w ∈ Finset.range (i + 1 - u),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + w) x
                ((iteratedCovGrad (I := I) g₀ 2 4 w
                  (riemannCometricDoubleTraceContraction (I := I) (M := M) g₀)).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1),
            ((2 * C2 u + 2 * KD u) *
              Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) *
            ∑ w ∈ Finset.range (i + 1 - u), KW w := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u hu => ?_) (operatorFieldApplicationGdiag_nonneg (E := E) i)
        rw [Finset.mem_range] at hu
        refine mul_le_mul (hAd u (by omega)) (Finset.sum_le_sum fun w _ => hKW w x)
          (Finset.sum_nonneg fun w _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (4 + w) x _)
          (mul_nonneg (by have := hC2_nn u; have := hKD_nn u; linarith) hW_nn)
    _ = (diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1), (2 * C2 u + 2 * KD u) *
            ∑ w ∈ Finset.range (i + 1 - u), KW w) *
          Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
        have hstep : ∀ u : ℕ, ((2 * C2 u + 2 * KD u) *
            Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) *
            (∑ w ∈ Finset.range (i + 1 - u), KW w) =
            ((2 * C2 u + 2 * KD u) * ∑ w ∈ Finset.range (i + 1 - u), KW w) *
              Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
          intro u
          ring
        rw [Finset.sum_congr rfl fun u _ => hstep u, ← Finset.sum_mul]
        ring


theorem ricciCovariantTermSharpGradKoszulResidualField_metric_difference_jet_norm_sq_le_gridWindow
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricPairTraceOperator_window (I := I) (M := M) g₀ hδ₀
  obtain ⟨CW1, hCW1_nn, hCW1⟩ :=
    koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow (I := I)
      (M := M) g₀ sharpGradKoszulKernelPositivePermutation hδ₀
  obtain ⟨CW2, hCW2_nn, hCW2⟩ :=
    koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow (I := I)
      (M := M) g₀ sharpGradKoszulKernelPositiveKoszulSwapPermutation hδ₀
  obtain ⟨CW3, hCW3_nn, hCW3⟩ :=
    koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow (I := I)
      (M := M) g₀ sharpGradKoszulKernelNegativePermutation hδ₀
  obtain ⟨CW4, hCW4_nn, hCW4⟩ :=
    koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow (I := I)
      (M := M) g₀ sharpGradKoszulKernelNegativeKoszulSwapPermutation hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set CX : ℕ → ℝ := fun w =>
    fr ^ 2 * (4 * CW1 w + 4 * CW2 w + 4 * CW3 w + 4 * CW4 w) with hCX_def
  have hCX_nn : ∀ w, 0 ≤ CX w := fun w => by
    have h1 := hCW1_nn w
    have h2 := hCW2_nn w
    have h3 := hCW3_nn w
    have h4 := hCW4_nn w
    have h5 : (0 : ℝ) ≤ fr ^ 2 := by positivity
    simp only [hCX_def]
    nlinarith
  refine ⟨fun i => 4 * (diagonalGridGrowthFactor (E := E) i *
      ∑ u ∈ Finset.range (i + 1), CPT u *
        ∑ w ∈ Finset.range (i + 1 - u),
          CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3)),
    fun i => by
      refine mul_nonneg (by norm_num)
        (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
          (Finset.sum_nonneg fun u _ => mul_nonneg (hCPT_nn u)
            (Finset.sum_nonneg fun w _ => mul_nonneg (hCX_nn w)
              (Combinatorics.windowPairCellCount_nonneg _ _)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  rw [metricDifferenceCcTensor_eq_ccTensor02Symm (I := I) (M := M) g₀ g₁ P htie]
  rw [sharpGradKoszulResidualField_eq_decomposition (I := I) (M := M) g₀ g₁ P htie]
  have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
      ((2 : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)))))).toSection x =
      (2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)))))).toSection x) := by
    rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (2 : ℝ) _,
      SmoothCcTensor.toSection_smul]
    rfl
  rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (2 : ℝ) _,
    show ((2 : ℝ)) ^ 2 = 4 from by norm_num]
  have hPT : ∀ u : ℕ, u ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
          ((iteratedCovGrad (I := I) g₀ 6 2 u
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) :=
    fun u hu => hCPT g₁ P htie hδ_le hδ0 hbound u (i + 1) (by omega) x
  have hWX : ∀ w : ℕ, w ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w) x
          ((iteratedCovGrad (I := I) g₀ 2 6 w
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                    koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                  (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                    koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))))).toSection x) ≤
        CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3) := by
    intro w hw
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 2 6
      ricciContractionRemainderSlotPerm _ w x]
    rw [show slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)) =
        slotExtend (I := I) (M := M) g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4
          ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))) from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (slotExtend (I := I) (M := M) g₀ 0 4
        ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))) w x) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)) w x) hfr_nn) ?_
    have hsub : (iteratedCovGrad (I := I) g₀ 0 4 w
        ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))).toSection x =
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x -
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x := by
      rw [sub_eq_add_neg (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)]
      rw [iteratedCovGrad_add (I := I) g₀ 0 4 w _ _,
        iteratedCovGrad_neg (I := I) g₀ 0 4 w _, SmoothCcTensor.toSection_add]
      rw [show (((iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection +
          (-(iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))).toSection) x) =
          (iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x +
          (-(iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))).toSection x from rfl]
      rw [show ((-(iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))).toSection x) =
          -((iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x) from by
        rw [SmoothCcTensor.toSection_neg]; rfl]
      rw [← sub_eq_add_neg]
    have h12 : (iteratedCovGrad (I := I) g₀ 0 4 w
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x =
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P)).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 0 4 w _ _, SmoothCcTensor.toSection_add]
      rfl
    have h34 : (iteratedCovGrad (I := I) g₀ 0 4 w
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x =
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P)).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 0 4 w _ _, SmoothCcTensor.toSection_add]
      rfl
    have hA1 := hCW1 g₁ P htie hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelPositivePermutation
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) =
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P from rfl] at hA1
    have hA2 := hCW2 g₁ P htie hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelPositiveKoszulSwapPermutation
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) =
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P from rfl] at hA2
    have hA3 := hCW3 g₁ P htie hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelNegativePermutation
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) =
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P from rfl] at hA3
    have hA4 := hCW4 g₁ P htie hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulKernelNegativeKoszulSwapPermutation
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) =
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P from rfl] at hA4
    calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
          ((iteratedCovGrad (I := I) g₀ 0 4 w
            ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
              (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P))).toSection x))
        ≤ fr * (fr * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfr_nn) hfr_nn
          rw [hsub]
          exact riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g₀ 0 (4 + w) x _ _
      _ ≤ fr * (fr *
          (2 * (2 * (CW1 w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))
              + 2 * (CW2 w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3)))
          + 2 * (2 * (CW3 w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))
              + 2 * (CW4 w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfr_nn) hfr_nn
          have hx12 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
              ((iteratedCovGrad (I := I) g₀ 0 4 w
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x) ≤
              2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
                ((iteratedCovGrad (I := I) g₀ 0 4 w
                  (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P)).toSection x)
              + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
                ((iteratedCovGrad (I := I) g₀ 0 4 w
                  (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P)).toSection x) := by
            rw [h12]
            exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + w) x _ _
          have hx34 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
              ((iteratedCovGrad (I := I) g₀ 0 4 w
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x) ≤
              2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
                ((iteratedCovGrad (I := I) g₀ 0 4 w
                  (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P)).toSection x)
              + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
                ((iteratedCovGrad (I := I) g₀ 0 4 w
                  (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)).toSection x) := by
            rw [h34]
            exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + w) x _ _
          linarith [hA1, hA2, hA3, hA4, hx12, hx34]
      _ = CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3) := by
          simp only [hCX_def]
          ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ i 2 6 2
      (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativeKoszulSwapPermutation P)))) x)
    (by norm_num : (0 : ℝ) ≤ 4)) ?_
  calc (4 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
        ∑ u ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
              ((iteratedCovGrad (I := I) g₀ 6 2 u
                (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) *
            ∑ w ∈ Finset.range (i + 1 - u),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w) x
                ((iteratedCovGrad (I := I) g₀ 2 6 w
                  (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      ((koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositivePermutation P +
                          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelPositiveKoszulSwapPermutation P) -
                        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sharpGradKoszulKernelNegativePermutation P +
                          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁
                            sharpGradKoszulKernelNegativeKoszulSwapPermutation P))))).toSection x))
      ≤ 4 * (diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1),
            (CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1)) *
            ∑ w ∈ Finset.range (i + 1 - u),
              (CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_)
            (operatorFieldApplicationGdiag_nonneg (E := E) i)) (by norm_num)
        rw [Finset.mem_range] at hu
        refine mul_le_mul (hPT u (by omega)) (Finset.sum_le_sum fun w hw => ?_)
          (Finset.sum_nonneg fun w _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + w) x _)
          (mul_nonneg (hCPT_nn u)
            (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _))
        rw [Finset.mem_range] at hw
        exact hWX w (by omega)
    _ ≤ 4 * ((diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1), CPT u *
            ∑ w ∈ Finset.range (i + 1 - u),
              CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) *
          Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun w hw => ?_
        rw [Finset.mem_range] at hu hw
        calc CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) *
              (CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))
            = (CPT u * CX w) *
                (Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3)) := by ring
          _ ≤ (CPT u * CX w) *
                (Combinatorics.windowPairCellCount (u + 1) (w + 3) *
                  Combinatorics.boundedFactorGridWindow b (i + 1)
                    ((u + 1) + (w + 3) - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCPT_nn u) (hCX_nn w))
              exact Combinatorics.boundedFactorGridWindow_mul_le b hb_nn (i + 1) (u + 1)
                (w + 3) (by omega) (by omega)
          _ ≤ (CPT u * CX w) *
                (Combinatorics.windowPairCellCount (u + 1) (w + 3) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCPT_nn u) (hCX_nn w))
              refine mul_le_mul_of_nonneg_left ?_
                (Combinatorics.windowPairCellCount_nonneg _ _)
              exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega)
          _ = CPT u * (CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by ring
    _ = (4 * (diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1), CPT u *
            ∑ w ∈ Finset.range (i + 1 - u),
              CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3))) *
          Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by ring


theorem
    ricciContractionRemainderField_metric_difference_jet_norm_sq_le_gridWindow
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciContractionRemainderField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricPairTraceOperator_window (I := I) (M := M) g₀ hδ₀
  obtain ⟨CWA, hCWA_nn, hCWA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_ricciContractionWeight_boundedFactorGridWindow_le
      (I := I) (M := M) g₀
      (Equiv.swap (1 : Fin 6) 3) hδ₀
  obtain ⟨CWB, hCWB_nn, hCWB⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_ricciContractionWeight_boundedFactorGridWindow_le
      (I := I) (M := M) g₀ ricciContractionWeightBPerm hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set CX : ℕ → ℝ := fun w => fr ^ 2 * (2 * CWA w + 2 * CWB w) with hCX_def
  have hCX_nn : ∀ w, 0 ≤ CX w := fun w => by
    have h1 := hCWA_nn w
    have h2 := hCWB_nn w
    have h3 : (0 : ℝ) ≤ fr ^ 2 := by positivity
    simp only [hCX_def]
    nlinarith
  refine ⟨fun i => (1 / 4 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
      ∑ u ∈ Finset.range (i + 1), CPT u *
        ∑ w ∈ Finset.range (i + 1 - u),
          CX w * Combinatorics.windowPairCellCount (u + 1) (w + 1)),
    fun i => by
      refine mul_nonneg (by norm_num)
        (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
          (Finset.sum_nonneg fun u _ => mul_nonneg (hCPT_nn u)
            (Finset.sum_nonneg fun w _ => mul_nonneg (hCX_nn w)
              (Combinatorics.windowPairCellCount_nonneg _ _)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  rw [metricDifferenceCcTensor_eq_ccTensor02Symm (I := I) (M := M) g₀ g₁ P htie]
  rw [ricciContractionRemainderField_eq_decomposition (I := I) (M := M) g₀ g₁ (ccTensor02Symm (I := I) g₀ P)]
  have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
      ((-(1 / 2) : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
                ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P)))))).toSection
                  x =
      (-(1 / 2) : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
                ricciContractionWeightB (I := I) (M := M) g₀
                  (ccTensor02Symm (I := I) g₀ P)))))).toSection x) := by
    rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (-(1 / 2) : ℝ) _,
      SmoothCcTensor.toSection_smul]
    rfl
  rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (-(1 / 2) : ℝ) _,
    show ((-(1 / 2) : ℝ)) ^ 2 = 1 / 4 from by norm_num]
  have hPT : ∀ u : ℕ, u ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
          ((iteratedCovGrad (I := I) g₀ 6 2 u
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) :=
    fun u hu => hCPT g₁ P htie hδ_le hδ0 hbound u (i + 1) (by omega) x
  have hWX : ∀ w : ℕ, w ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w) x
          ((iteratedCovGrad (I := I) g₀ 2 6 w
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
                  ricciContractionWeightB (I := I) (M := M) g₀
                    (ccTensor02Symm (I := I) g₀ P))))).toSection x) ≤
        CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1) := by
    intro w hw
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 2 6
      ricciContractionRemainderSlotPerm _ w x]
    rw [show slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
          ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P)) =
        slotExtend (I := I) (M := M) g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4
          (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
            ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))) from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (slotExtend (I := I) (M := M) g₀ 0 4
        (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
          ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))) w x) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
          ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P)) w x) hfr_nn) ?_
    have hsplit : (iteratedCovGrad (I := I) g₀ 0 4 w
        (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
          ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection x =
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 0 4 w _ _, SmoothCcTensor.toSection_add]
      rfl
    have hA := hCWA P hδ_le hδ0 hbound w (i + 1) (by omega) x
    have hB := hCWB P hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
      (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
            (ccTensor02Symm (I := I) g₀ P)))) =
        ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) from rfl] at hA
    rw [show (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
      (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 ricciContractionWeightBPerm
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
            (ccTensor02Symm (I := I) g₀ P)))) =
        ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) from rfl] at hB
    calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
          ((iteratedCovGrad (I := I) g₀ 0 4 w
            (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
              ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection x))
        ≤ fr * (fr * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection
                x))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfr_nn) hfr_nn
          rw [hsplit]
          exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + w) x _ _
      _ ≤ fr * (fr * (2 * (CWA w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1))
          + 2 * (CWB w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfr_nn) hfr_nn
          have hnnA := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P))).toSection x)
          linarith [hA, hB]
      _ = CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1) := by
          simp only [hCX_def]
          ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ i 2 6 2
      (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
            ricciContractionWeightB (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P)))) x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
  have hW_nn : 0 ≤ Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) :=
    Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
  calc (1 / 4 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
        ∑ u ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
              ((iteratedCovGrad (I := I) g₀ 6 2 u
                (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) *
            ∑ w ∈ Finset.range (i + 1 - u),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w) x
                ((iteratedCovGrad (I := I) g₀ 2 6 w
                  (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (ricciContractionWeightA (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ P) +
                        ricciContractionWeightB (I := I) (M := M) g₀
                          (ccTensor02Symm (I := I) g₀ P))))).toSection x))
      ≤ (1 / 4 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1),
            (CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1)) *
            ∑ w ∈ Finset.range (i + 1 - u),
              (CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_)
            (operatorFieldApplicationGdiag_nonneg (E := E) i)) (by norm_num)
        rw [Finset.mem_range] at hu
        refine mul_le_mul (hPT u (by omega)) (Finset.sum_le_sum fun w hw => ?_)
          (Finset.sum_nonneg fun w _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + w) x _)
          (mul_nonneg (hCPT_nn u)
            (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _))
        rw [Finset.mem_range] at hw
        exact hWX w (by omega)
    _ ≤ (1 / 4 : ℝ) * ((diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1), CPT u *
            ∑ w ∈ Finset.range (i + 1 - u),
              CX w * Combinatorics.windowPairCellCount (u + 1) (w + 1)) *
          Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun w hw => ?_
        rw [Finset.mem_range] at hu hw
        calc CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) *
              (CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1))
            = (CPT u * CX w) *
                (Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (w + 1)) := by ring
          _ ≤ (CPT u * CX w) *
                (Combinatorics.windowPairCellCount (u + 1) (w + 1) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) ((u + 1) + (w + 1) - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCPT_nn u) (hCX_nn w))
              exact Combinatorics.boundedFactorGridWindow_mul_le b hb_nn (i + 1) (u + 1)
                (w + 1) (by omega) (by omega)
          _ ≤ (CPT u * CX w) *
                (Combinatorics.windowPairCellCount (u + 1) (w + 1) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCPT_nn u) (hCX_nn w))
              refine mul_le_mul_of_nonneg_left ?_
                (Combinatorics.windowPairCellCount_nonneg _ _)
              exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega)
          _ = CPT u * (CX w * Combinatorics.windowPairCellCount (u + 1) (w + 1)) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by ring
    _ = ((1 / 4 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1), CPT u *
            ∑ w ∈ Finset.range (i + 1 - u),
              CX w * Combinatorics.windowPairCellCount (u + 1) (w + 1))) *
          Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem operatorFieldComposition_smul_left_local (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (k : ℝ) (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g a b) :
    ccOperatorFieldComp (I := I) (M := M) g a b c (k • Φ) W =
      k • ccOperatorFieldComp (I := I) (M := M) g a b c Φ W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((k • ccOperatorFieldComp (I := I) (M := M) g a b c Φ W).toSection x) =
      k • (ccOperatorFieldComp (I := I) (M := M) g a b c Φ W).toSection x from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [operatorFieldComposition_toSection, operatorFieldComposition_toSection]
  rw [show ((k • Φ).toSection x : TensorRSSpace b c I x) = k • Φ.toSection x from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [ContinuousLinearMap.smul_comp]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
@[simp] private theorem operatorFieldComposition_ccSlotSwapField_involutive (g : SmoothRiemannianMetric I M)
    (C : SmoothCcTensor g 2 2) :
    ccOperatorFieldComp (I := I) (M := M) g 2 2 2
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C (ccInputSlotSwapField (I := I) (M := M) g))
        (ccInputSlotSwapField (I := I) (M := M) g) = C := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection, operatorFieldComposition_toSection]
  apply ContinuousLinearMap.ext
  intro D
  simp only [ContinuousLinearMap.comp_apply]
  refine congrArg _ ?_
  change inputSlotSwapFib (I := I) (M := M) x (inputSlotSwapFib (I := I) (M := M) x D) = D
  rw [slotSwapFib_apply, slotSwapFib_apply, Tensor0SSpace.toModel_ofModel]
  rw [show ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel (𝕜 := ℝ) D)) = Tensor0SSpace.toModel (𝕜 := ℝ) D from by
    ext m
    simp only [ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext i
    exact congrArg m (Equiv.swap_apply_self (0 : Fin 2) 1 i)]
  exact Tensor0SSpace.ofModel_toModel D


theorem backgroundRicciCommutatorDiffDecompositionRemainderField_input_symm_jet_norm_sq_le_gridWindow
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀
                  g₁))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroBackgroundRCommCoeffDiff_gridWindow_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    ricciCovariantTermSharpGradKoszulResidualField_metric_difference_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    ricciContractionRemainderField_metric_difference_jet_norm_sq_le_gridWindow
      (I := I) (M := M) g₀ hδ₀
  have hSW_ex : ∀ q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 2 q
          (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) ≤ c := fun q =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + q)
      (iteratedCovGrad (I := I) g₀ 2 2 q (ccInputSlotSwapField (I := I) (M := M) g₀))
  choose SW hSW_nn hSW using hSW_ex
  set CB : ℕ → ℝ := fun n => 4 * C₁ n + 4 * C₂ n + 2 * C₃ n with hCB_def
  have hCB_nn : ∀ n, 0 ≤ CB n := by
    intro n
    have h1 := hC₁_nn n
    have h2 := hC₂_nn n
    have h3 := hC₃_nn n
    simp only [hCB_def]
    linarith
  refine ⟨fun i => (1 / 2 : ℝ) * CB i +
      (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), CB i') *
        (∑ l ∈ Finset.range (i + 1), SW l)), ?_, ?_⟩
  · intro i
    have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), CB i' := Finset.sum_nonneg fun i' _ => hCB_nn i'
    have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l := Finset.sum_nonneg fun l _ => hSW_nn l
    have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h1 : 0 ≤ CB i := hCB_nn i
    positivity
  · intro g₁ P htie δ hδ_le hδ0 hbound i x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
    have hb_nn : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set W : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hW_def
    have hW_nn : 0 ≤ W := Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
    set BD : SmoothCcTensor g₀ 2 2 :=
      (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
          - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
        + (1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
            (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁)
        - ricciContractionRemainderField (I := I) (M := M) g₀ g₁
            (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁) with hBD_def
    have hB : ∀ n : ℕ, n ≤ i →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n BD).toSection x) ≤
        CB n * W := by
      intro n hn
      have hwin : Combinatorics.boundedFactorGridWindow b (n + 1) (n + 3) ≤ W := by
        rw [hW_def]
        exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (by omega) (by omega)
      have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
              - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x) ≤
          C₁ n * W :=
        le_trans (hC₁ g₁ P htie hδ_le hδ0 hbound n x)
          (mul_le_mul_of_nonneg_left hwin (hC₁_nn n))
      have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
              (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C₂ n * W :=
        le_trans (hC₂ g₁ P htie hδ_le hδ0 hbound n x)
          (mul_le_mul_of_nonneg_left hwin (hC₂_nn n))
      have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciContractionRemainderField (I := I) (M := M) g₀ g₁
              (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C₃ n * W :=
        le_trans (hC₃ g₁ P htie hδ_le hδ0 hbound n x)
          (mul_le_mul_of_nonneg_left hwin (hC₃_nn n))
      have h2' : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            ((1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
              (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C₂ n * W := by
        rw [iteratedCovGrad_smul_real,
          show ((1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 n
              (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x =
            (1 / 2 : ℝ) • (iteratedCovGrad (I := I) g₀ 2 2 n
              (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x from by
            rw [SmoothCcTensor.toSection_smul]; rfl,
          riemannianFiberNormSq_smul_value,
          show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
        have hnn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
              (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x)
        linarith [h2]
      have hsplit : (iteratedCovGrad (I := I) g₀ 2 2 n BD).toSection x =
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
              - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x
          + (iteratedCovGrad (I := I) g₀ 2 2 n
              ((1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x)
          - (iteratedCovGrad (I := I) g₀ 2 2 n
              (ricciContractionRemainderField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x := by
        rw [hBD_def, iteratedCovGrad_sub, iteratedCovGrad_add,
          SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add]
        rfl
      rw [hsplit]
      have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
            - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 n
            ((1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
              (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x)
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciContractionRemainderField (I := I) (M := M) g₀ g₁
            (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x)
      have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + n) x
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
            - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x)
        ((iteratedCovGrad (I := I) g₀ 2 2 n
          ((1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
            (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))).toSection x)
      have hCBW : CB n * W = 4 * (C₁ n * W) + 4 * (C₂ n * W) + 2 * (C₃ n * W) := by
        simp only [hCB_def]
        ring
      refine le_trans hsub ?_
      rw [hCBW]
      linarith [hadd, h1, h2', h3]
    have hsubject : ccInputSlotSymm (I := I) (M := M) g₀
        (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁) =
        (1 / 2 : ℝ) • (BD
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
            (ccInputSlotSwapField (I := I) (M := M) g₀)) := by
      rw [show ccInputSlotSymm (I := I) (M := M) g₀
          (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁) =
          (1 / 2 : ℝ) • (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁
            + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀)) from rfl]
      refine congrArg (fun t => (1 / 2 : ℝ) • t) ?_
      rw [hBD_def]
      rw [show backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₁ =
          ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
                - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
              (ccInputSlotSwapField (I := I) (M := M) g₀)
            + (1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁)
            - ricciContractionRemainderField (I := I) (M := M) g₀ g₁
                (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁) from rfl]
      simp only [operatorFieldComposition_sub_left, operatorFieldComposition_add_left, operatorFieldComposition_smul_left_local,
        operatorFieldComposition_ccSlotSwapField_involutive]
      abel
    rw [hsubject]
    have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
        ((1 / 2 : ℝ) • (BD
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
            (ccInputSlotSwapField (I := I) (M := M) g₀)))).toSection x =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (BD
            + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) := by
      rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
        SmoothCcTensor.toSection_smul]
      rfl
    rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have hsplit2 : (iteratedCovGrad (I := I) g₀ 2 2 i
        (BD
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x =
        (iteratedCovGrad (I := I) g₀ 2 2 i BD).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
      rfl
    rw [hsplit2]
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
    have hQi : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i BD).toSection x) ≤ CB i * W :=
      hB i (le_refl i)
    have hApp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), CB i') *
          ((∑ l ∈ Finset.range (i + 1), SW l) * W)) := by
      refine le_trans
        (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
        (I := I) (M := M) g₀ i 2 2 2 BD
        (ccInputSlotSwapField (I := I) (M := M) g₀) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      have hswapsum : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), SW l := by
        refine le_trans (Finset.sum_le_sum fun l _ => hSW l x) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) ?_
        exact fun l _ _ => hSW_nn l
      have hBi' := hB i' (by omega)
      have hswap_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i') x
              ((iteratedCovGrad (I := I) g₀ 2 2 i' BD).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 2 2 l
                  (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)
          ≤ (CB i' * W) * (∑ l ∈ Finset.range (i + 1), SW l) :=
            mul_le_mul hBi' hswapsum hswap_nn (mul_nonneg (hCB_nn i') hW_nn)
        _ = CB i' * ((∑ l ∈ Finset.range (i + 1), SW l) * W) := by ring
    calc (1 / 4 : ℝ) * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i BD).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 BD
                (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x))
        ≤ (1 / 4 : ℝ) * (2 * (CB i * W)
            + 2 * (diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), CB i') *
              ((∑ l ∈ Finset.range (i + 1), SW l) * W)))) := by
          nlinarith only [hQi, hApp]
      _ = ((1 / 2 : ℝ) * CB i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), CB i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) * W := by ring

section qCommConversion

section NormedQCommConversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable (g₀ g₁ : SmoothRiemannianMetric I M)

omit [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma toModel_vec3_slot1_sum_smul (_x : M)
    (Zm : Tensor0SModel 3 ℝ E) (d : ℕ) (t : Fin d → ℝ) (u : Fin d → E) (a b : E) :
    Zm ![a, ∑ c, t c • u c, b] = ∑ c, t c * Zm ![a, u c, b] := by
  classical
  have h1 : ∀ v : E, (![a, v, b] : Fin 3 → E) = Function.update ![a, (0 : E), b] 1 v := by
    intro v
    funext k
    fin_cases k <;> simp [Function.update]
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update ![a, (0 : E), b] 1 (∑ c ∈ ss, t c • u c)) =
        ∑ c ∈ ss, t c * Zm (Function.update ![a, (0 : E), b] 1 (u c)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : ℝ) • (0 : E)) from (zero_smul ℝ (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a' ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  have h2 := hgen Finset.univ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h1 (u c)]

private def sigmaQ1 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![5, 4, 0, 3, 1, 2] : Fin 6 → Fin 6) i,
   fun i => (![2, 4, 5, 3, 1, 0] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

private def sigmaQ2 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![5, 2, 0, 3, 1, 4] : Fin 6 → Fin 6) i,
   fun i => (![2, 4, 1, 3, 5, 0] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

omit [SigmaCompactSpace M] in
private lemma qCommContractionWeights_unitModel_eq_kernel (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (p q v0 v1 : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P) x
        ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q v0 v1 := by
  classical
  have hM1 : unitModel (I := I) (M := M) g₀ 4
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (v0 : E)] := by
    rw [show koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sigmaQ1
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) from rfl]
    rw [koszulConnectionDifferenceContractionWeight_unitModel (I := I) (M := M) g₀ g₁ sigmaQ1 P x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ1 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ1 1)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ1 2))] =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
          ![(q : E), (p : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ1 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ1 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ1 5))] =
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
          ![(v1 : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (v0 : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    rw [h1, h2]
    congr 1
    have h12 := connectionDifferenceLowered_unitModel_value (I := I) (M := M) g₀ g₁ x
      ![q, p, smoothOrthoFrame (I := I) g₀ x e x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h12
    exact h12
  have hM2 : unitModel (I := I) (M := M) g₀ 4
      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (p : E)] := by
    rw [show koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sigmaQ2
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) from rfl]
    rw [koszulConnectionDifferenceContractionWeight_unitModel (I := I) (M := M) g₀ g₁ sigmaQ2 P x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ2 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ2 1)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ2 2))] =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x
          ![(q : E), (v0 : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ2 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ2 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E) (sigmaQ2 5))] =
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
          ![(v1 : E),
            ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (p : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    rw [h1, h2]
    congr 1
    have h12 := connectionDifferenceLowered_unitModel_value (I := I) (M := M) g₀ g₁ x
      ![q, v0, smoothOrthoFrame (I := I) g₀ x e x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h12
    exact h12
  have hexp : ∀ r s : TangentSpace I x,
      ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s : TangentSpace I x) : E) =
        ∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)
            (smoothOrthoFrame (I := I) g₀ x e x) •
          ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) := by
    intro r s
    rw [show (∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)
          (smoothOrthoFrame (I := I) g₀ x e x) •
        ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)) =
        ((∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)
            (smoothOrthoFrame (I := I) g₀ x e x) •
          smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E) from rfl]
    conv_lhs => rw [orthoFrame_expansion_at_center (I := I) (M := M) g₀ x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s)]
  have hT1 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p) v0) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (v0 : E)] := by
    rw [← koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p) v0 v1]
    conv_lhs => rw [hexp q p]
    exact toModel_vec3_slot1_sum_smul (E := E) x
      (unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x)
      (Module.finrank ℝ E)
      (fun e => g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q p)
        (smoothOrthoFrame (I := I) g₀ x e x))
      (fun e => ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E))
      ((v1 : TangentSpace I x) : E) ((v0 : TangentSpace I x) : E)
  have hT2 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) p) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
            (smoothOrthoFrame (I := I) g₀ x e x) *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![(v1 : E),
              ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
              (p : E)] := by
    rw [← koszulCovecCc_unitModel_eq_connectionDifference_g1_inner (I := I) (M := M) g₀ g₁ P htie x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0) p v1]
    conv_lhs => rw [hexp q v0]
    exact toModel_vec3_slot1_sum_smul (E := E) x
      (unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x)
      (Module.finrank ℝ E)
      (fun e => g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q v0)
        (smoothOrthoFrame (I := I) g₀ x e x))
      (fun e => ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E))
      ((v1 : TangentSpace I x) : E) ((p : TangentSpace I x) : E)
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_sub (I := I) (M := M) g₀ 4
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P)
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P) x]
  rw [sub_apply]
  rw [hM1, hM2]
  rw [connectionDifferenceAACommKernelBilin_apply (I := I) g₀ g₁ x p q v0 v1]
  rw [hT1, hT2]

omit [SigmaCompactSpace M] in
private lemma ricciOrderZeroAACommCoeffField_eq_decomposition (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) :
    ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 2 2 x
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  rw [secondMetricPairTraceOperator_apply_toModel (I := I) (M := M) g₀ g₁
    (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
      koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁).toSection x) D) =
      connectionDifferenceAACommBiContrFib (I := I) g₀ g₁ x D from rfl]
  rw [connectionDifferenceAACommBiContrFib_toModel (I := I) g₀ g₁ x D v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hq := qCommContractionWeights_unitModel_eq_kernel
    (I := I) (M := M) g₀ g₁ P htie x
    (smoothOrthoFrame (I := I) g₁ x a x)
    (smoothOrthoFrame (I := I) g₁ x b x) (v 0) (v 1)
  have hmul := congrArg (fun z : Real =>
    D.toModel ![(smoothOrthoFrame (I := I) g₁ x a x : E),
      (smoothOrthoFrame (I := I) g₁ x b x : E)] * z) hq
  with_unfolding_all
    exact hmul.symm

lemma exists_riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroAACommCoeffField_window
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricPairTraceOperator_window (I := I) (M := M) g₀ hδ₀
  obtain ⟨CW1, hCW1_nn, hCW1⟩ :=
    koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow (I := I)
      (M := M) g₀ sigmaQ1 hδ₀
  obtain ⟨CW2, hCW2_nn, hCW2⟩ :=
    koszulConnectionDifferenceContractionWeight_jet_norm_sq_le_gridWindow (I := I)
      (M := M) g₀ sigmaQ2 hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set CX : ℕ → ℝ := fun w => fr ^ 2 * (2 * CW1 w + 2 * CW2 w) with hCX_def
  have hCX_nn : ∀ w, 0 ≤ CX w := fun w => by
    have h1 := hCW1_nn w
    have h2 := hCW2_nn w
    have h5 : (0 : ℝ) ≤ fr ^ 2 := by positivity
    simp only [hCX_def]
    nlinarith
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ u ∈ Finset.range (i + 1), CPT u *
        ∑ w ∈ Finset.range (i + 1 - u),
          CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun u _ => mul_nonneg (hCPT_nn u)
        (Finset.sum_nonneg fun w _ => mul_nonneg (hCX_nn w)
          (Combinatorics.windowPairCellCount_nonneg _ _))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  rw [ricciOrderZeroAACommCoeffField_eq_decomposition (I := I) (M := M) g₀ g₁ P htie]
  have hPT : ∀ u : ℕ, u ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
          ((iteratedCovGrad (I := I) g₀ 6 2 u
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) :=
    fun u hu => hCPT g₁ P htie hδ_le hδ0 hbound u (i + 1) (by omega) x
  have hWX : ∀ w : ℕ, w ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w) x
          ((iteratedCovGrad (I := I) g₀ 2 6 w
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
                  koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)))).toSection x) ≤
        CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3) := by
    intro w hw
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 2 6
      ricciContractionRemainderSlotPerm _ w x]
    rw [show slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P) =
        slotExtend (I := I) (M := M) g₀ 1 5 (slotExtend (I := I) (M := M) g₀ 0 4
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
            koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)) from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (slotExtend (I := I) (M := M) g₀ 0 4
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)) w x) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P) w x) hfr_nn) ?_
    have hsub : (iteratedCovGrad (I := I) g₀ 0 4 w
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)).toSection x =
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P)).toSection x -
        (iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)).toSection x := by
      rw [sub_eq_add_neg (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P)
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)]
      rw [iteratedCovGrad_add (I := I) g₀ 0 4 w _ _,
        iteratedCovGrad_neg (I := I) g₀ 0 4 w _, SmoothCcTensor.toSection_add]
      rw [show (((iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P)).toSection +
          (-(iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P))).toSection) x) =
          (iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P)).toSection x +
          (-(iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P))).toSection x from rfl]
      rw [show ((-(iteratedCovGrad (I := I) g₀ 0 4 w
          (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P))).toSection x) =
          -((iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)).toSection x) from by
        rw [SmoothCcTensor.toSection_neg]; rfl]
      rw [← sub_eq_add_neg]
    have hA1 := hCW1 g₁ P htie hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sigmaQ1
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) =
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P from rfl] at hA1
    have hA2 := hCW2 g₁ P htie hδ_le hδ0 hbound w (i + 1) (by omega) x
    rw [show ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sigmaQ2
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovecCc (I := I) g₀ P))
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))) =
        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P from rfl] at hA2
    calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
          ((iteratedCovGrad (I := I) g₀ 0 4 w
            (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
              koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)).toSection x))
        ≤ fr * (fr * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P)).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 4 w
              (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P)).toSection x))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfr_nn) hfr_nn
          rw [hsub]
          exact riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g₀ 0 (4 + w) x _ _
      _ ≤ fr * (fr *
          (2 * (CW1 w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))
            + 2 * (CW2 w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfr_nn) hfr_nn
          linarith [hA1, hA2]
      _ = CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3) := by
          simp only [hCX_def]
          ring
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I)
    (M := M) g₀ i 2 6 2 (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
          koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ2 P))) x) ?_
  calc diagonalGridGrowthFactor (E := E) i *
        ∑ u ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + u) x
              ((iteratedCovGrad (I := I) g₀ 6 2 u
                (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) *
            ∑ w ∈ Finset.range (i + 1 - u),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + w) x
                ((iteratedCovGrad (I := I) g₀ 2 6 w
                  (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁ sigmaQ1 P -
                        koszulConnectionDifferenceContractionWeight (I := I) (M := M) g₀ g₁
                          sigmaQ2 P)))).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1),
            (CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1)) *
            ∑ w ∈ Finset.range (i + 1 - u),
              (CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_)
          (operatorFieldApplicationGdiag_nonneg (E := E) i)
        rw [Finset.mem_range] at hu
        refine mul_le_mul (hPT u (by omega)) (Finset.sum_le_sum fun w hw => ?_)
          (Finset.sum_nonneg fun w _ =>
            riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + w) x _)
          (mul_nonneg (hCPT_nn u)
            (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _))
        rw [Finset.mem_range] at hw
        exact hWX w (by omega)
    _ ≤ (diagonalGridGrowthFactor (E := E) i *
          ∑ u ∈ Finset.range (i + 1), CPT u *
            ∑ w ∈ Finset.range (i + 1 - u),
              CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) *
          Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun w hw => ?_
        rw [Finset.mem_range] at hu hw
        calc CPT u * Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) *
              (CX w * Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3))
            = (CPT u * CX w) *
                (Combinatorics.boundedFactorGridWindow b (i + 1) (u + 1) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (w + 3)) := by ring
          _ ≤ (CPT u * CX w) *
                (Combinatorics.windowPairCellCount (u + 1) (w + 3) *
                  Combinatorics.boundedFactorGridWindow b (i + 1)
                    ((u + 1) + (w + 3) - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCPT_nn u) (hCX_nn w))
              exact Combinatorics.boundedFactorGridWindow_mul_le b hb_nn (i + 1) (u + 1)
                (w + 3) (by omega) (by omega)
          _ ≤ (CPT u * CX w) *
                (Combinatorics.windowPairCellCount (u + 1) (w + 3) *
                  Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3)) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCPT_nn u) (hCX_nn w))
              refine mul_le_mul_of_nonneg_left ?_
                (Combinatorics.windowPairCellCount_nonneg _ _)
              exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega)
          _ = CPT u * (CX w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) := by ring

end NormedQCommConversion

end qCommConversion

section NormedAACommInputSymmetrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


theorem ricciOrderZeroAACommCoeffField_input_symm_jet_norm_sq_le_gridWindow
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨Cq, hCq_nn, hCq⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroAACommCoeffField_window (I := I)
      (M := M) g₀ hδ₀
  have hSW_ex : ∀ q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 2 q
          (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) ≤ c := fun q =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + q)
      (iteratedCovGrad (I := I) g₀ 2 2 q (ccInputSlotSwapField (I := I) (M := M) g₀))
  choose SW hSW_nn hSW using hSW_ex
  refine ⟨fun i => (1 / 2 : ℝ) * Cq i +
      (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), Cq i') *
        (∑ l ∈ Finset.range (i + 1), SW l)), ?_, ?_⟩
  · intro i
    have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), Cq i' := Finset.sum_nonneg fun i' _ => hCq_nn i'
    have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l := Finset.sum_nonneg fun l _ => hSW_nn l
    have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h1 : 0 ≤ Cq i := hCq_nn i
    positivity
  · intro g₁ P htie δ hδ_le hδ0 hbound i x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
    have hb_nn : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set W : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hW_def
    have hW_nn : 0 ≤ W := Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
    have hQ : ∀ n : ℕ, n ≤ i →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
        Cq n * W := by
      intro n hn
      refine le_trans (hCq g₁ P htie hδ_le hδ0 hbound n x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCq_nn n)
      rw [hW_def]
      exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (by omega) (by omega)
    have hsubject : ccInputSlotSymm (I := I) (M := M) g₀
        (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁) =
        (1 / 2 : ℝ) • (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀)) := rfl
    rw [hsubject]
    have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
        ((1 / 2 : ℝ) • (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀)))).toSection x =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁
            + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) := by
      rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
        SmoothCcTensor.toSection_smul]
      rfl
    rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have hsplit : (iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁
          + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x =
        (iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
              (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
      rfl
    rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
    have hQi : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)).toSection x) ≤
        Cq i * W :=
      hQ i (le_refl i)
    have hApp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), Cq i') *
          ((∑ l ∈ Finset.range (i + 1), SW l) * W)) := by
      refine le_trans
        (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
        (I := I) (M := M) g₀ i 2 2 2
        (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
        (ccInputSlotSwapField (I := I) (M := M) g₀) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      have hswapsum : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), SW l := by
        refine le_trans (Finset.sum_le_sum fun l _ => hSW l x) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) ?_
        exact fun l _ _ => hSW_nn l
      have hQi' := hQ i' (by omega)
      have hswap_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i') x
              ((iteratedCovGrad (I := I) g₀ 2 2 i'
                (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 2 2 l
                  (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)
          ≤ (Cq i' * W) * (∑ l ∈ Finset.range (i + 1), SW l) :=
            mul_le_mul hQi' hswapsum hswap_nn (mul_nonneg (hCq_nn i') hW_nn)
        _ = Cq i' * ((∑ l ∈ Finset.range (i + 1), SW l) * W) := by ring
    calc (1 / 4 : ℝ) * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
                (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀ g₁)
                (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x))
        ≤ (1 / 4 : ℝ) * (2 * (Cq i * W)
            + 2 * (diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), Cq i') *
              ((∑ l ∈ Finset.range (i + 1), SW l) * W)))) := by
          nlinarith only [hQi, hApp]
      _ = ((1 / 2 : ℝ) * Cq i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), Cq i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) * W := by ring

end NormedAACommInputSymmetrization


open DifferentialGeometry.Integral.DivergenceTheorem

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp
    (g₀ g₁ : SmoothRiemannianMetric I M) (G : SmoothCcTensor g₀ 0 4)
    (σ : Equiv.Perm (Fin 4)) :
    decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G σ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ) G))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 2 2 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [secondMetricPairTraceOperator_apply_toModel (I := I) (M := M) g₀ g₁
    (domDomCongrSection (I := I) g₀
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ) G) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G σ).toSection x) D) =
      curvatureDecompositionMonomialOrthonormalFrameBiContraction (I := I) (M := M) g₁
        (ccTensorRank4EvalAtUnitZeroSec (I := I) (M := M) g₀ G) σ x D from rfl]
  rw [curvatureDecompositionMonomialOrthonormalFrameBiContraction,
    decompositionKernelContractionMonomialFibFixedFrame_toModel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine congrArg₂ (· * ·) rfl ?_
  rw [domDomCongrSection_unitModel (I := I) g₀
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ) G x,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [show unitModel (I := I) (M := M) g₀ 4 G x =
      Tensor0SSpace.toModel (𝕜 := ℝ)
        (ccTensorRank4EvalAtUnitZeroSec (I := I) (M := M) g₀ G x) from rfl]
  refine congrArg _ ?_
  funext j
  rw [show ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ) j) =
      ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) (σ j)) from rfl]
  have hcons : ∀ k : Fin 4,
      (Fin.cons ((smoothOrthoFrame (I := I) g₁ x a x : TangentSpace I x) : E)
        (Fin.cons ((smoothOrthoFrame (I := I) g₁ x b x : TangentSpace I x) : E) v) :
          Fin 4 → E) k =
      (![v 0, v 1, (smoothOrthoFrame (I := I) g₁ x a x : E),
        (smoothOrthoFrame (I := I) g₁ x b x : E)] : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) k) := by
    intro k
    fin_cases k <;>
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;> rfl
  exact hcons (σ j)

private theorem exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionMonomialField_window
    (g₀ : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 4)) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                σ)).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_movingMetricPairTraceOperator_window (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ n ∈ Finset.range (i + 1), CPT n * ∑ l ∈ Finset.range (i + 1 - n), fr ^ 2,
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun n _ => mul_nonneg (hCPT_nn n)
        (Finset.sum_nonneg fun l _ => by positivity)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  rw [decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp (I := I) (M := M) g₀ g₁
    (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P)) σ]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 2 6 2 (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (domDomCongrSection (I := I) g₀
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))))) x) ?_
  have hPT : ∀ n : ℕ, n ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 6 2 n
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CPT n * Combinatorics.boundedFactorGridWindow b (i + 2) (n + 1) :=
    fun n hn => hCPT g₁ P htie hδ_le hδ0 hbound n (i + 2) (by omega) x
  have hWb : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (domDomCongrSection (I := I) g₀
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                  (iteratedCovGrad (I := I) g₀ 0 2 2
                    (ccTensor02Symm (I := I) (M := M) g₀ P)))))).toSection x) ≤
        fr ^ 2 * b (2 + l) := by
    intro l
    rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq (I := I) (M := M) g₀ 2 6
      ricciContractionRemainderSlotPerm _ l x]
    rw [show slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (domDomCongrSection (I := I) g₀
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))) =
        slotExtend (I := I) (M := M) g₀ 1 5
          (slotExtend (I := I) (M := M) g₀ 0 4
            (domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))))
        from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5 _ l x) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4 _ l x) hfr_nn) ?_
    rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
      (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P)) l x]
    rw [riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 2 l
      (ccTensor02Symm (I := I) (M := M) g₀ P) x]
    have hsymm := riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_pointwise (I := I) (M := M) g₀ P (2 + l) x
    have hstep : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + l)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (2 + l)
          (ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) ≤ b (2 + l) := hsymm
    calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (2 + l)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (2 + l)
              (ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x))
        ≤ fr * (fr * b (2 + l)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstep hfr_nn) hfr_nn
      _ = fr ^ 2 * b (2 + l) := by ring
  have hterm : ∀ n ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 6 2 n
            (secondMetricPairTraceOperator (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - n),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 6 l
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (domDomCongrSection (I := I) g₀
                    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                    (iteratedCovGrad (I := I) g₀ 0 2 2
                      (ccTensor02Symm (I := I) (M := M) g₀ P)))))).toSection x) ≤
      (CPT n * ∑ l ∈ Finset.range (i + 1 - n), fr ^ 2) *
        Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hn' : n ≤ i := by omega
    have hsumW : (∑ l ∈ Finset.range (i + 1 - n),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (domDomCongrSection (I := I) g₀
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                  (iteratedCovGrad (I := I) g₀ 0 2 2
                    (ccTensor02Symm (I := I) (M := M) g₀ P)))))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - n), fr ^ 2 * b (2 + l) :=
      Finset.sum_le_sum (fun l _ => hWb l)
    have hW_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - n),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 ricciContractionRemainderSlotPerm
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (domDomCongrSection (I := I) g₀
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ)
                  (iteratedCovGrad (I := I) g₀ 0 2 2
                    (ccTensor02Symm (I := I) (M := M) g₀ P)))))).toSection x) :=
      Finset.sum_nonneg (fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
    refine le_trans (mul_le_mul (hPT n hn') hsumW hW_nn
      (mul_nonneg (hCPT_nn n)
        (Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _))) ?_
    rw [Finset.mul_sum]
    rw [show (CPT n * ∑ l ∈ Finset.range (i + 1 - n), fr ^ 2) *
        Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) =
        ∑ l ∈ Finset.range (i + 1 - n),
          CPT n * fr ^ 2 * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum (fun l hl => ?_)
    rw [Finset.mem_range] at hl
    have habsorb : b (2 + l) * Combinatorics.boundedFactorGridWindow b (i + 2) (n + 1) ≤
        Combinatorics.boundedFactorGridWindow b (i + 2) ((n + 1) + (2 + l)) :=
      Combinatorics.single_factor_mul_boundedFactorGridWindow_le b hb_nn
        (by omega) (by omega)
    have hmono : Combinatorics.boundedFactorGridWindow b (i + 2) ((n + 1) + (2 + l)) ≤
        Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
      Combinatorics.boundedFactorGridWindow_mono b hb_nn (le_refl _) (by omega)
    calc CPT n * Combinatorics.boundedFactorGridWindow b (i + 2) (n + 1) *
            (fr ^ 2 * b (2 + l))
        = (CPT n * fr ^ 2) *
            (b (2 + l) * Combinatorics.boundedFactorGridWindow b (i + 2) (n + 1)) := by
          ring
      _ ≤ (CPT n * fr ^ 2) *
            Combinatorics.boundedFactorGridWindow b (i + 2) ((n + 1) + (2 + l)) :=
          mul_le_mul_of_nonneg_left habsorb
            (mul_nonneg (hCPT_nn n) (by positivity))
      _ ≤ (CPT n * fr ^ 2) *
            Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
          mul_le_mul_of_nonneg_left hmono
            (mul_nonneg (hCPT_nn n) (by positivity))
      _ = CPT n * fr ^ 2 * Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) := by
          ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)

private lemma quarter_four_term_bound
    {z z123 z12 z1 z2 z3 z4 c1 c2 c3 c4 w : ℝ}
    (h1 : z1 ≤ c1 * w) (h2 : z2 ≤ c2 * w)
    (h3 : z3 ≤ c3 * w) (h4 : z4 ≤ c4 * w)
    (hs1 : z ≤ 2 * z123 + 2 * z4)
    (hs2 : z123 ≤ 2 * z12 + 2 * z3)
    (hs3 : z12 ≤ 2 * z1 + 2 * z2)
    (hw : 0 ≤ w) (hc4 : 0 ≤ c4) :
    (1 / 4 : ℝ) * z ≤ (2 * c1 + 2 * c2 + c3 + c4) * w := by
  nlinarith

private theorem exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionField_window
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
                (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨C1, hC1_nn, hC1⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionMonomialField_window (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 2) hδ₀
  obtain ⟨C2, hC2_nn, hC2⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionMonomialField_window (I := I) (M := M) g₀
      (Equiv.swap (1 : Fin 4) 3) hδ₀
  obtain ⟨C3, hC3_nn, hC3⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionMonomialField_window (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionMonomialField_window (I := I) (M := M) g₀
      (1 : Equiv.Perm (Fin 4)) hδ₀
  refine ⟨fun i => 2 * C1 i + 2 * C2 i + C3 i + C4 i,
    fun i => by
      have := hC1_nn i; have := hC2_nn i; have := hC3_nn i; have := hC4_nn i; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb_nn : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set G : SmoothCcTensor g₀ 0 4 :=
    iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P) with hG_def
  set m1 := decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G
    (Equiv.swap (0 : Fin 4) 2) with hm1_def
  set m2 := decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G
    (Equiv.swap (1 : Fin 4) 3) with hm2_def
  set m3 := decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) with hm3_def
  set m4 := decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G
    (1 : Equiv.Perm (Fin 4)) with hm4_def
  have hker : decompositionKernelContractionField (I := I) (M := M) g₀ g₁ G
      (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 =
      (1 / 2 : ℝ) • (m1 + m2 - m3 - m4) := rfl
  have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
      ((1 / 2 : ℝ) • (m1 + m2 - m3 - m4))).toSection x =
      (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
        (m1 + m2 - m3 - m4)).toSection x) := by
    rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
      SmoothCcTensor.toSection_smul]
    rfl
  have hsplit : (iteratedCovGrad (I := I) g₀ 2 2 i (m1 + m2 - m3 - m4)).toSection x =
      ((iteratedCovGrad (I := I) g₀ 2 2 i m1).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i m2).toSection x
        - (iteratedCovGrad (I := I) g₀ 2 2 i m3).toSection x)
        - (iteratedCovGrad (I := I) g₀ 2 2 i m4).toSection x := by
    rw [show m1 + m2 - m3 - m4 = (m1 + m2 - m3) - m4 from rfl, iteratedCovGrad_sub,
      show m1 + m2 - m3 = (m1 + m2) - m3 from rfl, iteratedCovGrad_sub, iteratedCovGrad_add]
    rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub,
      SmoothCcTensor.toSection_add]
    rfl
  rw [hker, hsm, hsplit]
  rw [riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
  have h1 := hC1 g₁ P htie hδ_le hδ0 hbound i x
  have h2 := hC2 g₁ P htie hδ_le hδ0 hbound i x
  have h3 := hC3 g₁ P htie hδ_le hδ0 hbound i x
  have h4 := hC4 g₁ P htie hδ_le hδ0 hbound i x
  have hs1 := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + i) x
    ((iteratedCovGrad (I := I) g₀ 2 2 i m1).toSection x
      + (iteratedCovGrad (I := I) g₀ 2 2 i m2).toSection x
      - (iteratedCovGrad (I := I) g₀ 2 2 i m3).toSection x)
    ((iteratedCovGrad (I := I) g₀ 2 2 i m4).toSection x)
  have hs2 := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 2 (2 + i) x
    ((iteratedCovGrad (I := I) g₀ 2 2 i m1).toSection x
      + (iteratedCovGrad (I := I) g₀ 2 2 i m2).toSection x)
    ((iteratedCovGrad (I := I) g₀ 2 2 i m3).toSection x)
  have hs3 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x
    ((iteratedCovGrad (I := I) g₀ 2 2 i m1).toSection x)
    ((iteratedCovGrad (I := I) g₀ 2 2 i m2).toSection x)
  have hgrid_nn : 0 ≤ Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) :=
    Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
  exact quarter_four_term_bound h1 h2 h3 h4 hs1 hs2 hs3 hgrid_nn (hC4_nn i)


theorem decompositionKernelContractionField_input_symm_jet_norm_sq_le_gridWindow
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccInputSlotSymm (I := I) (M := M) g₀
                (decompositionKernelContractionField (I := I) (M := M) g₀ g₁
                  (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
                  (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1))).toSection
              x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 2) (i + 3) := by
  classical
  obtain ⟨Ck, hCk_nn, hCk⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionField_window (I := I) (M := M) g₀ hδ₀
  have hSW_ex : ∀ q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + q) x
        ((iteratedCovGrad (I := I) g₀ 2 2 q
          (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) ≤ c := fun q =>
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 (2 + q)
      (iteratedCovGrad (I := I) g₀ 2 2 q (ccInputSlotSwapField (I := I) (M := M) g₀))
  choose SW hSW_nn hSW using hSW_ex
  refine ⟨fun i => (1 / 2 : ℝ) * Ck i +
      (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i * (∑ i' ∈ Finset.range (i + 1), Ck i') *
        (∑ l ∈ Finset.range (i + 1), SW l)), ?_, ?_⟩
  · intro i
    have h2 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), Ck i' :=
      Finset.sum_nonneg fun i' _ => hCk_nn i'
    have h3 : 0 ≤ ∑ l ∈ Finset.range (i + 1), SW l :=
      Finset.sum_nonneg fun l _ => hSW_nn l
    have h4 : 0 ≤ diagonalGridGrowthFactor (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h1 : 0 ≤ Ck i := hCk_nn i
    positivity
  · intro g₁ P htie δ hδ_le hδ0 hbound i x
    set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
    have hb_nn : ∀ l, 0 ≤ b l :=
      fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
    set W : ℝ := Combinatorics.boundedFactorGridWindow b (i + 2) (i + 3) with hW_def
    have hW_nn : 0 ≤ W := Combinatorics.boundedFactorGridWindow_nonneg b hb_nn _ _
    set K : SmoothCcTensor g₀ 2 2 :=
      decompositionKernelContractionField (I := I) (M := M) g₀ g₁
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ P))
        (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 with hK_def
    have hQ : ∀ n : ℕ, n ≤ i →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + n) x
          ((iteratedCovGrad (I := I) g₀ 2 2 n K).toSection x) ≤ Ck n * W := by
      intro n hn
      refine le_trans (hCk g₁ P htie hδ_le hδ0 hbound n x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCk_nn n)
      rw [hW_def]
      exact Combinatorics.boundedFactorGridWindow_mono b hb_nn (by omega) (by omega)
    have hsubject : ccInputSlotSymm (I := I) (M := M) g₀ K =
        (1 / 2 : ℝ) • (K + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
          (ccInputSlotSwapField (I := I) (M := M) g₀)) := rfl
    rw [hsubject]
    have hsm : (iteratedCovGrad (I := I) g₀ 2 2 i
        ((1 / 2 : ℝ) • (K + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
          (ccInputSlotSwapField (I := I) (M := M) g₀)))).toSection x =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (K + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) := by
      rw [iteratedCovGrad_smul_real (I := I) g₀ 2 2 i (1 / 2 : ℝ) _,
        SmoothCcTensor.toSection_smul]
      rfl
    rw [hsm, riemannianFiberNormSq_smul_value (I := I) (M := M) g₀ 2 (2 + i) x (1 / 2 : ℝ) _,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num]
    have hsplit : (iteratedCovGrad (I := I) g₀ 2 2 i
        (K + ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
          (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x =
        (iteratedCovGrad (I := I) g₀ 2 2 i K).toSection x
        + (iteratedCovGrad (I := I) g₀ 2 2 i
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
              (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x := by
      rw [iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
      rfl
    rw [hsplit]
    refine le_trans (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) ?_
    have hQi : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i K).toSection x) ≤ Ck i * W :=
      hQ i (le_refl i)
    have hApp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
            (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x) ≤
        diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), Ck i') *
          ((∑ l ∈ Finset.range (i + 1), SW l) * W)) := by
      refine le_trans
        (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
        (I := I) (M := M) g₀ i 2 2 2 K (ccInputSlotSwapField (I := I) (M := M) g₀) x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      have hswapsum : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1), SW l := by
        refine le_trans (Finset.sum_le_sum fun l _ => hSW l x) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) ?_
        exact fun l _ _ => hSW_nn l
      have hQi' := hQ i' (by omega)
      have hswap_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 2 l
              (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (2 + l) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i') x
              ((iteratedCovGrad (I := I) g₀ 2 2 i' K).toSection x) *
            ∑ l ∈ Finset.range (i + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 2 2 l
                  (ccInputSlotSwapField (I := I) (M := M) g₀)).toSection x)
          ≤ (Ck i' * W) * (∑ l ∈ Finset.range (i + 1), SW l) :=
            mul_le_mul hQi' hswapsum hswap_nn (mul_nonneg (hCk_nn i') hW_nn)
        _ = Ck i' * ((∑ l ∈ Finset.range (i + 1), SW l) * W) := by ring
    calc (1 / 4 : ℝ) * (2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i K).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2 K
                (ccInputSlotSwapField (I := I) (M := M) g₀))).toSection x))
        ≤ (1 / 4 : ℝ) * (2 * (Ck i * W)
            + 2 * (diagonalGridGrowthFactor (E := E) i * ((∑ i' ∈ Finset.range (i + 1), Ck i') *
              ((∑ l ∈ Finset.range (i + 1), SW l) * W)))) := by
          nlinarith only [hQi, hApp]
      _ = ((1 / 2 : ℝ) * Ck i +
            (1 / 2 : ℝ) * (diagonalGridGrowthFactor (E := E) i *
              (∑ i' ∈ Finset.range (i + 1), Ck i') *
              (∑ l ∈ Finset.range (i + 1), SW l))) * W := by ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Remainder/ResidualField/GridWindow/Basic.lean ======
