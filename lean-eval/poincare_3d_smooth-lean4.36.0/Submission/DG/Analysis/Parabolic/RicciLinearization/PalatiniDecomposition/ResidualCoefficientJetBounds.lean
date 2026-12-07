-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/RicciContractionKernel.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/KoszulResidualSmoothness.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/ResidualCoefficientUniformBounds.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/CurvatureMonomialJetBounds.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/ResidualCoefficientJetBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.RicciLinearization.Curvature.DecompositionMonomialBounds
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.PointwiseBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import Submission.DG.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import Submission.DG.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import Submission.DG.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic
import Submission.DG.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
import Submission.DG.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LieCovariantDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/RicciContractionKernel.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_addsub4_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (x : M) (u v w z : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (u + v - w - z) ≤
      4 * (riemannianFiberNormSq (I := I) (M := M) g r s x u +
        riemannianFiberNormSq (I := I) (M := M) g r s x v +
        riemannianFiberNormSq (I := I) (M := M) g r s x w +
        riemannianFiberNormSq (I := I) (M := M) g r s x z) := by
  have hsplit : u + v - w - z = (u + v) + -(w + z) := by abel
  rw [hsplit]
  have houter := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x (u + v) (-(w + z))
  have hneg : riemannianFiberNormSq (I := I) (M := M) g r s x (-(w + z)) =
      riemannianFiberNormSq (I := I) (M := M) g r s x (w + z) := by
    rw [← neg_one_smul ℝ (w + z), DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    norm_num
  rw [hneg] at houter
  have huv := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x u v
  have hwz := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x w z
  linarith

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem riemannPalatiniDecompositionC2Family_eq_ccTensor02Symm_kernel
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (hq : IsFramePairPartner qA qB) (s : ℝ) :
    riemannPalatiniDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ qA qB s =
      s • curvatureActionKernelCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ccTensorUnitValueSection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T))
        (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ T))
        (qA 0) (qA 1) (qA 2) (qA 3) := by
  have h0 := curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 0)
  have h1 := curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 1)
  have h2 := curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 2)
  have h3 := curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 3)
  rw [riemannPalatiniDecompositionC2Family, hq 0, hq 1, hq 2, hq 3]
  simp only [Equiv.Perm.mul_def, curvatureActionKernelCoeffField]
  rw [← h0, ← h1, ← h2, ← h3]
  module

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorBilin_smul_local (g₀ : SmoothRiemannianMetric I M)
    (c : ℝ) (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (c • S) b u w =
      c * smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply, ccTensorBilin_apply, ccTensorModel_smul,
    smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem covariantJetJointSmoothness_const_local (g₀ : SmoothRiemannianMetric I M) {r : ℕ}
    (F : SmoothCcTensor g₀ r 2) {δ δ' : ℝ} :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun _ : ℝ => F) (δ := δ) (δ' := δ') := by
  rw [linearizedRicciCovariantJetJointSmoothness]
  exact (F.toSection.contMDiff.comp contMDiff_fst).contMDiffOn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem covariantJetJointSmoothness_const_smul_local (g₀ : SmoothRiemannianMetric I M) {r : ℕ}
    (c : ℝ) (A : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ')) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun s => c • A s) (δ := δ) (δ' := δ') := by
  have hsm := jointTotalSpaceRS_const_smul (I := I) (M := M) (r := r) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) c
    (fun p : M × ℝ => (A p.2).toSection p.1) hA
  refine hsm.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma norm_add_sq_le_local (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s) :
    ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have hn := norm_add_le A B
  nlinarith [mul_le_mul hn hn (norm_nonneg (A + B))
      (add_nonneg (norm_nonneg A) (norm_nonneg B)),
    sq_nonneg (‖A‖ - ‖B‖)]

private def backgroundRiemannCommWeightKernel (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀
    2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 (Equiv.swap (1 : Fin 6) 3)
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniBackgroundRTermWeight_toModel (g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (m : Fin 4 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) D) m =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x e x), m 1] *
          g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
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
    rw [palatiniSlotExtendIter_two_toModel (I := I) (M := M) g₀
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
      (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) D) =
      cometricDoubleTraceFib (I := I) g₀ 4 x Y from by
    rw [hY_def, backgroundRiemannCommWeightKernel]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₀ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₀ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y) m]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  change Tensor0SSpace.toModel D
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₀ x e x), m 1] *
      unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![m 0, tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x e x), m 2, m 3] = _
  have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
    ![m 0, tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₀ x e x), m 2, m 3]
  rw [hr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
    ContinuousLinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem palatiniBackgroundRComm_eq_decomposition (g₀ g : SmoothRiemannianMetric I M) :
    ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g 2)
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g).toSection x) D) =
      backgroundRiemannBiContrFib (I := I) g₀ g x D from rfl]
  rw [show backgroundRiemannBiContrFib (I := I) g₀ g x =
      backgroundRiemannBiContrFibFixedFrame (I := I) g₀ (smoothOrthoFrame (I := I) g x) x from rfl]
  rw [backgroundRiemannBiContrFibFixedFrame_toModel (I := I) g₀ (smoothOrthoFrame (I := I) g x) x D
    (fun j => (v j : E))]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g 2)
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀)).toSection x) D) =
      cometricDoubleTraceFib (I := I) g 2 x
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) D) from by
    rw [operatorFieldComposition_toSection]
    rfl]
  beta_reduce
  rw [cometricDoubleTraceFib_toModel (I := I) g 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) D))
    (fun j => (v j : E))]
  refine Finset.sum_congr rfl fun c _ => ?_
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  rw [palatiniBackgroundRTermWeight_toModel g₀ x D]
  change Tensor0SSpace.toModel D
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g x c x))
          (fun i : Fin 0 => i.elim0))) =
    ∑ e : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x e x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g x c x))
              (fun i : Fin 0 => i.elim0))) *
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1)
          (smoothOrthoFrame (I := I) g₀ x e x)
  have hu_exp : tangentSpaceModelContinuousLinearEquiv (I := I) x
      (riemannOp (LeviCivita (I := I) g₀) x
        (smoothOrthoFrame (I := I) g x c x) v0 v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1)
          (smoothOrthoFrame (I := I) g₀ x e x) •
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₀ x e x) := by
    rw [show (∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
            (smoothOrthoFrame (I := I) g x c x) v0 v1)
          (smoothOrthoFrame (I := I) g₀ x e x) •
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₀ x e x)) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
              (smoothOrthoFrame (I := I) g x c x) v0 v1)
            (smoothOrthoFrame (I := I) g₀ x e x) •
          smoothOrthoFrame (I := I) g₀ x e x) from by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul]]
    have hrep := palatiniOrthoFrame_center_repr (I := I) (M := M) g₀ x
      (riemannOp (LeviCivita (I := I) g₀) x (smoothOrthoFrame (I := I) g x c x) v0 v1)
    conv_lhs => rw [hrep]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    rw [g₀.symm x (smoothOrthoFrame (I := I) g₀ x e x)
      (riemannOp (LeviCivita (I := I) g₀) x
        (smoothOrthoFrame (I := I) g x c x) v0 v1)]
  rw [hu_exp]
  rw [palatiniToModel_cons_sum_smul (E := E) (Tensor0SSpace.toModel D)
    (Module.finrank ℝ E)
    (fun e => g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
        (smoothOrthoFrame (I := I) g x c x) v0 v1)
      (smoothOrthoFrame (I := I) g₀ x e x))
    (fun e => tangentSpaceModelContinuousLinearEquiv (I := I) x
      (smoothOrthoFrame (I := I) g₀ x e x))
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g x c x))
      (fun i : Fin 0 => i.elim0))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm]

def palatiniRicciContractionWeightBPerm : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![5, 0, 2, 1, 4, 3] : Fin 6 → Fin 6) i,
   fun i => (![1, 3, 2, 5, 4, 0] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem palatiniOrthoFrameBasis_at_center (g₀ : SmoothRiemannianMetric I M) (x : M) :
    ∃ bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, bse i = smoothOrthoFrame (I := I) g₀ x i x := by
  classical
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
        (smoothOrthoFrame (I := I) g₀ x b x) = if a = b then 1 else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ x a b
  have he_li : LinearIndependent ℝ
      (fun i => smoothOrthoFrame (I := I) g₀ x i x) := by
    rw [linearIndependent_iff']
    intro fs c hsum k hk_mem
    have h_zero : g₀.inner x (smoothOrthoFrame (I := I) g₀ x k x)
        (∑ j ∈ fs, c j • smoothOrthoFrame (I := I) g₀ x j x) = 0 := by
      rw [hsum]; simp
    rw [map_sum] at h_zero
    have h_pull : ∀ j ∈ fs, g₀.inner x (smoothOrthoFrame (I := I) g₀ x k x)
        (c j • smoothOrthoFrame (I := I) g₀ x j x) =
        c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g₀.inner x (smoothOrthoFrame (I := I) g₀ x k x)).map_smul (c j),
        smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl h_pull, Finset.sum_eq_single_of_mem k hk_mem] at h_zero
    · rwa [ite_eq_left rfl, mul_one] at h_zero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E :=
    Fintype.card_fin _
  exact ⟨basisOfLinearIndependentOfCardEqFinrank he_li hcard,
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hcard) i⟩

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem palatiniOrthoFrame_expansion_at_center (g₀ : SmoothRiemannianMetric I M)
    (x : M) (u : TangentSpace I x) :
    u = ∑ i : Fin (Module.finrank ℝ E),
      g₀.inner x u (smoothOrthoFrame (I := I) g₀ x i x) •
        smoothOrthoFrame (I := I) g₀ x i x := by
  classical
  obtain ⟨bse, hbse⟩ := palatiniOrthoFrameBasis_at_center (I := I) (M := M) g₀ x
  have horth : ∀ a b : Fin (Module.finrank ℝ E),
      g₀.inner x (smoothOrthoFrame (I := I) g₀ x a x)
        (smoothOrthoFrame (I := I) g₀ x b x) = if a = b then 1 else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ x a b
  have hcoeff : ∀ j : Fin (Module.finrank ℝ E),
      g₀.inner x u (smoothOrthoFrame (I := I) g₀ x j x) = bse.repr u j := by
    intro j
    rw [g₀.symm x u (smoothOrthoFrame (I := I) g₀ x j x)]
    conv_lhs => rw [← bse.sum_repr u]
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
      rw [(g₀.inner x (smoothOrthoFrame (I := I) g₀ x j x)).map_smul (bse.repr u i),
        smul_eq_mul, hbse i, horth j i])]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [ite_eq_left rfl, mul_one]
    · intro i _ hij
      rw [ite_eq_right (fun h => hij h.symm), mul_zero]
  calc u = ∑ i : Fin (Module.finrank ℝ E), bse.repr u i • bse i := (bse.sum_repr u).symm
    _ = ∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x u (smoothOrthoFrame (I := I) g₀ x i x) •
          smoothOrthoFrame (I := I) g₀ x i x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoeff i, hbse i]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniCcTensorBilin_expand_left (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (u w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g₀ S x u w =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x u (smoothOrthoFrame (I := I) g₀ x e x) *
          smoothCcTensorBilinForm (I := I) g₀ S x (smoothOrthoFrame (I := I) g₀ x e x) w := by
  conv_lhs => rw [palatiniOrthoFrame_expansion_at_center (I := I) (M := M) g₀ x u]
  rw [map_sum (smoothCcTensorBilinForm (I := I) g₀ S x) _ Finset.univ,
    sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul (smoothCcTensorBilinForm (I := I) g₀ S x), smul_apply,
    smul_eq_mul]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniCcTensorBilin_expand_right (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (u w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g₀ S x u w =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x w (smoothOrthoFrame (I := I) g₀ x e x) *
          smoothCcTensorBilinForm (I := I) g₀ S x u (smoothOrthoFrame (I := I) g₀ x e x) := by
  conv_lhs => rw [palatiniOrthoFrame_expansion_at_center (I := I) (M := M) g₀ x w]
  rw [map_sum (smoothCcTensorBilinForm (I := I) g₀ S x u) _ Finset.univ]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul (smoothCcTensorBilinForm (I := I) g₀ S x u), smul_eq_mul]

def palatiniRicciContractionWeightA (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))

def palatiniRicciContractionWeightB (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 palatiniRicciContractionWeightBPerm
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniRicciContractionWeight_unitModel_gen (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (S : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → E) :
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
    rw [palatiniSlotExtendIter_two_toModel (I := I) (M := M) g₀ R4 x Sval (fun i => w (σ i))]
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

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniRicciContractionWeights_unitModel_eq_kernel (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (p q v0 v1 : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
        ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (LeviCivita (I := I) g₀) x v0 p q) v1 +
        smoothCcTensorBilinForm (I := I) g₀ S x q
          (riemannOp (LeviCivita (I := I) g₀) x v0 p v1) := by
  classical
  rw [palatiniUnitModel_add (I := I) (M := M) g₀ 4
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S)
      (palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x,
    add_apply]
  have hA : unitModel (I := I) (M := M) g₀ 4 (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (LeviCivita (I := I) g₀) x v0 p q) v1 := by
    rw [show palatiniRicciContractionWeightA (I := I) (M := M) g₀ S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S)) from rfl]
    rw [palatiniRicciContractionWeight_unitModel_gen (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 6) 3) S x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    rw [palatiniCcTensorBilin_expand_left (I := I) (M := M) g₀ S x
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
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x e x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q] from by
        funext k
        fin_cases k <;> rfl]
      have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x e x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
        ContinuousLinearEquiv.symm_apply_apply] using hr
    rw [h1, h2]
    rw [unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ S x
      (smoothOrthoFrame (I := I) g₀ x e x) v1]
    ring
  have hB : unitModel (I := I) (M := M) g₀ 4 (palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x q (riemannOp (LeviCivita (I := I) g₀) x v0 p v1) := by
    rw [show palatiniRicciContractionWeightB (I := I) (M := M) g₀ S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 palatiniRicciContractionWeightBPerm
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S)) from rfl]
    rw [palatiniRicciContractionWeight_unitModel_gen (I := I) (M := M) g₀ palatiniRicciContractionWeightBPerm S x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    rw [palatiniCcTensorBilin_expand_right (I := I) (M := M) g₀ S x q
      (riemannOp (LeviCivita (I := I) g₀) x v0 p v1)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : unitModel (I := I) (M := M) g₀ 2 S x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 1))] =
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
            (palatiniRicciContractionWeightBPerm 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 5))] =
        g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x v0 p v1)
          (smoothOrthoFrame (I := I) g₀ x e x) := by
      rw [show (![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (palatiniRicciContractionWeightBPerm 5))] : Fin 4 → E) =
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x e x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x v1] from by
        funext k
        fin_cases k <;> rfl]
      have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x e x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x v1]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
        ContinuousLinearEquiv.symm_apply_apply] using hr
    rw [h1, h2]
    rw [show unitModel (I := I) (M := M) g₀ 2 S x
        ![(q : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] =
        smoothCcTensorBilinForm (I := I) g₀ S x q (smoothOrthoFrame (I := I) g₀ x e x) from
      unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ S x q
        (smoothOrthoFrame (I := I) g₀ x e x)]
    ring
  rw [hA, hB]

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniRicciContraction_eq_decomposition (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    ricciContractionRemainderField (I := I) (M := M) g₀ g₁ S =
      (-(1 / 2) : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S))) := by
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
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x)) D) =
      (-(1 / 2) : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x) D) := by
    rw [show ((((-(1 / 2) : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x)) =
        (-(1 / 2) : ℝ) •
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hRHSsmul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S + palatiniRicciContractionWeightB (I := I) (M := M) g₀
      S)
    x D v]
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
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x b x)] *
          ricciContractionKernelBilin (I := I) g₀ S x
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x) v0 v1 =
        (-(1 / 2) : ℝ) *
          (D.toModel
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x a x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x b x)] *
            unitModel (I := I) (M := M) g₀ 4
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
              ![v 0, v 1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x a x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x b x)])
  rw [hkernel]
  have hfold : unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
      ![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x)] =
      smoothCcTensorBilinForm (I := I) g₀ S x
          (riemannOp (LeviCivita (I := I) g₀) x v0
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x)) v1 +
        smoothCcTensorBilinForm (I := I) g₀ S x
          (smoothOrthoFrame (I := I) g₁ x b x)
          (riemannOp (LeviCivita (I := I) g₀) x v0
            (smoothOrthoFrame (I := I) g₁ x a x) v1) := by
    have h := palatiniRicciContractionWeights_unitModel_eq_kernel g₀ S x
      (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
      v0 v1
    with_unfolding_all
      exact h
  rw [hfold]
  ring

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniRicciContractionWeights_pair_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T) =
      c • (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro t
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hdecomp := tensor0S_zero_rank_eq_smul_unitTensor (I := I) (M := M) x t
  rw [hdecomp, map_smul, map_smul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_apply]
  refine congrArg _ ?_
  change unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T)) x m =
    unitModel (I := I) (M := M) g₀ 4
      (c • (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) x m
  rw [palatiniUnitModel_smul (I := I) (M := M) g₀ 4 c
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T + palatiniRicciContractionWeightB (I := I) (M := M) g₀
      T) x]
  rw [smul_apply, smul_eq_mul]
  rw [show m = ![m 0, m 1, m 2, m 3] from by
    funext k
    fin_cases k <;> rfl]
  let mt : Fin 4 → TangentSpace I x := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)
  have hfoldc := palatiniRicciContractionWeights_unitModel_eq_kernel g₀ (c • T) x
    (mt 2) (mt 3) (mt 0) (mt 1)
  have hfold := palatiniRicciContractionWeights_unitModel_eq_kernel g₀ T x
    (mt 2) (mt 3) (mt 0) (mt 1)
  change unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T)) x
      ![m 0, m 1, m 2, m 3] = _ at hfoldc
  change unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) x
      ![m 0, m 1, m 2, m 3] = _ at hfold
  rw [hfoldc, hfold]
  rw [ccTensorBilin_smul_local, ccTensorBilin_smul_local]
  ring

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniRicciContractionXi_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T))) =
    c • rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) := by
  classical
  rw [palatiniRicciContractionWeights_pair_smul (I := I) (M := M) g₀ T c]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      ((c • rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)) D) =
      c • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) D) from by
    rw [show (((c • rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)) =
        c • ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  have hchain : ∀ (X : SmoothCcTensor g₀ 0 4),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) w =
        Tensor0SSpace.toModel D
            ![(fun i => w (termPairTraceSlotPerm6 i)) 0, (fun i => w (termPairTraceSlotPerm6 i)) 1] *
          unitModel (I := I) (M := M) g₀ 4 X x
            (fun k : Fin 4 => (fun i => w (termPairTraceSlotPerm6 i)) (Fin.natAdd 2 k)) := by
    intro X
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr termPairTraceSlotPerm6
            ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x)) D) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) termPairTraceSlotPerm6
      ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact palatiniSlotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
      (fun i => w (termPairTraceSlotPerm6 i))
  rw [hchain (c • (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)),
    hchain (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)]
  rw [palatiniUnitModel_smul (I := I) (M := M) g₀ 4 c
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) x]
  rw [smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem palatiniJointTotalSpace0S_smulFun_local {d : ℕ} {S : Set ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (A : ∀ p : M × ℝ, Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (f p.2 • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SModel d ℝ E)
    (fun z : M => Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hfm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => f p.2) :=
    hf.contMDiff.comp contMDiff_snd
  have hfj : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => f p.2) ((Set.univ : Set M) ×ˢ S) p₀ :=
    (hfm.contMDiffAt).contMDiffWithinAt
  refine (hfj.smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_smul (f p.2) (A p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      (f p₀.2) (A p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma connectionDifferenceQuadraticMonomial_chartBasis_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k u v : Fin (Module.finrank ℝ E)) :
    g₁.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α u x))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α v x) =
      ∑ c : Fin (Module.finrank ℝ E),
        (chartChristoffel (I := I) g₁ α k j c (extChartAt I α x) -
            chartChristoffel (I := I) g₀ α k j c (extChartAt I α x)) *
          ∑ d : Fin (Module.finrank ℝ E),
            (chartChristoffel (I := I) g₁ α u c d (extChartAt I α x) -
                chartChristoffel (I := I) g₀ α u c d (extChartAt I α x)) *
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x d v := by
  classical
  have houter : ∀ c : Fin (Module.finrank ℝ E),
      g₁.inner x
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α c x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α u x))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α v x) =
        ∑ d : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) g₁ α u c d (extChartAt I α x) -
              chartChristoffel (I := I) g₀ α u c d (extChartAt I α x)) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x d v := by
    intro c
    rw [PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g₀ α hx c u,
      map_sum, sum_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [map_smul, smul_apply, smul_eq_mul,
      g_inner_eq_chartGramMatrix_basis (I := I) g₁ α x d v]
  rw [PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g₀ α hx j k,
    map_sum, sum_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [map_smul, smul_apply, map_smul, smul_apply,
    smul_eq_mul, houter c]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniChartChristoffel_g0_jointContMDiffOn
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

omit [CompactSpace M] [BoundarylessManifold I M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma metricPerturbationPath_chartGramMatrix_jointContMDiffOn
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

omit [CompactSpace M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma connectionDifferenceQuadraticCommKernel_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (m k u v : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => connectionDifferenceIteratedCommKernelBilin (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m p.1) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α u p.1) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α v p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hΓd : ∀ i j c : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ =>
          chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α i j c
              (extChartAt I α p.1) -
            chartChristoffel (I := I) g₀ α i j c (extChartAt I α p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun i j c =>
    (metricPerturbationPath_chartChristoffel_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α i j c).sub
      (palatiniChartChristoffel_g0_jointContMDiffOn (I := I) g₀ α i j c)
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        (∑ c : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α m k c
                (extChartAt I α p.1) -
              chartChristoffel (I := I) g₀ α m k c (extChartAt I α p.1)) *
            ∑ d : Fin (Module.finrank ℝ E),
              (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α u c d
                    (extChartAt I α p.1) -
                  chartChristoffel (I := I) g₀ α u c d (extChartAt I α p.1)) *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 d v) -
        ∑ c : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α u k c
                (extChartAt I α p.1) -
              chartChristoffel (I := I) g₀ α u k c (extChartAt I α p.1)) *
            ∑ d : Fin (Module.finrank ℝ E),
              (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α m c d
                    (extChartAt I α p.1) -
                  chartChristoffel (I := I) g₀ α m c d (extChartAt I α p.1)) *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 d v)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.sub ?_ ?_
    · refine contMDiffOn_finsetSum (fun c _ => ?_)
      refine (hΓd m k c).mul ?_
      refine contMDiffOn_finsetSum (fun d _ => ?_)
      exact (hΓd u c d).mul
        (metricPerturbationPath_chartGramMatrix_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α d v)
    · refine contMDiffOn_finsetSum (fun c _ => ?_)
      refine (hΓd u k c).mul ?_
      refine contMDiffOn_finsetSum (fun d _ => ?_)
      exact (hΓd m c d).mul
        (metricPerturbationPath_chartGramMatrix_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α d v)
  refine hcomb.congr (fun p hp => ?_)
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source (I := I)]
    exact hp.1
  rw [connectionDifferenceAACommKernelBilin_apply,
    connectionDifferenceQuadraticMonomial_chartBasis_eq (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxgood k m u v,
    connectionDifferenceQuadraticMonomial_chartBasis_eq (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxgood k u m v]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniAACommBiContrFib_toModel_chartα (g₀ g : SmoothRiemannianMetric I M)
    (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (connectionDifferenceAACommBiContrFib (I := I) g₀ g x D) v =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
            Tensor0SSpace.toModel D
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x)])) := by
  classical
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  have hBf_on : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
        if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  rw [show connectionDifferenceAACommBiContrFib (I := I) g₀ g x =
      connectionDifferenceAACommBiContrFibFixedFrame (I := I) g₀ g (smoothOrthoFrame (I := I) g x) x
    from rfl, connectionDifferenceAACommBiContrFibFixedFrame_toModel]
  change (∑ a, ∑ b,
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x b x)] *
        connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g x
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x)
          v0 v1) = _
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x b x)] *
        connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g x
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x)
          v0 v1 =
      frameConnectionDifferenceAACommKernel (I := I) g₀ g x v0 v1
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) *
        (biForm₂ToModel (TangentSpace I x)).symm
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D)
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) := by
    intro a b
    rw [frameConnectionDifferenceAACommKernel_apply,
      biForm₂ToModel_symm_apply (TangentSpace I x)
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D) _ _, mul_comm]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsummand a b))]
  rw [double_frame_bilin_trace_chartα (I := I) g α hxbase
    (frameConnectionDifferenceAACommKernel (I := I) g₀ g x v0 v1)
    ((biForm₂ToModel (TangentSpace I x)).symm
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D))
    (fun a => smoothOrthoFrame (I := I) g x a x) hBf_on]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x m n * t) ?_
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x k l * t) ?_
  rw [frameConnectionDifferenceAACommKernel_apply,
    biForm₂ToModel_symm_apply (TangentSpace I x)
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D) _ _]
  rfl

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma connectionDifferenceQuadraticCommBiContraction_applyY_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯)
    (α : M) (σc : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.toModel
        (connectionDifferenceAACommBiContrFib (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) p.1),
          tangentSpaceModelContinuousLinearEquiv (I := I) p.1
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) p.1)])
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYpair : ∀ n l : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.toModel (Y p.1)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n p.1),
            tangentSpaceModelContinuousLinearEquiv (I := I) p.1
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l p.1)])
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro n l p₀ hp₀
    have hYon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1 (Y p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hv : ∀ i : Fin 2, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
            ((![n, l] : Fin 2 → Fin (Module.finrank ℝ E)) i) p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p₀ := fun i =>
      (chartBasisVec_jointContMDiffOn (I := I) α
        ((![n, l] : Fin 2 → Fin (Module.finrank ℝ E)) i) p₀
        ⟨hp₀.1, Set.mem_univ _⟩).mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have happly := TensorMultilinear.contMDiffWithinAt_section_apply_prod (I := I) 2
      (fun b : M => Y b) (hYon p₀ hp₀)
      (fun i => fun b : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α
        ((![n, l] : Fin 2 → Fin (Module.finrank ℝ E)) i) b) hv
    refine happly.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      congr 1
      funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      fin_cases i <;> rfl
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ m, ∑ n, chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 k l *
          (connectionDifferenceIteratedCommKernelBilin (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m p.1) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) p.1)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) p.1) *
            Tensor0SSpace.toModel (Y p.1)
              ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α n p.1),
                tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l p.1)])))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine contMDiffOn_finsetSum (fun m _ => contMDiffOn_finsetSum (fun n _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free (I := I) g₀ T T'
      hδ hδ' α m n).mul ?_
    refine contMDiffOn_finsetSum (fun k _ => contMDiffOn_finsetSum (fun l _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free (I := I) g₀ T T'
      hδ hδ' α k l).mul ?_
    exact (connectionDifferenceQuadraticCommKernel_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
      α m k (σc 0) (σc 1)).mul (hYpair n l)
  refine hcomb.congr (fun p hp => ?_)
  have hxbase : p.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hp.1
  let vT : Fin 2 → TangentSpace I p.1 :=
    ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) p.1,
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) p.1]
  let vE : Fin 2 → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (vT i)
  have h := palatiniAACommBiContrFib_toModel_chartα (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxbase (Y p.1) vE
  change Tensor0SSpace.toModel
      (connectionDifferenceAACommBiContrFib (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (vT i)) = _
  simpa [vT, vE] using h

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma palatiniAACommBiContrFibAppY_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) p.1
        (connectionDifferenceAACommBiContrFib (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set gfam : ℝ → SmoothRiemannianMetric I M :=
    fun s => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hgfam
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun z : M => Tensor0SSpace 2 I z) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod metricPerturbationPathDomain_isOpen, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σc : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, connectionDifferenceAACommBiContrFib (I := I) g₀ (gfam p.2) p.1 (Y p.1)⟩).2 σc)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σc
    have hscal := connectionDifferenceQuadraticCommBiContraction_applyY_chartCoord_jointContMDiffOn
      (I := I) (M := M) g₀ T T' hδ hδ' Y α σc
    have hscalAt := (hscal p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, connectionDifferenceAACommBiContrFib (I := I) g₀
            (gfam q.2) q.1 (Y q.1)⟩).2 σc =
          Tensor0SSpace.toModel (connectionDifferenceAACommBiContrFib (I := I) g₀
              (gfam q.2) q.1 (Y q.1))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) q.1
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 0) q.1),
              tangentSpaceModelContinuousLinearEquiv (I := I) q.1
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σc 1) q.1)] := by
      intro q hqbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1, connectionDifferenceAACommBiContrFib (I := I) g₀
          (gfam q.2) q.1 (Y q.1)⟩).2 =
          (e.linearMapAt ℝ q.1) (connectionDifferenceAACommBiContrFib (I := I) g₀
            (gfam q.2) q.1 (Y q.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have hfiber :
          (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm
              (Tensor0SSpace.toModel
                (connectionDifferenceAACommBiContrFib (I := I) g₀
                  (gfam q.2) q.1 (Y q.1))) =
            connectionDifferenceAACommBiContrFib (I := I) g₀
              (gfam q.2) q.1 (Y q.1) :=
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply _
      rw [← hfiber]
      have happly := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1
        hqbase
        (Tensor0SSpace.toModel (connectionDifferenceAACommBiContrFib (I := I) g₀
          (gfam q.2) q.1 (Y q.1)))
        (fun j => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σc j))
      rw [happly]
      change Tensor0SSpace.toModel (connectionDifferenceAACommBiContrFib (I := I) g₀
          (gfam q.2) q.1 (Y q.1))
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) q.1
            ((trivializationAt E (TangentSpace I) α).symmL ℝ q.1
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σc j)))) = _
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
      (fun p : M × ℝ => fun σc : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, connectionDifferenceAACommBiContrFib (I := I) g₀
          (gfam p.2) p.1 (Y p.1)⟩).2 σc)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_space.mpr (fun σc => hcoordEach σc)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1, connectionDifferenceAACommBiContrFib (I := I) g₀
        (gfam p.2) p.1 (Y p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, connectionDifferenceAACommBiContrFib (I := I) g₀
          (gfam p₀.2) p₀.1 (Y p₀.1)⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifferenceAACommBiContrFib_metricPerturbationPath_apply_section_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) p.1
        (connectionDifferenceAACommBiContrFib (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
  palatiniAACommBiContrFibAppY_metricPerturbationPath_jointContMDiffOn (I := I) (M := M) g₀ T 0 hδ hδZ Y

omit [SigmaCompactSpace M] in
theorem ricciOrderZeroAACommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)) (δ := δ) (δ' := δ) := by
  classical
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => connectionDifferenceAACommBiContrFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (fun Y => connectionDifferenceAACommBiContrFib_metricPerturbationPath_apply_section_jointContMDiffOn
      (I := I) (M := M) g₀ T hδ hδZ Y)
  refine hCLM.congr (fun p _ => ?_)
  rfl

omit [SigmaCompactSpace M] in
theorem ricciOrderZeroBackgroundRCommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)) (δ := δ) (δ' := δ) := by
  classical
  have hperY : ∀ (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1
          (backgroundRiemannBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1
            (Y p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro Y
    have hWapp : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SSpace 4 I z) x
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
            (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) (Y x))) :=
      ContMDiff.clm_bundle_apply (b := id)
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection.contMDiff Y.contMDiff
    have hWjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SSpace 4 I z) q.1
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection q.1) (Y q.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (hWapp.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hcdtf := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection q.1) (Y q.1)) hWjoint
    refine hcdtf.congr (fun q _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) q.1 t) ?_
    calc backgroundRiemannBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) q.1
           (Y q.1)
        = (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
            (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)).toSection q.1) (Y q.1) := rfl
      _ = (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
            (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
              (cometricDoubleTraceCc (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2)
              (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀)).toSection q.1) (Y q.1) := by
          rw [palatiniBackgroundRComm_eq_decomposition (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)]
      _ = cometricDoubleTraceFib (I := I)
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
            ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
              (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection q.1) (Y q.1)) := by
          rw [operatorFieldComposition_toSection]
          rfl
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => backgroundRiemannBiContrFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) hperY
  refine hCLM.congr (fun p _ => ?_)
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/RicciContractionKernel.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/KoszulResidualSmoothness.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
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

open DifferentialGeometry.Integral.DivergenceTheorem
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

def koszulCovGradRaw (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 3 :=
  (1 / 2 : ℝ) •
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2)
          (covGrad (I := I) (M := M) g₀ 0 2 S)
        + domDomCongrSection (I := I) g₀ (finRotate 3)
          (covGrad (I := I) (M := M) g₀ 0 2 S)
        - domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (covGrad (I := I) (M := M) g₀ 0 2 S))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniKRaw_unitModel (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (a b c : E) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x ![c, a, b] =
      (1 / 2 : ℝ) *
        (unitModel (I := I) (M := M) g₀ 3 (covGrad (I := I) (M := M) g₀ 0 2 S) x ![b, a, c]
          + unitModel (I := I) (M := M) g₀ 3 (covGrad (I := I) (M := M) g₀ 0 2 S) x ![a, b, c]
          - unitModel (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x ![c, b, a]) := by
  classical
  set W : SmoothCcTensor g₀ 0 3 := covGrad (I := I) (M := M) g₀ 0 2 S with hW
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E),
      unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀ σ W) x m =
        unitModel (I := I) (M := M) g₀ 3 W x (fun i => m (σ i)) := by
    intro σ m
    rw [domDomCongrSection_unitModel (I := I) g₀ σ W x,
      ContinuousMultilinearMap.domDomCongr_apply]
  have hlin : unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
    ![c, a, b] =
      (1 / 2 : ℝ) *
        (unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀
              (Equiv.swap (0 : Fin 3) 2) W) x ![c, a, b]
          + unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀ (finRotate 3) W) x
              ![c, a, b]
          - unitModel (I := I) (M := M) g₀ 3 (domDomCongrSection (I := I) g₀
              (Equiv.swap (1 : Fin 3) 2) W) x ![c, a, b]) := by
    simp only [koszulCovGradRaw, unitModel, SmoothCcTensor.toSection_smul,
      SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_smul, ContMDiffSection.coe_add,
      ContMDiffSection.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    rfl
  rw [hlin, hperm, hperm, hperm]
  have e1 : (fun i => (![c, a, b] : Fin 3 → E) ((Equiv.swap (0 : Fin 3) 2) i)) =
      ![b, a, c] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (fun i => (![c, a, b] : Fin 3 → E) ((finRotate 3) i)) =
      ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (fun i => (![c, a, b] : Fin 3 → E) ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![c, b, a] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, e3]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniKRaw_unitModel_eq_linearizedKoszul (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (a b c : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      linearizedKoszulCovec (I := I) g₀ S x a b c := by
  rw [palatiniKRaw_unitModel (I := I) (M := M) g₀ S x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x a)
      (tangentSpaceModelContinuousLinearEquiv (I := I) x b)
      (tangentSpaceModelContinuousLinearEquiv (I := I) x c),
    linearizedKoszulCovec_apply (I := I) g₀ S x a b c]

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniInner_sharpKoszul_left (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (a b z : TangentSpace I x) :
    g₁.inner x (sharpRaisedKoszulVec (I := I) g₀ g₁ S x a b) z =
      linearizedKoszulCovec (I := I) g₀ S x a b z := by
  rw [sharpRaisedKoszulVec]
  exact DifferentialGeometry.Geometry.Operator.inner_metricSharp (I := I) g₁ x
    (linearizedKoszulCovec (I := I) g₀ S x a b) z

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniInner_sharpKoszul_right (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (a b z : TangentSpace I x) :
    g₁.inner x z (sharpRaisedKoszulVec (I := I) g₀ g₁ S x a b) =
      linearizedKoszulCovec (I := I) g₀ S x a b z := by
  rw [sharpRaisedKoszulVec]
  exact DifferentialGeometry.Geometry.Operator.inner_metricSharp_right (I := I) g₁ x
    (linearizedKoszulCovec (I := I) g₀ S x a b) z

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniKoszulCc_unitModel_eq_g1_inner (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (a b c : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a b) c := by
  rw [koszulCovecCc_unitModel (I := I) g₀ P x a b c]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ P htie x a b c]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniSlotExtendIter_three_toModel (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 3) (x : M) (D : Tensor0SSpace 3 I x)
    (u : Fin 6 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 X).toSection x) D) u =
      Tensor0SSpace.toModel D ![u 0, u 1, u 2] *
        unitModel (I := I) (M := M) g₀ 3 X x (fun k : Fin 3 => u (Fin.natAdd 3 k)) := by
  let v : Fin 6 → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u i)
  have h := slotExtendIter_three_toModel (I := I) (M := M) g₀ X x D v
  simpa only [v, tangentSpaceModelContinuousLinearEquiv_symm_apply] using h

def sharpGradKoszulPermutationOne : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![3, 4, 0, 1, 5, 2] : Fin 6 → Fin 6) i,
   fun i => (![2, 3, 5, 0, 1, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def sharpGradKoszulPermutationTwo : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![0, 4, 3, 1, 5, 2] : Fin 6 → Fin 6) i,
   fun i => (![0, 3, 5, 2, 1, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def sharpGradKoszulPermutationThree : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![3, 2, 0, 1, 5, 4] : Fin 6 → Fin 6) i,
   fun i => (![2, 3, 1, 0, 5, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def sharpGradKoszulPermutationFour : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![0, 2, 3, 1, 5, 4] : Fin 6 → Fin 6) i,
   fun i => (![0, 3, 1, 2, 5, 4] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma palatiniSGKMvWeight_unitModel_gen (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (P S : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (koszulCovecCc (I := I) g₀ P)))) x m =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 0)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 1)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 2))] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 3)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 4)),
              ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)) m) :
                  Fin 6 → E) (σ 5))] := by
  classical
  set κ3 : SmoothCcTensor g₀ 0 3 := koszulCovGradRaw (I := I) (M := M) g₀ S with hκ3_def
  set Cval : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (koszulCovecCc (I := I) g₀ P).toSection x)
      (unitTensor (I := I) (M := M) x) with hCval_def
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
          (koszulCovecCc (I := I) g₀ P))).toSection x)
      (unitTensor (I := I) (M := M) x) with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel Cval ![w (σ 0), w (σ 1), w (σ 2)] *
          unitModel (I := I) (M := M) g₀ 3 κ3 x
            ![w (σ 3), w (σ 4), w (σ 5)] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
            (koszulCovecCc (I := I) g₀ P))).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr σ
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
              (koszulCovecCc (I := I) g₀ P)).toSection x))
          (unitTensor (I := I) (M := M) x)) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) σ
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
        (koszulCovecCc (I := I) g₀ P)).toSection x)
      (unitTensor (I := I) (M := M) x)]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 6 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
          (koszulCovecCc (I := I) g₀ P)).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3).toSection x) Cval) from by
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [palatiniSlotExtendIter_three_toModel (I := I) (M := M) g₀ κ3 x Cval (fun i => w (σ i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · rw [show unitModel (I := I) (M := M) g₀ 3 κ3 x
          (fun k : Fin 3 => (fun i => w (σ i)) (Fin.natAdd 3 k)) =
          unitModel (I := I) (M := M) g₀ 3 κ3 x
            ![w (σ 3), w (σ 4), w (σ 5)] from by
        refine congrArg _ ?_
        funext k
        fin_cases k <;> rfl]
  rw [show unitModel (I := I) (M := M) g₀ 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 κ3)
            (koszulCovecCc (I := I) g₀ P)))) x =
      Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₁ 4 x Y) from by
    rw [unitModel, hY_def]
    rw [operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₁ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (cometricLmodel (I := I) g₁ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y) m]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  rfl

def sharpGradKoszulWeightedTerm (g₀ g₁ : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 6))
    (P S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
        (koszulCovecCc (I := I) g₀ P)))

omit [SigmaCompactSpace M] in
private lemma palatiniSGKWeights_unitModel_eq_kernel (g₀ g₁ : SmoothRiemannianMetric I M)
    (P S : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (x : M) (p q v0 v1 : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      sharpGradKoszulKernelBilin (I := I) g₀ g₁ S x p q v0 v1 := by
  classical
  have hM1 : unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hM2 : unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hM3 : unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hM4 : unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S =
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
              (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ S))
              (koszulCovecCc (I := I) g₀ P))) from rfl]
    rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x q]]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  have hT1 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p
      (sharpRaisedKoszulVec (I := I) g₀ g₁ S x q v0)) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    conv_lhs => rw [palatiniOrthoFrame_center_repr (I := I) (M := M) g₁ x
      (sharpRaisedKoszulVec (I := I) g₀ g₁ S x q v0)]
    rw [map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, map_smul, smul_apply, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_right (I := I) (M := M) g₀ g₁ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [palatiniKoszulCc_unitModel_eq_g1_inner (I := I) (M := M) g₀ g₁ P htie x p
      (smoothOrthoFrame (I := I) g₁ x e x) v1]
    rw [palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
    ring
  have hT2 : g₁.inner x (sharpRaisedKoszulVec (I := I) g₀ g₁ S x q v0)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x p, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x v0] := by
    conv_lhs => rw [palatiniOrthoFrame_center_repr (I := I) (M := M) g₁ x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_left (I := I) (M := M) g₀ g₁ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x e x)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x p v1)]
    rw [← palatiniKoszulCc_unitModel_eq_g1_inner (I := I) (M := M) g₀ g₁ P htie x p v1
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [← palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q v0
      (smoothOrthoFrame (I := I) g₁ x e x)]
  have hT3 : g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0
      (sharpRaisedKoszulVec (I := I) g₀ g₁ S x q p)) v1 =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1, tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x)] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    conv_lhs => rw [palatiniOrthoFrame_center_repr (I := I) (M := M) g₁ x
      (sharpRaisedKoszulVec (I := I) g₀ g₁ S x q p)]
    rw [map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, map_smul, smul_apply, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_right (I := I) (M := M) g₀ g₁ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [palatiniKoszulCc_unitModel_eq_g1_inner (I := I) (M := M) g₀ g₁ P htie x v0
      (smoothOrthoFrame (I := I) g₁ x e x) v1]
    rw [palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
    ring
  have hT4 : g₁.inner x (sharpRaisedKoszulVec (I := I) g₀ g₁ S x q p)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0 v1) =
      ∑ e : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ P) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x v0, tangentSpaceModelContinuousLinearEquiv (I := I) x v1] *
          unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x q, tangentSpaceModelContinuousLinearEquiv (I := I) x p] := by
    conv_lhs => rw [palatiniOrthoFrame_center_repr (I := I) (M := M) g₁ x
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0 v1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
    rw [palatiniInner_sharpKoszul_left (I := I) (M := M) g₀ g₁ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x e x)
      (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v0 v1)]
    rw [← palatiniKoszulCc_unitModel_eq_g1_inner (I := I) (M := M) g₀ g₁ P htie x v0 v1
      (smoothOrthoFrame (I := I) g₁ x e x)]
    rw [← palatiniKRaw_unitModel_eq_linearizedKoszul (I := I) (M := M) g₀ S x q p
      (smoothOrthoFrame (I := I) g₁ x e x)]
  rw [palatiniUnitModel_sub (I := I) (M := M) g₀ 4 _ _ x,
    palatiniUnitModel_add (I := I) (M := M) g₀ 4 _ _ x,
    palatiniUnitModel_add (I := I) (M := M) g₀ 4 _ _ x,
    sub_apply, add_apply, add_apply]
  rw [hM1, hM2, hM3, hM4]
  rw [sharpGradKoszulKernelBilin_apply (I := I) g₀ g₁ S x p q v0 v1]
  rw [hT1, hT2, hT3, hT4]

omit [SigmaCompactSpace M] in
lemma ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (g₀ g₁ : SmoothRiemannianMetric I M)
    (P S : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) :
    ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ S =
      (2 : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)))) := by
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
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                    x)) D) =
      (2 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                    x) D) := by
    rw [show ((((2 : ℝ) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                    x)) =
        (2 : ℝ) •
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
                    sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
                  (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
                    sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S))))).toSection
                      x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hRHSsmul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ S).toSection x) D) =
      sharpGradKoszulBiContrFib (I := I) g₀ g₁ S x D from rfl]
  rw [show sharpGradKoszulBiContrFib (I := I) g₀ g₁ S x =
      sharpGradKoszulBiContrFibFixedFrame (I := I) g₀ g₁ S
        (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  rw [sharpGradKoszulBiContrFibFixedFrame_toModel (I := I) g₀ g₁ S
    (smoothOrthoFrame (I := I) g₁ x) x D v]
  change (2 * ∑ a, ∑ b,
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x b x)] *
        sharpGradKoszulKernelBilin (I := I) g₀ g₁ S x
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))) = _
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hkernel := palatiniSGKWeights_unitModel_eq_kernel (I := I) (M := M) g₀ g₁ P S htie x
    (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  rw [show unitModel (I := I) (M := M) g₀ 4
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne P S +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo P S) -
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree P S +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour P S)) x
      ![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] =
      sharpGradKoszulKernelBilin (I := I) g₀ g₁ S x
        (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) from by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hkernel]

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniCovGrad_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (v : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (covGrad (I := I) (M := M) g₀ 0 2 (c • T)) x v =
      c * unitModel (I := I) (M := M) g₀ 3 (covGrad (I := I) (M := M) g₀ 0 2 T) x v := by
  rw [covGrad_smul (I := I) (M := M)]
  rw [palatiniUnitModel_smul (I := I) (M := M) g₀ 3 c (covGrad (I := I) (M := M) g₀ 0 2 T) x]
  rw [smul_apply, smul_eq_mul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma palatiniCcTensor02SymmCovGrad3_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (v : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (ccTensor02SymmCovGrad3 (I := I) g₀ (c • T)) x v =
      c * unitModel (I := I) (M := M) g₀ 3 (ccTensor02SymmCovGrad3 (I := I) g₀ T) x v := by
  rw [ccTensor02SymmCovGrad3_def, ccTensor02SymmCovGrad3_def, ccTensor02Symm_smul (I := I) (M := M) g₀ c T]
  exact palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ (ccTensor02Symm (I := I) g₀ T) c x v

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniKoszulCc_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (m : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ (c • T)) x m =
      c * unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x m := by
  let mt : Fin 3 → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)
  rw [show m = ![
      tangentSpaceModelContinuousLinearEquiv (I := I) x (mt 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (mt 1),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (mt 2)] from by
    have hm : m = ![m 0, m 1, m 2] := by
      funext k
      fin_cases k <;> rfl
    simpa only [mt, ContinuousLinearEquiv.apply_symm_apply] using hm]
  rw [koszulCovecCc_unitModel (I := I) g₀ (c • T) x (mt 1) (mt 2) (mt 0),
    koszulCovecCc_unitModel (I := I) g₀ T x (mt 1) (mt 2) (mt 0)]
  rw [palatiniCcTensor02SymmCovGrad3_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCcTensor02SymmCovGrad3_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCcTensor02SymmCovGrad3_unitModel_smul (I := I) (M := M) g₀ T c x]
  ring

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma palatiniKRaw_unitModel_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) (x : M) (m : Fin 3 → E) :
    unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ (c • T)) x m =
      c * unitModel (I := I) (M := M) g₀ 3 (koszulCovGradRaw (I := I) (M := M) g₀ T) x m := by
  rw [show m = ![m 0, m 1, m 2] from by
    funext k
    fin_cases k <;> rfl]
  rw [palatiniKRaw_unitModel (I := I) (M := M) g₀ (c • T) x (m 1) (m 2) (m 0),
    palatiniKRaw_unitModel (I := I) (M := M) g₀ T x (m 1) (m 2) (m 0)]
  rw [palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniCovGrad_unitModel_smul (I := I) (M := M) g₀ T c x]
  ring

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma palatiniSGKMvWeight_smul (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ (c • T) (c • T) =
      (c * c) • sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro t
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hdecomp := tensor0S_zero_rank_eq_smul_unitTensor (I := I) (M := M) x t
  rw [hdecomp, map_smul, map_smul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_apply]
  refine congrArg _ ?_
  change unitModel (I := I) (M := M) g₀ 4
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ (c • T) (c • T)) x m =
    unitModel (I := I) (M := M) g₀ 4
      ((c * c) • sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T) x m
  rw [palatiniUnitModel_smul (I := I) (M := M) g₀ 4 (c * c)
    (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T) x]
  rw [smul_apply, smul_eq_mul]
  rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ (c • T) (c • T) =
      ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ (c • T)))
            (koszulCovecCc (I := I) g₀ (c • T)))) from rfl]
  rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ σ T T =
      ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (koszulCovecCc (I := I) g₀ T))) from rfl]
  rw [palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ σ (c • T) (c • T) x m,
    palatiniSGKMvWeight_unitModel_gen (I := I) (M := M) g₀ g₁ σ T T x m]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [palatiniKoszulCc_unitModel_smul (I := I) (M := M) g₀ T c x,
    palatiniKRaw_unitModel_smul (I := I) (M := M) g₀ T c x]
  ring

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma palatiniSGKWeights_pair_smul (g₀ g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne (c • T) (c • T) +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo (c • T) (c • T)) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree (c • T) (c • T) +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour (c • T) (c • T)) =
      (c * c) •
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) := by
  rw [palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T c,
    palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T c,
    palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T c,
    palatiniSGKMvWeight_smul (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T c]
  rw [← smul_add, ← smul_add, ← smul_sub]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniXiChain_toModel (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x) (w : Fin 6 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) w =
      Tensor0SSpace.toModel D
          ![(fun i => w (termPairTraceSlotPerm6 i)) 0, (fun i => w (termPairTraceSlotPerm6 i)) 1] *
        unitModel (I := I) (M := M) g₀ 4 X x
          (fun k : Fin 4 => (fun i => w (termPairTraceSlotPerm6 i)) (Fin.natAdd 2 k)) := by
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) =
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        tensorRSDomDomCongr termPairTraceSlotPerm6
          ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x)) D) from by
    rw [rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply (I := I) (M := M) termPairTraceSlotPerm6
    ((slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  exact palatiniSlotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
    (fun i => w (termPairTraceSlotPerm6 i))

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma sharpGradKoszulDecomposition_smul (g₀ g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne (c • T) (c • T) +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo (c • T) (c • T)) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree (c • T) (c • T) +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour (c • T) (c • T)))) =
    (c * c) • rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))) := by
  classical
  rw [palatiniSGKWeights_pair_smul (I := I) (M := M) g₀ g₁ T c]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (((c * c) • rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)) D)
                =
      (c * c) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
              (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)
                  D) from by
    rw [show ((((c * c) • rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)) =
        (c * c) • ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
              (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x)
                  from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniXiChain_toModel (I := I) (M := M) g₀ ((c * c) •
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))) x D w,
    palatiniXiChain_toModel (I := I) (M := M) g₀
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) x D w]
  rw [palatiniUnitModel_smul (I := I) (M := M) g₀ 4 (c * c)
    ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) x]
  rw [smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniTensorProd_toModel (x : M) (D : Tensor0SSpace 2 I x)
    (W : Tensor0SSpace 4 I x) (u : Fin 6 → E) :
    Tensor0SSpace.toModel (tensorProdWithCLM (I := I) 2 4 x D W) u =
      Tensor0SSpace.toModel D ![u 0, u 1] *
        Tensor0SSpace.toModel W ![u 2, u 3, u 4, u 5] := by
  rw [tensorProdWithCLM_apply (I := I) 2 4 x D W, Tensor0SSpace.toModel_ofModel]
  rw [Bundle.continuousMultilinearMap.modelProduct_apply]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl
  · refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniSGKProd_toSection (g₀ : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D =
      Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr termPairTraceSlotPerm6
          (Tensor0SSpace.toModel (tensorProdWithCLM (I := I) 2 4 x D
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x)
              (unitTensor (I := I) (M := M) x))))) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  beta_reduce
  rw [Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [palatiniTensorProd_toModel (I := I) (M := M) x D]
  rw [palatiniXiChain_toModel (I := I) (M := M) g₀ X x D w]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl
  · rw [show unitModel (I := I) (M := M) g₀ 4 X x
        (fun k : Fin 4 => (fun i => w (termPairTraceSlotPerm6 i)) (Fin.natAdd 2 k)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from X.toSection x)
            (unitTensor (I := I) (M := M) x))
          (fun k : Fin 4 => (fun i => w (termPairTraceSlotPerm6 i)) (Fin.natAdd 2 k)) from rfl]
    refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem palatiniJointTotalSpace0S_add_local {d : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (B p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (A p + B p))
      ((Set.univ : Set M) ×ˢ S) := by
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SModel d ℝ E)
    (fun z : M => Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SSpace d I z)).mp (hB p₀ hp₀)
  refine (hA'.2.add hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_add (A p) (B p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_add
      (A p₀) (B p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem palatiniJointTotalSpace0S_sub_local {d : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (B p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SSpace d I z) p.1 (A p - B p))
      ((Set.univ : Set M) ×ˢ S) := by
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (Tensor0SModel d ℝ E)
    (fun z : M => Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SSpace d I z)).mp (hB p₀ hp₀)
  refine (hA'.2.sub hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_sub (A p) (B p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_sub
      (A p₀) (B p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem palatiniTensorProdField_jointContMDiffOn (m k : ℕ) {S : Set ℝ}
    (P : ∀ p : M × ℝ, Tensor0SSpace m I p.1)
    (Q : ∀ p : M × ℝ, Tensor0SSpace k I p.1)
    (hP : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel m ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel m ℝ E)
        (E := fun z : M => Tensor0SSpace m I z) p.1 (P p))
      ((Set.univ : Set M) ×ˢ S))
    (hQ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel k ℝ E)
        (E := fun z : M => Tensor0SSpace k I z) p.1 (Q p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (m + k) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel (m + k) ℝ E)
        (E := fun z : M => Tensor0SSpace (m + k) I z) p.1
        (tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)))
      ((Set.univ : Set M) ×ˢ S) := by
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hP' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel m ℝ E)
    (E := fun z : M => Tensor0SSpace m I z)).mp (hP p₀ hp₀)
  have hQ' := (Bundle.contMDiffWithinAt_totalSpace (F := Tensor0SModel k ℝ E)
    (E := fun z : M => Tensor0SSpace k I z)).mp (hQ p₀ hp₀)
  have h_combine : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Tensor0SModel (m + k) ℝ E) ∞
      (fun p : M × ℝ => Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SSpace m I z) x₀ ⟨p.1, P p⟩).2)
        ((trivializationAt (Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SSpace k I z) x₀ ⟨p.1, Q p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    ((contMDiffWithinAt_const (c := Bundle.continuousMultilinearMap.modelProductL
        (𝕜 := ℝ) (F := E) m k)).clm_apply hP'.2).clm_apply hQ'.2
  have hpointwise : ∀ p : M × ℝ,
      p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet →
      (trivializationAt (Tensor0SModel (m + k) ℝ E)
        (fun z : M => Tensor0SSpace (m + k) I z) x₀
        ⟨p.1, tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)⟩).2 =
      Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SSpace m I z) x₀ ⟨p.1, P p⟩).2)
        ((trivializationAt (Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SSpace k I z) x₀ ⟨p.1, Q p⟩).2) := by
    intro p hx
    apply ContinuousMultilinearMap.ext
    intro v
    rw [Bundle.continuousMultilinearMap.modelProductL_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ p.1 with hsymmL
    change (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
        (Tensor0SSpace.toModel (P p))
        (Tensor0SSpace.toModel (Q p)))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (symmL (v i))) = _
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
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


omit [SigmaCompactSpace M] in
theorem ricciCovariantTermSharpGradKoszulResidualField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)) (δ := δ) (δ' := δ) := by
  classical
  have hperY : ∀ (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1
          (sharpGradKoszulBiContrFib (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) (p.2 • T) p.1 (Y p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro Y
    have hZjoint : ∀ (τ : Equiv.Perm (Fin 6)),
        ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
          (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
            (E := fun z : M => Tensor0SSpace 6 I z) q.1
            (unitEvalSection (I := I) (M := M) g₀ 6
              (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                    (koszulCovGradRaw (I := I) (M := M) g₀ T))
                  (koszulCovecCc (I := I) g₀ T))) q.1))
          ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := fun τ =>
      ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 6
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (koszulCovecCc (I := I) g₀ T)))).comp_contMDiffOn
        contMDiffOn_fst).mono (Set.subset_univ _)
    have hV1 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)
      (hZjoint sharpGradKoszulPermutationOne)
    have hV2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)
      (hZjoint sharpGradKoszulPermutationTwo)
    have hV3 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)
      (hZjoint sharpGradKoszulPermutationThree)
    have hV4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)
      (hZjoint sharpGradKoszulPermutationFour)
    have hX12 := palatiniJointTotalSpace0S_add_local (I := I) (M := M) (d := 4)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ hV1 hV2
    have hX34 := palatiniJointTotalSpace0S_add_local (I := I) (M := M) (d := 4)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ hV3 hV4
    have hX := palatiniJointTotalSpace0S_sub_local (I := I) (M := M) (d := 4)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) _ _ hX12 hX34
    have hYj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) q.1 (Y q.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hTP := palatiniTensorProdField_jointContMDiffOn (I := I) (M := M) 2 4
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (fun q : M × ℝ => Y q.1)
      (fun q : M × ℝ => ((cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)) -
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1))))
      hYj hX
    have hRX := domDomCongrField_jointContMDiffOn (I := I) (M := M) (d := 6) termPairTraceSlotPerm6
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (fun q : M × ℝ => tensorProdWithCLM (I := I) 2 4 q.1 (Y q.1)
        ((cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)) -
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1))))
      hTP
    have hDT4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := q.1)
          (ContinuousMultilinearMap.domDomCongr termPairTraceSlotPerm6
            (Tensor0SSpace.toModel (tensorProdWithCLM (I := I) 2 4 q.1 (Y q.1)
              ((cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)) -
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)))))))
      hRX
    have hDT2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := q.1)
          (ContinuousMultilinearMap.domDomCongr termPairTraceSlotPerm6
            (Tensor0SSpace.toModel (tensorProdWithCLM (I := I) 2 4 q.1 (Y q.1)
              ((cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)) -
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1))))))))
      hDT4
    have hsmul := palatiniJointTotalSpace0S_smulFun_local (I := I) (M := M) (d := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (f := fun s : ℝ => (2 : ℝ) * (s * s))
      ((contDiff_const.mul (contDiff_id.mul contDiff_id) :
        ContDiff ℝ ∞ (fun s : ℝ => (2 : ℝ) * (s * s))))
      (fun q : M × ℝ => cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
        (cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := q.1)
          (ContinuousMultilinearMap.domDomCongr termPairTraceSlotPerm6
            (Tensor0SSpace.toModel (tensorProdWithCLM (I := I) 2 4 q.1 (Y q.1)
              ((cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)) -
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) +
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1)))))))))
      hDT2
    refine hsmul.congr (fun q hq => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) q.1 t) ?_
    have hs : q.2 ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) := hq.2
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2).inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (q.2 • T) y v w := by
      intro y v w
      have h0 := metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs y v w
      rwa [show convexPerturbation (I := I) g₀ T 0 q.2 = q.2 • T from by
        rw [convexPerturbation, smul_zero, zero_add]] at h0
    have h1 : sharpGradKoszulBiContrFib (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) (q.2 • T) q.1 (Y q.1) =
        (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
          (((2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne (q.2 • T) (q.2 • T) +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo (q.2 • T) (q.2 • T)) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree (q.2 • T) (q.2 • T) +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour (q.2 • T)
                    (q.2 • T)))))).toSection q.1)) (Y q.1) := by
      rw [← ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)
        (q.2 • T) (q.2 • T) htie]
      rfl
    rw [h1]
    rw [sharpGradKoszulDecomposition_smul (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) T q.2]
    rw [operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 (q.2 * q.2)
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))]
    rw [show ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        (((2 : ℝ) • (q.2 * q.2) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1))
                    (Y q.1)) =
        ((2 : ℝ) * (q.2 * q.2)) •
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
              (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1))
                    (Y q.1)) from by
      rw [show ((((2 : ℝ) • (q.2 * q.2) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1)) =
          (2 : ℝ) • (q.2 * q.2) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1) from by
        rw [SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_smul]; rfl]
      rw [show (((2 : ℝ) • (q.2 * q.2) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1)) : _) =
          ((2 : ℝ) * (q.2 * q.2)) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1) from by
        rw [smul_smul]]
      rfl]
    refine congrArg (fun t => ((2 : ℝ) * (q.2 * q.2)) • t) ?_
    rw [show ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))))).toSection q.1))
                    (Y q.1)) =
        cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
          (cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
            ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T)))).toSection q.1)
                    (Y q.1))) from by
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [palatiniSGKProd_toSection (I := I) (M := M) g₀
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T)) q.1 (Y q.1)]
    refine congrArg (fun t => cometricDoubleTraceFib (I := I)
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
      (cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1 t)) ?_
    refine congrArg (fun t => Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := q.1)
      (ContinuousMultilinearMap.domDomCongr termPairTraceSlotPerm6
        (Tensor0SSpace.toModel (tensorProdWithCLM (I := I) 2 4 q.1 (Y q.1) t)))) ?_
    rw [show ((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T) -
                (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T +
                  sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T))).toSection q.1))
        (unitTensor (I := I) (M := M) q.1) =
        (((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T).toSection q.1)
          (unitTensor (I := I) (M := M) q.1) +
          (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T).toSection q.1)
          (unitTensor (I := I) (M := M) q.1)) -
          ((show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T).toSection q.1)
          (unitTensor (I := I) (M := M) q.1) +
          (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T).toSection q.1)
          (unitTensor (I := I) (M := M) q.1))) from by
      rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add,
        SmoothCcTensor.toSection_add]
      rfl]
    rw [show (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T).toSection q.1)
        (unitTensor (I := I) (M := M) q.1) =
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) from by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationOne T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [show (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T).toSection q.1)
        (unitTensor (I := I) (M := M) q.1) =
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) from by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationTwo T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [show (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T).toSection q.1)
        (unitTensor (I := I) (M := M) q.1) =
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) from by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationThree T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      rfl]
    rw [show (show Tensor0SSpace 0 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T).toSection q.1)
        (unitTensor (I := I) (M := M) q.1) =
        cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          (unitEvalSection (I := I) (M := M) g₀ 6
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) q.1) from by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) sharpGradKoszulPermutationFour T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                  (koszulCovGradRaw (I := I) (M := M) g₀ T))
                (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      rfl]
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => sharpGradKoszulBiContrFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) (p.2 • T) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) hperY
  refine hCLM.congr (fun p _ => ?_)
  rfl


omit [SigmaCompactSpace M] in
theorem ricciContractionRemainderField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ricciContractionRemainderField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)) (δ := δ) (δ' := δ) := by
  classical
  have hperY : ∀ (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1
          (ricciContractionBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2)
            (p.2 • T) p.1 (Y p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro Y
    have hXiApp : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
          (E := fun z : M => Tensor0SSpace 6 I z) x
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) (Y x))) :=
      ContMDiff.clm_bundle_apply (b := id)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection.contMDiff Y.contMDiff
    have hXiJoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
          (E := fun z : M => Tensor0SSpace 6 I z) q.1
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (hXiApp.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hcdtf4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1)) hXiJoint
    have hcdtf2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
        ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1))) hcdtf4
    have hsmul := palatiniJointTotalSpace0S_smulFun_local (I := I) (M := M) (d := 2)
      (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (f := fun s : ℝ => (-(1 / 2) : ℝ) * s)
      ((contDiff_const.mul contDiff_id :
        ContDiff ℝ ∞ (fun s : ℝ => (-(1 / 2) : ℝ) * s)))
      (fun q : M × ℝ => cometricDoubleTraceFib (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
        (cometricDoubleTraceFib (I := I)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1))))
      hcdtf2
    refine hsmul.congr (fun q _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) q.1 t) ?_
    have h1 : ricciContractionBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)
        (q.2 • T) q.1 (Y q.1) =
        (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
          (((-(1 / 2) : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (q.2 • T) +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ (q.2 • T))))).toSection q.1))
          (Y q.1) := by
      rw [← palatiniRicciContraction_eq_decomposition (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) (q.2 • T)]
      rfl
    rw [h1]
    rw [palatiniRicciContractionXi_smul (I := I) (M := M) g₀ T q.2]
    rw [operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 q.2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))]
    rw [show ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        (((-(1 / 2) : ℝ) • q.2 • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) (Y q.1)) =
        ((-(1 / 2) : ℝ) * q.2) • ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) (Y q.1))
                    from by
      rw [show ((((-(1 / 2) : ℝ) • q.2 • ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) =
          (-(1 / 2) : ℝ) • q.2 • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1) from by
        rw [SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_smul]; rfl]
      rw [show (((-(1 / 2) : ℝ) • q.2 • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) : _) =
          ((-(1 / 2) : ℝ) * q.2) • ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1) from by
        rw [smul_smul]]
      rfl]
    refine congrArg (fun t => ((-(1 / 2) : ℝ) * q.2) • t) ?_
    rw [show ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection q.1)) (Y q.1)) =
        cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
          (cometricDoubleTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 4 q.1
            ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 6 I q.1 from
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                    palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection q.1) (Y q.1)))
                      from by
      rw [operatorFieldComposition_toSection]
      rfl]
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => ricciContractionBiContrFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) (p.2 • T) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) hperY
  refine hCLM.congr (fun p _ => ?_)
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/KoszulResidualSmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/ResidualCoefficientUniformBounds.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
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

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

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

private lemma real_sixteen_K_bound {S S12 S34 W1 W2 W3 W4 K : ℝ}
    (h1 : W1 ≤ K) (h2 : W2 ≤ K) (h3 : W3 ≤ K) (h4 : W4 ≤ K)
    (h12 : S12 ≤ 2 * W1 + 2 * W2) (h34 : S34 ≤ 2 * W3 + 2 * W4)
    (hs : S ≤ 2 * S12 + 2 * S34) : S ≤ 16 * K := by
  linarith

private lemma real_ten_R2_bound {S AB A B C R2 : ℝ}
    (h1 : S ≤ 2 * AB + 2 * C) (h2 : AB ≤ 2 * A + 2 * B)
    (hA : A ≤ R2) (hB : B ≤ R2) (hC : C ≤ R2) : S ≤ 10 * R2 := by
  linarith

private lemma real_quarter_ten_bound {S R2 : ℝ} (hS : S ≤ 10 * R2) (hS0 : 0 ≤ S) :
    (1 / 2 : ℝ) ^ 2 * S ≤ 10 * R2 := by
  nlinarith [hS, hS0]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma palatiniRiemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) := by
  classical
  set W : SmoothCcTensor g₀ 0 3 := ccTensor02SymmCovGrad3 (I := I) g₀ T with hW
  set DA : SmoothCcTensor g₀ 0 3 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2) W with hDA
  set DB : SmoothCcTensor g₀ 0 3 := domDomCongrSection (I := I) g₀ (finRotate 3) W with hDB
  set DC : SmoothCcTensor g₀ 0 3 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2) W with hDC
  have hpermW : ∀ σ : Equiv.Perm (Fin 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i
          (domDomCongrSection (I := I) g₀ σ W)).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) := by
    intro σ
    rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ W i x]
    rw [hW]
    rw [show ccTensor02SymmCovGrad3 (I := I) g₀ T =
        covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) g₀ T) from rfl]
    have hcomm := riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 0 2 i
      (ccTensor02Symm (I := I) g₀ T) x
    rw [hcomm]
    exact palatiniRiemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T (i + 1) x
  have hkos : koszulCovecCc (I := I) g₀ T = (1 / 2 : ℝ) • (DA + DB - DC) := by
    rw [koszulCovecCc, hDA, hDB, hDC, hW]
  have hsub : iteratedCovGrad (I := I) g₀ 0 3 i (DA + DB - DC) =
      iteratedCovGrad (I := I) g₀ 0 3 i DA + iteratedCovGrad (I := I) g₀ 0 3 i DB -
        iteratedCovGrad (I := I) g₀ 0 3 i DC := by
    rw [sub_eq_add_neg, sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_neg]
  have htoSec : ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovecCc (I := I) g₀ T)).toSection x :
        TensorRSSpace 0 (3 + i) I x) =
      (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x -
        (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) := by
    rw [hkos, iteratedCovGrad_smul_real, hsub]
    rw [show (((1 / 2 : ℝ) • (iteratedCovGrad (I := I) g₀ 0 3 i DA +
          iteratedCovGrad (I := I) g₀ 0 3 i DB -
          iteratedCovGrad (I := I) g₀ 0 3 i DC)).toSection x) =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 0 3 i DA +
          iteratedCovGrad (I := I) g₀ 0 3 i DB -
          iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rw [show ((iteratedCovGrad (I := I) g₀ 0 3 i DA +
          iteratedCovGrad (I := I) g₀ 0 3 i DB -
          iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) =
        (iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x +
          (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x -
          (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x from by
      rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add]; rfl]
  set PA := (iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x with hPA
  set PB := (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x with hPB
  set PC := (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x with hPC
  set R2 : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) with hR2
  have hbA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PA ≤ R2 :=
    hpermW (Equiv.swap (0 : Fin 3) 2)
  have hbB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PB ≤ R2 :=
    hpermW (finRotate 3)
  have hbC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC ≤ R2 :=
    hpermW (Equiv.swap (1 : Fin 3) 2)
  rw [htoSec, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (3 + i) x]
  have hnegC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (-PC) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC :=
    palatiniRiemannianFiberNormSq_neg (I := I) (M := M) g₀ 0 (3 + i) x PC
  have hR2_nn : 0 ≤ R2 := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 1)) x _
  have hsum : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB - PC) ≤
      10 * R2 := by
    have h1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    exact real_ten_R2_bound h1 h2 hbA hbB hbC
  exact real_quarter_ten_bound hsum
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB - PC))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma riemannianFiberNormSq_iteratedCovGrad_bdKRaw_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i (koszulCovGradRaw (I := I) (M := M) g₀ T)).toSection x)
          ≤
      10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) := by
  classical
  set W : SmoothCcTensor g₀ 0 3 := covGrad (I := I) (M := M) g₀ 0 2 T with hW
  set DA : SmoothCcTensor g₀ 0 3 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2) W with hDA
  set DB : SmoothCcTensor g₀ 0 3 := domDomCongrSection (I := I) g₀ (finRotate 3) W with hDB
  set DC : SmoothCcTensor g₀ 0 3 :=
    domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2) W with hDC
  have hpermW : ∀ σ : Equiv.Perm (Fin 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 3 i
          (domDomCongrSection (I := I) g₀ σ W)).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) := by
    intro σ
    rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ W i x]
    rw [hW]
    have hcomm := riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 0 2 i T x
    rw [hcomm]
  have hkos : koszulCovGradRaw (I := I) (M := M) g₀ T = (1 / 2 : ℝ) • (DA + DB - DC) := by
    rw [koszulCovGradRaw, hDA, hDB, hDC, hW]
  have hsub : iteratedCovGrad (I := I) g₀ 0 3 i (DA + DB - DC) =
      iteratedCovGrad (I := I) g₀ 0 3 i DA + iteratedCovGrad (I := I) g₀ 0 3 i DB -
        iteratedCovGrad (I := I) g₀ 0 3 i DC := by
    rw [sub_eq_add_neg, sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_neg]
  have htoSec : ((iteratedCovGrad (I := I) g₀ 0 3 i
        (koszulCovGradRaw (I := I) (M := M) g₀ T)).toSection x :
        TensorRSSpace 0 (3 + i) I x) =
      (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x +
        (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x -
        (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) := by
    rw [hkos, iteratedCovGrad_smul_real, hsub]
    rw [show (((1 / 2 : ℝ) • (iteratedCovGrad (I := I) g₀ 0 3 i DA +
          iteratedCovGrad (I := I) g₀ 0 3 i DB -
          iteratedCovGrad (I := I) g₀ 0 3 i DC)).toSection x) =
        (1 / 2 : ℝ) • ((iteratedCovGrad (I := I) g₀ 0 3 i DA +
          iteratedCovGrad (I := I) g₀ 0 3 i DB -
          iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rw [show ((iteratedCovGrad (I := I) g₀ 0 3 i DA +
          iteratedCovGrad (I := I) g₀ 0 3 i DB -
          iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x) =
        (iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x +
          (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x -
          (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x from by
      rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add]; rfl]
  set PA := (iteratedCovGrad (I := I) g₀ 0 3 i DA).toSection x with hPA
  set PB := (iteratedCovGrad (I := I) g₀ 0 3 i DB).toSection x with hPB
  set PC := (iteratedCovGrad (I := I) g₀ 0 3 i DC).toSection x with hPC
  set R2 : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 1)) x
    ((iteratedCovGrad (I := I) g₀ 0 2 (i + 1) T).toSection x) with hR2
  have hbA : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PA ≤ R2 :=
    hpermW (Equiv.swap (0 : Fin 3) 2)
  have hbB : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PB ≤ R2 :=
    hpermW (finRotate 3)
  have hbC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC ≤ R2 :=
    hpermW (Equiv.swap (1 : Fin 3) 2)
  rw [htoSec, DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (3 + i) x]
  have hnegC : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (-PC) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x PC :=
    palatiniRiemannianFiberNormSq_neg (I := I) (M := M) g₀ 0 (3 + i) x PC
  have hR2_nn : 0 ≤ R2 := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + (i + 1)) x _
  have hsum : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB - PC) ≤
      10 * R2 := by
    have h1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    exact real_ten_R2_bound h1 h2 hbA hbB hbC
  exact real_quarter_ten_bound hsum
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + i) x (PA + PB - PC))

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
theorem exists_sobolevConst_riemannianFiberNormSq_covGrad_T_le_sq (g₀ : SmoothRiemannianMetric I M)
    (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) :
    ∃ Csob : ℝ, 0 ≤ Csob ∧
      ∀ (T : SmoothCcTensor g₀ 0 2) {R : ℝ} (_hR : 0 ≤ R),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ≤
            (Csob * R) ^ 2 := by
  classical
  obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
    exists_Csob_convexPerturbation_pointwise_C2_le (I := I) (M := M) (E := E) g₀ a ha_super
  refine ⟨Csob, hCsob_nn, ?_⟩
  intro T R hR hball x
  have hball0 : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (0 : SmoothCcTensor g₀ 0 2)‖ ≤ R := by
    intro j hj
    rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • T from (zero_smul ℝ T).symm,
      iteratedCovGrad_smul_real, norm_smul, Real.norm_eq_abs, abs_zero, zero_mul]
    exact hR
  have hsum := hCsob T 0 hR hball hball0 1 ⟨by norm_num, le_refl 1⟩ x
  have hterms : ∀ k ∈ Finset.range 3, 0 ≤
      (letI : Bundle.RiemannianBundle
          (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + k) I b) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + k)
      ‖(iteratedCovGrad (I := I) g₀ 0 2 k
          (convexPerturbation (I := I) g₀ T 0 1)).toSection x‖) := by
    intro k _
    let : Bundle.RiemannianBundle
        (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + k) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + k)
    exact norm_nonneg _
  have h0 := le_trans (Finset.single_le_sum hterms
    (show (1 : ℕ) ∈ Finset.range 3 from Finset.mem_range.mpr (by norm_num))) hsum
  have hcp1 : convexPerturbation (I := I) g₀ T 0 1 = T := by
    rw [convexPerturbation, smul_zero, zero_add, one_smul]
  rw [hcp1] at h0
  let : Bundle.RiemannianBundle (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + 1) I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + 1)
  have h0' : ‖((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      Tensor0SBundle.TensorRSSpace 0 (2 + 1) I x)‖ ≤ Csob * R := h0
  have hb : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) =
      ‖((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
        Tensor0SBundle.TensorRSSpace 0 (2 + 1) I x)‖ ^ 2 :=
    riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x)
  have hnn : (0 : ℝ) ≤ ‖((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      Tensor0SBundle.TensorRSSpace 0 (2 + 1) I x)‖ :=
    norm_nonneg _
  nlinarith [h0', hb, hnn, mul_nonneg hCsob_nn hR]


theorem koszul_residual_uniform_bound_on_metric_path
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)).toSection x) ≤ Λ := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₁_lt
  obtain ⟨C4, hC4_nn, hC4⟩ := palatiniPureDT_tgrid (I := I) (M := M) g₀ 4 hδ₁_lt
  obtain ⟨Csob1, hCsob1_nn, hcap1⟩ :=
    exists_sobolevConst_riemannianFiberNormSq_covGrad_T_le_sq (I := I) (M := M) (E := E) g₀ a ha_super
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set ZB : ℝ := fr * (fr * (fr *
    ((10 * (Csob1 * R) ^ 2) * (10 * (Csob1 * R) ^ 2)))) with hZB_def
  have hZB_nn : 0 ≤ ZB := by positivity
  refine ⟨4 * (CP 0 * (fr * (fr * (16 * (C4 0 * ZB))))),
    mul_nonneg (by norm_num) (mul_nonneg (hCP_nn 0) (mul_nonneg hfr_nn (mul_nonneg hfr_nn
      (mul_nonneg (by norm_num) (mul_nonneg (hC4_nn 0) hZB_nn))))), ?_⟩
  intro T δ hδ_le hδ hδZ hball s hs x
  by_cases hM : Nonempty M
  swap
  · exact ((not_nonempty_iff.mp hM).false x).elim
  obtain ⟨x₀⟩ := hM
  have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
  have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  obtain ⟨hs0, hs1⟩ := hs
  have htie0 : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (s • T) y v w := by
    intro y v w
    have h0 := htie0 y v w
    rwa [show convexPerturbation (I := I) g₀ T 0 s = s • T from by
      rw [convexPerturbation, smul_zero, zero_add]] at h0
  have hfield : ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T) =
      ((2 : ℝ) * (s * s)) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))) := by
    rw [ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
      (s • T) (s • T) htie]
    rw [sharpGradKoszulDecomposition_smul (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T s]
    rw [operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 (s * s)
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))]
    rw [smul_smul]
  rw [hfield]
  rw [show ((((2 : ℝ) * (s * s)) •
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))).toSection x) =
      ((2 : ℝ) * (s * s)) •
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))).toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 2 2 x]
  have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
  have hs2 : s * s ≤ 1 := by nlinarith
  have hsq1 : ((2 : ℝ) * (s * s)) ^ 2 ≤ 4 := by nlinarith [hss, hs2]
  have hcomp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
          ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection
            x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
          ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))).toSection x) := by
    rw [operatorFieldComposition_toSection]
    exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 2 6 2 x _ _
  have hPTO : riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
      ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤
        CP 0 := by
    have h := hCP (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
      (convexPerturbation (I := I) g₀ T 0 s) htie0 hδ_le' hδ0 hδP 0 x
    rw [iteratedCovGrad_zero] at h
    refine le_trans h (le_of_eq ?_)
    rw [Combinatorics.antidiagonalTupleGridWindow, Finset.sum_range_one,
      Combinatorics.antidiagonalTupleGrid_zero, mul_one]
  have hDT4cap : riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
      ((cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        4).toSection x) ≤ C4 0 := by
    have h := hC4 (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
      (convexPerturbation (I := I) g₀ T 0 s) htie0 hδ_le' hδ0 hδP 0 x
    rw [iteratedCovGrad_zero] at h
    refine le_trans h (le_of_eq ?_)
    rw [Combinatorics.antidiagonalTupleGridWindow, Finset.sum_range_one,
      Combinatorics.antidiagonalTupleGrid_zero, mul_one]
  have hcapT1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ≤ (Csob1 * R) ^ 2 :=
    hcap1 T hR hball x
  have hKRawcap : riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
      ((koszulCovGradRaw (I := I) (M := M) g₀ T).toSection x) ≤
      10 * (Csob1 * R) ^ 2 := by
    have h := riemannianFiberNormSq_iteratedCovGrad_bdKRaw_le (I := I) (M := M) g₀ T 0 x
    rw [iteratedCovGrad_zero] at h
    refine le_trans h ?_
    have h10 : (0 : ℝ) ≤ 10 := by norm_num
    exact mul_le_mul_of_nonneg_left hcapT1 h10
  have hKcap : riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
      ((koszulCovecCc (I := I) g₀ T).toSection x) ≤
      10 * (Csob1 * R) ^ 2 := by
    have h := palatiniRiemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le (I := I) (M := M) g₀ T 0 x
    rw [iteratedCovGrad_zero] at h
    refine le_trans h ?_
    have h10 : (0 : ℝ) ≤ 10 := by norm_num
    exact mul_le_mul_of_nonneg_left hcapT1 h10
  have hslotK : riemannianFiberNormSq (I := I) (M := M) g₀ 3 6 x
      ((slotExtendIter (I := I) (M := M) g₀ 0 3 3
        (koszulCovGradRaw (I := I) (M := M) g₀ T)).toSection x) ≤
      fr * (fr * (fr * (10 * (Csob1 * R) ^ 2))) := by
    have h3 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 5
      (slotExtendIter (I := I) (M := M) g₀ 0 3 2 (koszulCovGradRaw (I := I) (M := M) g₀ T)) 0 x
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h3
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 4
      (slotExtendIter (I := I) (M := M) g₀ 0 3 1 (koszulCovGradRaw (I := I) (M := M) g₀ T)) 0 x
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h2
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 3
      (koszulCovGradRaw (I := I) (M := M) g₀ T) 0 x
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h1
    have hnn2 : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 2 5 x
        ((slotExtendIter (I := I) (M := M) g₀ 0 3 2
          (koszulCovGradRaw (I := I) (M := M) g₀ T)).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 5 x _
    have hnn1 : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 1 4 x
        ((slotExtendIter (I := I) (M := M) g₀ 0 3 1
          (koszulCovGradRaw (I := I) (M := M) g₀ T)).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 4 x _
    refine le_trans h3 ?_
    refine mul_le_mul_of_nonneg_left (le_trans h2 ?_) hfr_nn
    refine mul_le_mul_of_nonneg_left (le_trans h1 ?_) hfr_nn
    exact mul_le_mul_of_nonneg_left hKRawcap hfr_nn
  have hZcap : ∀ τ : Equiv.Perm (Fin 6),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (koszulCovecCc (I := I) g₀ T))).toSection x) ≤ ZB := by
    intro τ
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (koszulCovecCc (I := I) g₀ T))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (koszulCovecCc (I := I) g₀ T)).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
        g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
            (koszulCovecCc (I := I) g₀ T)))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) 0 x
      rwa [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
    rw [hperm]
    have hc2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T)).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 6 x
            ((slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ T)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((koszulCovecCc (I := I) g₀ T).toSection x) := by
      rw [operatorFieldComposition_toSection]
      exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 3 6 x _ _
    refine le_trans hc2 ?_
    rw [hZB_def]
    have hknn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((koszulCovecCc (I := I) g₀ T).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 3 x _
    have hslnn : (0 : ℝ) ≤ fr * (fr * (fr * (10 * (Csob1 * R) ^ 2))) := by positivity
    refine le_trans (mul_le_mul hslotK hKcap hknn hslnn) (le_of_eq (by ring))
  have hW1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T).toSection x) ≤ C4 0 * ZB := by
    have hcw : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
            ((cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              4).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
            ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) := by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 6 4 x _ _
    refine le_trans hcw ?_
    have hz := hZcap sharpGradKoszulPermutationOne
    have hznn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationOne
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 6 x _
    refine le_trans (mul_le_mul_of_nonneg_right hDT4cap hznn) ?_
    exact mul_le_mul_of_nonneg_left hz (hC4_nn 0)
  have hW2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T).toSection x) ≤ C4 0 * ZB := by
    have hcw : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
            ((cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              4).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
            ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) := by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 6 4 x _ _
    refine le_trans hcw ?_
    have hz := hZcap sharpGradKoszulPermutationTwo
    have hznn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationTwo
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 6 x _
    refine le_trans (mul_le_mul_of_nonneg_right hDT4cap hznn) ?_
    exact mul_le_mul_of_nonneg_left hz (hC4_nn 0)
  have hW3 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T).toSection x) ≤ C4 0 * ZB := by
    have hcw : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
            ((cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              4).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
            ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) := by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 6 4 x _ _
    refine le_trans hcw ?_
    have hz := hZcap sharpGradKoszulPermutationThree
    have hznn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationThree
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 6 x _
    refine le_trans (mul_le_mul_of_nonneg_right hDT4cap hznn) ?_
    exact mul_le_mul_of_nonneg_left hz (hC4_nn 0)
  have hW4 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T).toSection x) ≤ C4 0 * ZB := by
    have hcw : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
            ((cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              4).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
            ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) := by
      rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T =
          ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
            (cometricDoubleTraceCc (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))) from rfl]
      rw [operatorFieldComposition_toSection]
      exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 6 4 x _ _
    refine le_trans hcw ?_
    have hz := hZcap sharpGradKoszulPermutationFour
    have hznn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 sharpGradKoszulPermutationFour
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 6 x _
    refine le_trans (mul_le_mul_of_nonneg_right hDT4cap hznn) ?_
    exact mul_le_mul_of_nonneg_left hz (hC4_nn 0)
  have hXsplit : ((((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))).toSection x : TensorRSSpace 0 4 I x) =
      (((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T).toSection x +
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T).toSection x) -
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T).toSection x +
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T).toSection x)) := by
    rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_add]
    rfl
  have hXval : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))).toSection x) ≤ 16 * (C4 0 * ZB) := by
    rw [hXsplit]
    have hadd12 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T).toSection x)
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T).toSection x)
    have hadd34 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T).toSection x)
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T).toSection x)
    have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 0 4 x
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T).toSection x +
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T).toSection x)
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T).toSection x +
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T).toSection x)
    exact real_sixteen_K_bound hW1 hW2 hW3 hW4 hadd12 hadd34 hsub
  have hperm6 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
      ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
        ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))).toSection x) := by
    have h := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
      g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))
      (fun y d => by
        rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) 0 x
    rwa [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
  have hslot2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
      ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))).toSection x) ≤
      fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))).toSection x)) := by
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (slotExtendIter (I := I) (M := M) g₀ 0 4 1
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))) 0 x
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h2
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)) 0 x
    rw [iteratedCovGrad_zero, iteratedCovGrad_zero] at h1
    refine le_trans h2 ?_
    refine mul_le_mul_of_nonneg_left ?_ hfr_nn
    exact h1
  have hXi : riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
      ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))).toSection x) ≤
      fr * (fr * (16 * (C4 0 * ZB))) := by
    rw [hperm6]
    refine le_trans hslot2 ?_
    refine mul_le_mul_of_nonneg_left ?_ hfr_nn
    exact mul_le_mul_of_nonneg_left hXval hfr_nn
  have hcompnn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
      ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 6 x _
  have hfnn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 2 x _
  have hXi_nn : (0 : ℝ) ≤ fr * (fr * (16 * (C4 0 * ZB))) := by
    refine mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg (by norm_num)
      (mul_nonneg (hC4_nn 0) hZB_nn)))
  calc ((2 : ℝ) * (s * s)) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))).toSection x)
      ≤ 4 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))).toSection x) :=
        mul_le_mul_of_nonneg_right hsq1 hfnn
    _ ≤ 4 * (riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
            ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
            ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
      sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))).toSection x)) := by
        refine mul_le_mul_of_nonneg_left hcomp (by norm_num)
    _ ≤ 4 * (CP 0 * (fr * (fr * (16 * (C4 0 * ZB))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hPTO hXi hcompnn (hCP_nn 0)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
theorem exists_sobolevConst_riemannianFiberNormSq_T_le_sq (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) :
    ∃ Csob : ℝ, 0 ≤ Csob ∧
      ∀ (T : SmoothCcTensor g₀ 0 2) {R : ℝ} (_hR : 0 ≤ R),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (T.toSection x) ≤
            (Csob * R) ^ 2 := by
  classical
  obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
    exists_Csob_convexPerturbation_pointwise_C2_le (I := I) (M := M) (E := E) g₀ a ha_super
  refine ⟨Csob, hCsob_nn, ?_⟩
  intro T R hR hball x
  have hball0 : ∀ j : ℕ, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g₀ 0 2 j (0 : SmoothCcTensor g₀ 0 2)‖ ≤ R := by
    intro j hj
    rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • T from (zero_smul ℝ T).symm,
      iteratedCovGrad_smul_real, norm_smul, Real.norm_eq_abs, abs_zero, zero_mul]
    exact hR
  have hsum := hCsob T 0 hR hball hball0 1 ⟨by norm_num, le_refl 1⟩ x
  have hterms : ∀ k ∈ Finset.range 3, 0 ≤
      (letI : Bundle.RiemannianBundle
          (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + k) I b) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + k)
      ‖(iteratedCovGrad (I := I) g₀ 0 2 k
          (convexPerturbation (I := I) g₀ T 0 1)).toSection x‖) := by
    intro k _
    let : Bundle.RiemannianBundle
        (fun b : M => Tensor0SBundle.TensorRSSpace 0 (2 + k) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + k)
    exact norm_nonneg _
  have h0 := le_trans (Finset.single_le_sum hterms
    (show (0 : ℕ) ∈ Finset.range 3 from Finset.mem_range.mpr (by norm_num))) hsum
  have hcp1 : convexPerturbation (I := I) g₀ T 0 1 = T := by
    rw [convexPerturbation, smul_zero, zero_add, one_smul]
  rw [hcp1, iteratedCovGrad_zero] at h0
  let : Bundle.RiemannianBundle (fun b : M => Tensor0SBundle.TensorRSSpace 0 2 I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
  have h0' : ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ≤ Csob * R := h0
  have hb : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (T.toSection x) =
      ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ ^ 2 :=
    riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 2 x (T.toSection x)
  have hnn : (0 : ℝ) ≤ ‖(T.toSection x : Tensor0SBundle.TensorRSSpace 0 2 I x)‖ :=
    norm_nonneg _
  nlinarith [h0', hb, hnn, mul_nonneg hCsob_nn hR]


theorem exists_ricciContractionRemainderField_metricPerturbationPath_riemannianFiberNormSq_uniformBound
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((ricciContractionRemainderField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)).toSection x) ≤ Λ := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₁_lt
  obtain ⟨Csob, hCsob_nn, hTcapAll⟩ :=
    exists_sobolevConst_riemannianFiberNormSq_T_le_sq (I := I) (M := M) (E := E) g₀ a ha_super
  obtain ⟨KD4, hKD4_nn, hKD4⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 6 4
      (cometricDoubleTraceField (I := I) g₀ 4)
  obtain ⟨KsR, hKsR_nn, hKsR⟩ :=
    exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 2 6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨CP 0 * (fr * (fr * (4 * (KD4 * (KsR * (Csob * R) ^ 2))))),
    mul_nonneg (hCP_nn 0) (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg (by norm_num)
      (mul_nonneg hKD4_nn (mul_nonneg hKsR_nn (sq_nonneg _)))))), ?_⟩
  intro T δ hδ_le hδ hδZ hball s hs x
  by_cases hM : Nonempty M
  swap
  · exact ((not_nonempty_iff.mp hM).false x).elim
  obtain ⟨x₀⟩ := hM
  have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
  have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  obtain ⟨hs0, hs1⟩ := hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hfield : ricciContractionRemainderField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T) =
      ((-(1 / 2) : ℝ) * s) •
        ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))) := by
    rw [palatiniRicciContraction_eq_decomposition (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)]
    rw [palatiniRicciContractionXi_smul (I := I) (M := M) g₀ T s]
    rw [operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 s
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))]
    rw [smul_smul]
  rw [hfield]
  rw [show (((((-(1 / 2) : ℝ) * s) •
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x)) =
      ((-(1 / 2) : ℝ) * s) •
        ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 2 2 x]
  have hsq1 : ((-(1 / 2) : ℝ) * s) ^ 2 ≤ 1 := by nlinarith
  have hcomp : riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
          ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
          ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) := by
    rw [operatorFieldComposition_toSection]
    exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 2 6 2 x
      ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x)
      ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)
  have hPTO : riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
      ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤ CP 0 := by
    have h := hCP (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
      (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP 0 x
    rw [iteratedCovGrad_zero] at h
    refine le_trans h (le_of_eq ?_)
    rw [Combinatorics.antidiagonalTupleGridWindow, Finset.sum_range_one,
      Combinatorics.antidiagonalTupleGrid_zero, mul_one]
  have hTcap : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
      (T.toSection x) ≤ (Csob * R) ^ 2 := hTcapAll T hR hball x
  have hXi : riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
      ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) ≤
      fr * (fr * (4 * (KD4 * (KsR * (Csob * R) ^ 2)))) := by
    have hWgen : ∀ σw : Equiv.Perm (Fin 6),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) ≤
        KD4 * (KsR * (Csob * R) ^ 2) := by
      intro σw
      have hc1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
              ((cometricDoubleTraceField (I := I) g₀ 4).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
              ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) := by
        rw [operatorFieldComposition_toSection]
        exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 6 4 x _ _
      have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
          ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T).toSection x) := by
        have h := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I)
          (M := M)
          g₀ 0 6 σw
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))
          (fun y d => by
            rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) 0 x
        rwa [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
      have hc2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
              ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (T.toSection x) := by
        rw [operatorFieldComposition_toSection]
        exact riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 2 6 x _ _
      have hKsRx := hKsR x
      have hKD4x := hKD4 x
      have hriemannianFiberNormSq2 : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
          ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) :=
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 6 x _
      have hTnn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (T.toSection x) :=
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 2 x _
      have hsE : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
          ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x) :=
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 6 x _
      have hD4nn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
          ((cometricDoubleTraceField (I := I) g₀ 4).toSection x) :=
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 4 x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
              (cometricDoubleTraceField (I := I) g₀ 4)
              (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x)
          ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 6 4 x
                ((cometricDoubleTraceField (I := I) g₀ 4).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
                ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                  (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) := hc1
        _ ≤ KD4 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
              ((rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) :=
            mul_le_mul_of_nonneg_right hKD4x hriemannianFiberNormSq2
        _ = KD4 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 6 x
              ((ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T).toSection x) := by
            rw [hperm]
        _ ≤ KD4 * (riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
              ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x) *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (T.toSection x)) :=
            mul_le_mul_of_nonneg_left hc2 hKD4_nn
        _ ≤ KD4 * (KsR * (Csob * R) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hKD4_nn
            exact mul_le_mul hKsRx hTcap hTnn hKsR_nn
    have hperm6 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
        ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
          ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
        g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) 0 x
      rwa [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
    have hslot2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
        ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 5 x
          ((slotExtendIter (I := I) (M := M) g₀ 0 4 1
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
        (slotExtendIter (I := I) (M := M) g₀ 0 4 1
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) 0 x
      rwa [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
    have hslot1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 5 x
        ((slotExtendIter (I := I) (M := M) g₀ 0 4 1
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) 0 x
      rwa [iteratedCovGrad_zero, iteratedCovGrad_zero] at h
    have hW4 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x) ≤
        4 * (KD4 * (KsR * (Csob * R) ^ 2)) := by
      have hsplit : ((palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x) =
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T).toSection x +
            (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x := by
        rw [SmoothCcTensor.toSection_add]
        rfl
      rw [hsplit]
      have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 4 x
        ((palatiniRicciContractionWeightA (I := I) (M := M) g₀ T).toSection x)
        ((palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x)
      have hWA := hWgen (Equiv.swap (1 : Fin 6) 3)
      have hWB := hWgen palatiniRicciContractionWeightBPerm
      have hWA' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((palatiniRicciContractionWeightA (I := I) (M := M) g₀ T).toSection x) ≤
          KD4 * (KsR * (Csob * R) ^ 2) := hWA
      have hWB' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x) ≤
          KD4 * (KsR * (Csob * R) ^ 2) := hWB
      linarith
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
          ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)
        = riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
            ((slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) := hperm6
      _ ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 5 x
            ((slotExtendIter (I := I) (M := M) g₀ 0 4 1
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) := hslot2
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
            ((palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T).toSection x)) :=
          mul_le_mul_of_nonneg_left hslot1 hfr_nn
      _ ≤ fr * (fr * (4 * (KD4 * (KsR * (Csob * R) ^ 2)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW4 hfr_nn) hfr_nn
  have hPTOnn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
      ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 2 x _
  have hXinn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
      ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 6 x _
  have hcompnn : (0 : ℝ) ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 2 x _
  calc (((-(1 / 2) : ℝ) * s) ^ 2) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x)
      ≤ 1 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) :=
        mul_le_mul_of_nonneg_right hsq1 hcompnn
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) := one_mul _
    _ ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 6 2 x
          ((cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 6 x
          ((rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) := hcomp
    _ ≤ CP 0 * (fr * (fr * (4 * (KD4 * (KsR * (Csob * R) ^ 2))))) :=
        mul_le_mul hPTO hXi hXinn (hCP_nn 0)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/ResidualCoefficientUniformBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/CurvatureMonomialJetBounds.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul)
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

open DifferentialGeometry.Integral.DivergenceTheorem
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

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma riemannianFiberNormSq_add3_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (x : M) (u v w : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (u + v + w) ≤
      3 * (riemannianFiberNormSq (I := I) (M := M) g r s x u +
        (riemannianFiberNormSq (I := I) (M := M) g r s x v +
          riemannianFiberNormSq (I := I) (M := M) g r s x w)) := by
  classical
  have h := riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g r s x
    Finset.univ (![u, v, w])
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  rw [show (![u, v, w] : Fin 3 → TensorRSSpace r s I x) 0 = u from rfl,
    show (![u, v, w] : Fin 3 → TensorRSSpace r s I x) 1 = v from rfl] at h
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans h ?_
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) from by norm_num]
  rw [show (![u, v, w] : Fin 3 → TensorRSSpace r s I x) 2 = w from rfl]
  nlinarith [riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x u,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x v,
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x w]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_unitValue_ccTensor02Symm_abs_le (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (y : M) (v w : TangentSpace I y) :
    |Tensor0SSpace.toModel (𝕜 := ℝ)
        (ccTensorUnitValueSection (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ T) y) ![(v : E), (w : E)]| ≤
      δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) := by
  have hval : Tensor0SSpace.toModel (𝕜 := ℝ)
      (ccTensorUnitValueSection (I := I) (M := M) g₀
        (ccTensor02Symm (I := I) (M := M) g₀ T) y) ![(v : E), (w : E)] =
      ccTensorBilinSymm (I := I) g₀ T y v w := by
    have h1 : ccTensorUnitValueSection (I := I) (M := M) g₀
        (ccTensor02Symm (I := I) (M := M) g₀ T) y =
        (1 / 2 : ℝ) • (ccTensorUnitValueSection (I := I) (M := M) g₀ T y +
          ccTensorUnitValueSection (I := I) (M := M) g₀
            (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) y) := by
      rw [show ccTensor02Symm (I := I) (M := M) g₀ T = (1 / 2 : ℝ) •
          (T + domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) from rfl]
      rw [ccTensorUnitValueSection_smul, ccTensorUnitValueSection_add]
    rw [h1, Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_add,
      smul_apply, add_apply,
      smul_eq_mul,
      toModel_ccTensorUnitValueSection_domDomCongrSection_swap (I := I) (M := M) g₀ T y v w]
    have h2 : ∀ (p q' : TangentSpace I y),
        Tensor0SSpace.toModel (𝕜 := ℝ)
          (ccTensorUnitValueSection (I := I) (M := M) g₀ T y) ![(p : E), (q' : E)] =
        smoothCcTensorBilinForm (I := I) g₀ T y p q' := by
      intro p q'
      have hb : Tensor0SSpace.toModel (𝕜 := ℝ)
          (ccTensorUnitValueSection (I := I) (M := M) g₀ T y) =
          unitModel (I := I) (M := M) g₀ 2 T y := rfl
      rw [hb]
      exact unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ T y p q'
    rw [h2 v w, h2 w v, ccTensorBilinSymm_apply]
  rw [hval]
  exact hδ y v w

private def curvatureDecompositionSlotPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  ((finSumFinEquiv (m := 4) (n := 2)).permCongr
    (Equiv.sumCongr σ (Equiv.refl (Fin 2)))).trans termPairTraceSlotPerm6

private lemma curvatureDecompositionSlotPerm_castAdd (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    curvatureDecompositionSlotPerm σ (Fin.castAdd 2 j) = (![1, 3, 4, 5] : Fin 4 → Fin 6) (σ j) := by
  have hpad : (finSumFinEquiv (m := 4) (n := 2)).permCongr
      (Equiv.sumCongr σ (Equiv.refl (Fin 2))) (Fin.castAdd 2 j) =
      Fin.castAdd 2 (σ j) := by
    rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  rw [curvatureDecompositionSlotPerm, Equiv.trans_apply, hpad]
  exact (by decide : ∀ k : Fin 4,
    termPairTraceSlotPerm6 (Fin.castAdd 2 k) = (![1, 3, 4, 5] : Fin 4 → Fin 6) k) (σ j)

private lemma curvatureDecompositionSlotPerm_natAdd (σ : Equiv.Perm (Fin 4)) (k : Fin 2) :
    curvatureDecompositionSlotPerm σ (Fin.natAdd 4 k) = (![0, 2] : Fin 2 → Fin 6) k := by
  have hpad : (finSumFinEquiv (m := 4) (n := 2)).permCongr
      (Equiv.sumCongr σ (Equiv.refl (Fin 2))) (Fin.natAdd 4 k) =
      Fin.natAdd 4 k := by
    rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  rw [curvatureDecompositionSlotPerm, Equiv.trans_apply, hpad]
  exact (by decide : ∀ k' : Fin 2,
    termPairTraceSlotPerm6 (Fin.natAdd 4 k') = (![0, 2] : Fin 2 → Fin 6) k') k


omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem curvatureDecompositionMonomialCoeffField_eq_pairTrace (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (σ : Equiv.Perm (Fin 4)) :
    curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ccTensorUnitValueSection (I := I) (M := M) g₀ S)
        (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 4 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
          (slotExtendIter (I := I) (M := M) g₀ 0 2 4 S)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro G
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 6 I x from
      (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
        (slotExtendIter (I := I) (M := M) g₀ 0 2 4 S)).toSection x) G with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel G
            (fun j : Fin 4 => w ((![1, 3, 4, 5] : Fin 4 → Fin 6) (σ j))) *
          unitModel (I := I) (M := M) g₀ 2 S x ![w 0, w 2] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 6 I x from
        (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
          (slotExtendIter (I := I) (M := M) g₀ 0 2 4 S)).toSection x) G) =
        ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr (curvatureDecompositionSlotPerm σ)
            ((slotExtendIter (I := I) (M := M) g₀ 0 2 4 S).toSection x)) G) from by
      rw [rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) (curvatureDecompositionSlotPerm σ)
      ((slotExtendIter (I := I) (M := M) g₀ 0 2 4 S).toSection x) G]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [slotExtendIter_four_toModel (I := I) (M := M) g₀ S x G
      (fun i => w (curvatureDecompositionSlotPerm σ i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext j
      fin_cases j
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 0)
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 1)
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 2)
      · exact congrArg w (curvatureDecompositionSlotPerm_castAdd σ 3)
    · refine congrArg _ ?_
      funext k
      fin_cases k
      · exact congrArg w (curvatureDecompositionSlotPerm_natAdd σ 0)
      · exact congrArg w (curvatureDecompositionSlotPerm_natAdd σ 1)
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ccTensorUnitValueSection (I := I) (M := M) g₀ S)
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ).toSection x) G) v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel (𝕜 := ℝ) (ccTensorUnitValueSection (I := I) (M := M) g₀ S x)
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] *
          Tensor0SSpace.toModel (𝕜 := ℝ) G
            (fun i => (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)) v) : Fin 4 → E)
              (σ i)) := by
    rw [show ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ccTensorUnitValueSection (I := I) (M := M) g₀ S)
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ).toSection x) G) =
        curvatureActionMonomialFrameTrace (I := I) (M := M)
          (ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ
          (smoothOrthoFrame (I := I) g₁ x) x G from rfl]
    exact curvatureDecompositionMonomialFibFixedFrame_toModel (I := I) (M := M)
      (ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ
      (smoothOrthoFrame (I := I) g₁ x) x G v
  have hRHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 4 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
            (slotExtendIter (I := I) (M := M) g₀ 0 2 4 S))).toSection x) G) v =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel Y
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x))
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x b x)) v)))) := by
    rw [show ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ccOperatorFieldComp (I := I) (M := M) g₀ 4 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
            (slotExtendIter (I := I) (M := M) g₀ 0 2 4 S))).toSection x) G) =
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
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₁ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel Y)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x)) v))]
  rw [hLHS, hRHS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hYval, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ ?_
    funext i
    have htuple : ∀ k : Fin 4,
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x a x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x b x)) v) : Fin 4 → E) k =
        ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x a x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x b x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)) v)))) : Fin 6 → E)
          ((![1, 3, 4, 5] : Fin 4 → Fin 6) k) := by
      intro k
      fin_cases k <;> rfl
    exact htuple (σ i)
  · have hWm : Tensor0SSpace.toModel
        (ccTensorUnitValueSection (I := I) (M := M) g₀ S x) =
        unitModel (I := I) (M := M) g₀ 2 S x := rfl
    rw [hWm]
    refine congrArg _ ?_
    funext j
    fin_cases j <;> rfl

lemma antidiagonalTupleGridWindow_mono (b b' : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hbb : ∀ j, b j ≤ b' j) (w : ℕ) :
    Combinatorics.antidiagonalTupleGridWindow b w ≤
      Combinatorics.antidiagonalTupleGridWindow b' w := by
  rw [Combinatorics.antidiagonalTupleGridWindow, Combinatorics.antidiagonalTupleGridWindow]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Combinatorics.antidiagonalTupleGrid, Combinatorics.antidiagonalTupleGrid]
  refine Finset.sum_le_sum fun n _ => ?_
  refine Finset.sum_le_sum fun e _ => ?_
  exact Finset.prod_le_prod₀ (fun m _ => hb (e m)) (fun m _ => hbb (e m))

lemma le_antidiagonalTupleGrid (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (q : ℕ) (hq : 1 ≤ q) :
    b q ≤ Combinatorics.antidiagonalTupleGrid b q := by
  have h := Combinatorics.single_factor_mul_antidiagonalTupleGrid_le b hb 0 q hq
  rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
  rwa [zero_add] at h

private theorem curvatureDecompositionMonomialCoeffField_pointwise_gridWindow
    (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (σ : Equiv.Perm (Fin 4)) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P S : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (_hboundS : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ S)
          δ)
        (_hPS : ∀ (l : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l S).toSection x))
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 4 2 i
              (curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
                (ccTensorUnitValueSection (I := I) (M := M) g₀
                  (ccTensor02Symm (I := I) (M := M) g₀ S))
                (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
                  (ccTensor02Symm (I := I) (M := M) g₀ S)) σ)).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' S).toSection x)) (i + 2) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set CS : ℕ → ℝ := fun l => if l = 0 then fr ^ 2 * δ₀ ^ 2 else 1 with hCS_def
  have hCS_nn : ∀ l, 0 ≤ CS l := by
    intro l
    rw [hCS_def]
    dsimp only
    split_ifs
    · positivity
    · norm_num
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (fr * (fr * CS l)))) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg hfr_nn
            (mul_nonneg hfr_nn (hCS_nn l)))))
          (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P S htie δ hδ_le hδ0 hboundP hboundS hPS i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' S).toSection x) with hb_def
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbPb : ∀ l', bP l' ≤ b l' := fun l' => hPS l' x
  set W : ℝ := Combinatorics.antidiagonalTupleGridWindow b (i + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  have hWtower : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 4 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
            (slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) ≤
      (fr * (fr * (fr * (fr * CS l)))) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
    intro l
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 4 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
            (slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 4 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 4 6
        (curvatureDecompositionSlotPerm σ)
        (slotExtendIter (I := I) (M := M) g₀ 0 2 4 (ccTensor02Symm (I := I) (M := M) g₀ S))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
          (slotExtendIter (I := I) (M := M) g₀ 0 2 4 (ccTensor02Symm (I := I) (M := M) g₀ S)))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h4 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 4 6 l
          (slotExtendIter (I := I) (M := M) g₀ 0 2 4
            (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (5 + l) x
          ((iteratedCovGrad (I := I) g₀ 3 5 l
            (slotExtendIter (I := I) (M := M) g₀ 0 2 3
              (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 3 5
        (slotExtendIter (I := I) (M := M) g₀ 0 2 3 (ccTensor02Symm (I := I) (M := M) g₀ S)) l x
    have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (5 + l) x
        ((iteratedCovGrad (I := I) g₀ 3 5 l
          (slotExtendIter (I := I) (M := M) g₀ 0 2 3
            (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 4 l
            (slotExtendIter (I := I) (M := M) g₀ 0 2 2
              (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 4
        (slotExtendIter (I := I) (M := M) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) l x
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 4 l
          (slotExtendIter (I := I) (M := M) g₀ 0 2 2
            (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 3 l
            (slotExtendIter (I := I) (M := M) g₀ 0 2 1
              (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 3
        (slotExtendIter (I := I) (M := M) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ S)) l x
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 3 l
          (slotExtendIter (I := I) (M := M) g₀ 0 2 1
            (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l
            (ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 2
        (ccTensor02Symm (I := I) (M := M) g₀ S) l x
    have hbase : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l
          (ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x) ≤
        CS l * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl1
      · subst hl0
        have hzero := riemannianFiberNormSq_ccTensor02Symm_le_of_gFibreOpBound (I := I) (M := M) g₀ S hδ0
          hboundS x
        have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := by nlinarith
        have hone : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (0 + 2) :=
          Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by norm_num)
        have hCS0 : CS 0 = fr ^ 2 * δ₀ ^ 2 := by simp [hCS_def]
        have hstep : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x) ≤ fr ^ 2 * δ₀ ^ 2 := by
          rw [iteratedCovGrad_zero]
          refine le_trans hzero ?_
          rw [hfr_def]
          nlinarith [sq_nonneg (Module.finrank ℝ E : ℝ)]
        rw [hCS0]
        refine le_trans hstep ?_
        have hcs_nn : (0 : ℝ) ≤ fr ^ 2 * δ₀ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hone hcs_nn]
      · have hsymm := palatiniRiemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ S l x
        have hsingle : b l ≤ Combinatorics.antidiagonalTupleGrid b l :=
          le_antidiagonalTupleGrid b hb l hl1
        have hgw : Combinatorics.antidiagonalTupleGrid b l ≤
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
          Combinatorics.antidiagonalTupleGrid_le_window b hb (by omega)
        have hCSl : CS l = 1 := by
          rw [hCS_def]
          dsimp only
          rw [ite_eq_right (by omega)]
        rw [hCSl, one_mul]
        exact le_trans hsymm (le_trans hsingle hgw)
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 4 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 2 4
              (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x)
        ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (5 + l) x
            ((iteratedCovGrad (I := I) g₀ 3 5 l
              (slotExtendIter (I := I) (M := M) g₀ 0 2 3
                (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x) := h4
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 4 l
              (slotExtendIter (I := I) (M := M) g₀ 0 2 2
                (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x)) :=
          mul_le_mul_of_nonneg_left h3 hfr_nn
      _ ≤ fr * (fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 3 l
              (slotExtendIter (I := I) (M := M) g₀ 0 2 1
                (ccTensor02Symm (I := I) (M := M) g₀ S))).toSection x))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hfr_nn) hfr_nn
      _ ≤ fr * (fr * (fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l
              (ccTensor02Symm (I := I) (M := M) g₀ S)).toSection x)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 hfr_nn) hfr_nn) hfr_nn
      _ ≤ fr * (fr * (fr * (fr * (CS l *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase hfr_nn)
              hfr_nn) hfr_nn) hfr_nn
      _ = (fr * (fr * (fr * (fr * CS l)))) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by ring
  have hlift : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 4 2 i
        (curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ccTensorUnitValueSection (I := I) (M := M) g₀
            (ccTensor02Symm (I := I) (M := M) g₀ S))
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
            (ccTensor02Symm (I := I) (M := M) g₀ S)) σ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 4 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
              (slotExtendIter (I := I) (M := M) g₀ 0 2 4
                (ccTensor02Symm (I := I) (M := M) g₀ S))))).toSection x) := by
    rw [curvatureDecompositionMonomialCoeffField_eq_pairTrace (I := I) (M := M) g₀ g₁
      (ccTensor02Symm (I := I) (M := M) g₀ S) σ]
  rw [hlift]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 4 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
      (slotExtendIter (I := I) (M := M) g₀ 0 2 4
        (ccTensor02Symm (I := I) (M := M) g₀ S))) x) ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
            ((iteratedCovGrad (I := I) g₀ 4 6 l
              (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
                (slotExtendIter (I := I) (M := M) g₀ 0 2 4
                  (ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (fr * (fr * CS l)))) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) := by
      refine le_trans (hCP g₁ P htie hδ_le hδ0 hboundP i' x) ?_
      exact mul_le_mul_of_nonneg_left
        (antidiagonalTupleGridWindow_mono bP b hbP hbPb (i' + 1)) (hCP_nn i')
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 4 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
              (slotExtendIter (I := I) (M := M) g₀ 0 2 4
                (ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr * (fr * (fr * (fr * CS l)))) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
      Finset.sum_le_sum fun l _ => hWtower l
    have hsum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 4 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 4 6 (curvatureDecompositionSlotPerm σ)
              (slotExtendIter (I := I) (M := M) g₀ 0 2 4
                (ccTensor02Symm (I := I) (M := M) g₀ S)))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (6 + l) x _
    have hA1_rhs_nn : (0 : ℝ) ≤ CP i' *
        Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hCP_nn i')
        (Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (fr * (fr * CS l)))) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W =
        ∑ l ∈ Finset.range (i + 1 - i'),
          (CP i' * ((fr * (fr * (fr * (fr * CS l)))) *
            Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 1 + 1) ≤
        Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) *
          Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) :=
      Combinatorics.antidiagonalTupleGridWindow_mul_le b hb i' (l + 1)
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) ≤ W := by
      rw [hW_def]
      exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hfr4CS_nn : (0 : ℝ) ≤ fr * (fr * (fr * (fr * CS l))) :=
      mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg hfr_nn
        (mul_nonneg hfr_nn (hCS_nn l))))
    calc CP i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
          ((fr * (fr * (fr * (fr * CS l)))) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2))
        = (CP i' * (fr * (fr * (fr * (fr * CS l))))) *
            (Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 1 + 1)) := by
          rw [show l + 2 = l + 1 + 1 from rfl]
          ring
      _ ≤ (CP i' * (fr * (fr * (fr * (fr * CS l))))) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hCP_nn i') hfr4CS_nn
      _ ≤ (CP i' * (fr * (fr * (fr * (fr * CS l))))) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCP_nn i') hfr4CS_nn)
          exact mul_le_mul_of_nonneg_left hmono
            (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)
      _ = (CP i' * ((fr * (fr * (fr * (fr * CS l)))) *
            Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W := by
          ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private theorem iteratedCovGrad_normSq_tameEnvelope_of_gridWindow_rank42
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Kg : ℕ → ℝ, (∀ k, 0 ≤ Kg k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ) (C : ℝ), 0 ≤ C → ∀ (V : SmoothCcTensor g₀ 4 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 4 2 i V).toSection x) ≤
          C * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2)) →
        ‖iteratedCovGrad (I := I) g₀ 4 2 i V‖ ^ 2 ≤
          (C * ∑ k ∈ Finset.range (i + 2), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨Kg, hKg_nn, ?_⟩
  intro P hPball i C hC V hpt
  have hwin_nn : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpt' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 4 2 i V).toSection x) ≤
        C * ∑ k ∈ Finset.range (i + 2),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
    intro x
    refine le_trans (hpt x) (le_of_eq ?_)
    congr 1
  have hF_int : MeasureTheory.Integrable
      (fun x => C * ∑ k ∈ Finset.range (i + 2),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum _
      (fun k hk => (hKg P hPball k).1)).const_mul C
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + i)
    (iteratedCovGrad (I := I) g₀ 4 2 i V)
    (fun x => C * ∑ k ∈ Finset.range (i + 2),
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
    hF_int hpt'
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun k hk => (hKg P hPball k).1)]
  have hsum_le : ∑ k ∈ Finset.range (i + 2),
        (∫ x, ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      (∑ k ∈ Finset.range (i + 2), Kg k) *
        (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun k hk => ?_)
    refine le_trans (hKg P hPball k).2 ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKg_nn k)
    have hsub : ∑ j ∈ Finset.range (k + 1), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
        ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
      rw [Finset.mem_range] at hk
      omega
    linarith
  calc C * ∑ k ∈ Finset.range (i + 2),
          (∫ x, ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
      ≤ C * ((∑ k ∈ Finset.range (i + 2), Kg k) *
          (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le hC
    _ = (C * ∑ k ∈ Finset.range (i + 2), Kg k) *
          (1 + ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        ring


theorem exists_curvatureDecompositionMonomialCoeffField_ccTensor02Symm_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (σ : Equiv.Perm (Fin 4)) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad (I := I) g₀ 4 2 i
            (curvatureActionMonomialCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              (ccTensorUnitValueSection (I := I) (M := M) g₀
                (ccTensor02Symm (I := I) (M := M) g₀ T))
              (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
                (ccTensor02Symm (I := I) (M := M) g₀ T)) σ)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ := curvatureDecompositionMonomialCoeffField_pointwise_gridWindow (I := I) (M := M)
    g₀ hδ₁_lt σ
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    iteratedCovGrad_normSq_tameEnvelope_of_gridWindow_rank42 (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 2), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    obtain ⟨hs0, hs1⟩ := hs
    have habs : |s| ≤ 1 := by
      rw [abs_of_nonneg hs0]
      exact hs1
    have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hPS : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) := by
      intro l x
      rw [hcP, iteratedCovGrad_smul_real]
      rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) =
          s • ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l) x]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      nlinarith [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)]
    exact hKg T hball i (C i) (hC_nn i)
      (curvatureActionMonomialCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ccTensorUnitValueSection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T))
        (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (ccTensor02Symm (I := I) (M := M) g₀ T)) σ)
      (fun x => hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) T htie hδ_le' hδ0 hδP hδ hPS i x)
  · let _ : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (curvatureActionMonomialCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          (ccTensorUnitValueSection (I := I) (M := M) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T))
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
            (ccTensor02Symm (I := I) (M := M) g₀ T)) σ)‖ = 0 :=
      smoothCcTensor_norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 4 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 2), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k)
    nlinarith [hwin_nn, hK_nn]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/CurvatureMonomialJetBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/ResidualCoefficientJetBounds.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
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

private lemma palatiniWindowOneThree_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {B : ℝ}
    (hB1 : b 1 ≤ B) :
    Combinatorics.boundedFactorGridWindow b 1 3 ≤ 1 + B + B ^ 2 := by
  classical
  have hB0 : 0 ≤ B := le_trans (hb 1) hB1
  have hgrid0 : Combinatorics.boundedFactorGrid b 1 0 = 1 :=
    Combinatorics.boundedFactorGrid_zero b 1
  have hgrid1 : Combinatorics.boundedFactorGrid b 1 1 = b 1 := by
    rw [Combinatorics.boundedFactorGrid]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [show Finset.Nat.antidiagonalTuple 0 1 = ∅ from
      Finset.Nat.antidiagonalTuple_zero_succ 0]
    rw [show Finset.Nat.antidiagonalTuple 1 1 = {![1]} from
      Finset.Nat.antidiagonalTuple_one 1]
    rw [Finset.filter_empty, Finset.sum_empty]
    rw [Finset.filter_singleton]
    rw [ite_eq_left (by decide : ∀ m : Fin 1, (![1] : Fin 1 → ℕ) m ≤ 1)]
    rw [Finset.sum_singleton]
    rw [Fin.prod_univ_one]
    norm_num
  have hgrid2 : Combinatorics.boundedFactorGrid b 1 2 = b 1 * b 1 := by
    rw [Combinatorics.boundedFactorGrid]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show Finset.Nat.antidiagonalTuple 0 2 = ∅ from
      Finset.Nat.antidiagonalTuple_zero_succ 1]
    rw [show Finset.Nat.antidiagonalTuple 1 2 = {![2]} from
      Finset.Nat.antidiagonalTuple_one 2]
    rw [Finset.filter_empty, Finset.sum_empty]
    rw [Finset.filter_singleton]
    rw [ite_eq_right (by decide : ¬ ∀ m : Fin 1, (![2] : Fin 1 → ℕ) m ≤ 1)]
    rw [Finset.sum_empty]
    have h22 : (Finset.Nat.antidiagonalTuple 2 2).filter
        (fun e : Fin 2 → ℕ => ∀ m, e m ≤ 1) = {![1, 1]} := by
      decide
    rw [h22, Finset.sum_singleton, Fin.prod_univ_two]
    change (0 : ℝ) + 0 + b (![1, 1] 0) * b (![1, 1] 1) = b 1 * b 1
    norm_num
  rw [Combinatorics.boundedFactorGridWindow, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hgrid0, hgrid1, hgrid2]
  nlinarith only [hb 1, hB1, hB0, sq_nonneg (b 1 - B)]

theorem exists_ricciOrderZeroAACommCoeffField_metricPerturbationPath_fiberNormSq_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
              ((ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)).toSection x) ≤ Λ := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroAACommCoeffField_window (I := I)
      (M := M) g₀ hδ₁_lt
  obtain ⟨Csob, hCsob_nn, hcap1⟩ :=
    exists_sobolevConst_riemannianFiberNormSq_covGrad_T_le_sq (I := I) (M := M) g₀ a ha_super
  refine ⟨C 0 * (1 + (Csob * R) ^ 2 + ((Csob * R) ^ 2) ^ 2),
    mul_nonneg (hC_nn 0) (by positivity), ?_⟩
  intro T δ hδ_le hδ hδZ hball s hs x
  by_cases hM : Nonempty M
  swap
  · exact ((not_nonempty_iff.mp hM).false x).elim
  obtain ⟨x₀⟩ := hM
  have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
  have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  obtain ⟨hs0, hs1⟩ := hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
    rw [convexPerturbation, smul_zero, zero_add]
  have h0 := hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
    (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP 0 x
  rw [iteratedCovGrad_zero] at h0
  have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
  have hs2 : s * s ≤ 1 := by nlinarith only [hs0, hs1]
  have hb1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1
        (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤ (Csob * R) ^ 2 := by
    rw [hcP, iteratedCovGrad_smul_real]
    rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) =
        s • ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + 1) x]
    have hT1 := hcap1 T hR hball x
    nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x), hT1, hss, hs2, sq_nonneg s]
  have hwin := palatiniWindowOneThree_le
    (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l
        (convexPerturbation (I := I) g₀ T 0 s)).toSection x))
    (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _)
    hb1
  exact le_trans h0 (mul_le_mul_of_nonneg_left hwin (hC_nn 0))

theorem exists_ricciOrderZeroAACommCoeffField_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroAACommCoeffField_window (I := I)
      (M := M) g₀ hδ₁_lt
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders (I := I) (M := M) g₀ a
      ha_super hR
  refine ⟨fun i => C i * Kflat i, fun i => mul_nonneg (hC_nn i) (hKflat_nn i), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    obtain ⟨hs0, hs1⟩ := hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
    have hs2 : s * s ≤ 1 := by nlinarith only [hs0, hs1]
    have hptx : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
      intro x
      refine le_trans (hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP i x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hC_nn i)
      rw [Combinatorics.boundedFactorGridWindow, Combinatorics.boundedFactorGridWindow]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Combinatorics.boundedFactorGrid, Combinatorics.boundedFactorGrid]
      refine Finset.sum_le_sum fun n _ => ?_
      refine Finset.sum_le_sum fun e _ => ?_
      refine Finset.prod_le_prod₀
        (fun m _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m) x _)
        (fun m _ => ?_)
      rw [hcP, iteratedCovGrad_smul_real]
      rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) =
          s • ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + e m) x]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x), hss, hs2]
    obtain ⟨hWint, hWbound⟩ := hKflat T hball i
    have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      2 (2 + i)
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)))
      (fun x => C i * Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))
      (hWint.const_mul (C i)) hptx
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hWbound (hC_nn i)) (le_of_eq ?_)
    ring
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroAACommCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))‖ = 0 :=
      smoothCcTensor_norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * Kflat i := mul_nonneg (hC_nn i) (hKflat_nn i)
    nlinarith only [hwin_nn, hK_nn]

private lemma palatiniBoundedFactorGridWindow_mono_of_le (b b' : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hbb : ∀ j, b j ≤ b' j) (K w : ℕ) :
    Combinatorics.boundedFactorGridWindow b K w ≤
      Combinatorics.boundedFactorGridWindow b' K w := by
  rw [Combinatorics.boundedFactorGridWindow, Combinatorics.boundedFactorGridWindow]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Combinatorics.boundedFactorGrid, Combinatorics.boundedFactorGrid]
  refine Finset.sum_le_sum fun n _ => ?_
  refine Finset.sum_le_sum fun e _ => ?_
  exact Finset.prod_le_prod₀ (fun m _ => hb (e m)) (fun m _ => hbb (e m))

theorem ricci_background_curvature_difference_l2_jet_bound_on_metric_path
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
              - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciOrderZeroBackgroundRCommCoeffDiff_gridWindow_le
      (I := I) (M := M) g₀ hδ₁_lt
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders (I := I) (M := M) g₀ a
      ha_super hR
  refine ⟨fun i => C i * Kflat i, fun i => mul_nonneg (hC_nn i) (hKflat_nn i), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    obtain ⟨hs0, hs1⟩ := hs
    have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hPT : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) := by
      intro l x
      rw [hcP, iteratedCovGrad_smul_real]
      rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) =
          s • ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l) x]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x), hs2]
    have hptx : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
                - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x)
                  ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
      intro x
      have h1 := hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) htie hδ_le' hδ0 hδP i x
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (hC_nn i))
      exact palatiniBoundedFactorGridWindow_mono_of_le _ _
        (fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _)
        (fun j => hPT j x) (i + 1) (i + 3)
    obtain ⟨hWint, hWbound⟩ := hKflat T hball i
    have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      2 (2 + i)
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀))
      (fun x => C i * Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))
      (hWint.const_mul (C i)) hptx
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hWbound (hC_nn i)) (le_of_eq (by ring))
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          - ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)‖ = 0 :=
      smoothCcTensor_norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * Kflat i := mul_nonneg (hC_nn i) (hKflat_nn i)
    nlinarith only [hwin_nn, hK_nn]

private lemma palatiniTupleWindow_le_boundedWindow (b : ℕ → ℝ) (_hb : ∀ j, 0 ≤ b j)
    {K W : ℕ} (hW : W ≤ K + 1) :
    Combinatorics.antidiagonalTupleGridWindow b W ≤
      Combinatorics.boundedFactorGridWindow b K W := by
  rw [Combinatorics.antidiagonalTupleGridWindow, Combinatorics.boundedFactorGridWindow]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact le_of_eq (Combinatorics.antidiagonalTupleGrid_eq_boundedFactorGrid b (by omega))

private lemma palatiniSingleCell_le_boundedGrid (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {K q : ℕ} (hq : 1 ≤ q) (hqK : q ≤ K) :
    b q ≤ Combinatorics.boundedFactorGrid b K q := by
  have h := Combinatorics.single_factor_mul_boundedFactorGrid_le b hb (K := K) 0 q hq hqK
  rw [Combinatorics.boundedFactorGrid_zero, mul_one, zero_add] at h
  exact h

private lemma palatiniPairCell_le_boundedWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    {K W q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₁K : q₁ ≤ K) (hq₂ : 1 ≤ q₂) (hq₂K : q₂ ≤ K)
    (hW : q₁ + q₂ < W) :
    b q₁ * b q₂ ≤ Combinatorics.boundedFactorGridWindow b K W := by
  have h2 : b q₂ ≤ Combinatorics.boundedFactorGrid b K q₂ :=
    palatiniSingleCell_le_boundedGrid b hb hq₂ hq₂K
  have h1 : b q₁ * Combinatorics.boundedFactorGrid b K q₂ ≤
      Combinatorics.boundedFactorGrid b K (q₂ + q₁) :=
    Combinatorics.single_factor_mul_boundedFactorGrid_le b hb q₂ q₁ hq₁ hq₁K
  have hle : b q₁ * b q₂ ≤ Combinatorics.boundedFactorGrid b K (q₂ + q₁) :=
    le_trans (mul_le_mul_of_nonneg_left h2 (hb q₁)) h1
  refine le_trans hle ?_
  exact Combinatorics.boundedFactorGrid_le_boundedFactorGridWindow b hb (by omega)

omit [SigmaCompactSpace M] in
private lemma sharpGradKoszulRaw_gridWindow (g₀ : SmoothRiemannianMetric I M) :
    ∃ CZ : ℕ → ℝ, (∀ w, 0 ≤ CZ w) ∧
      ∀ (τ : Equiv.Perm (Fin 6)) (T : SmoothCcTensor g₀ 0 2) (w K : ℕ), w + 1 ≤ K →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 6 w
              (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 3 3
                    (koszulCovGradRaw (I := I) (M := M) g₀ T))
                  (koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
          CZ w * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) K (w + 3) := by
  classical
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun w => diagonalGridGrowthFactor (E := E) w *
      (((w : ℝ) + 1) * (((w : ℝ) + 1) * (100 * fr ^ 3))),
    fun w => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) w)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity))), ?_⟩
  intro τ T w K hwK x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W3 : ℝ := Combinatorics.boundedFactorGridWindow b K (w + 3) with hW3_def
  have hW3_nn : 0 ≤ W3 := Combinatorics.boundedFactorGridWindow_nonneg b hb K (w + 3)
  have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
      ((iteratedCovGrad (I := I) g₀ 0 6 w
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (koszulCovecCc (I := I) g₀ T)))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
        ((iteratedCovGrad (I := I) g₀ 0 6 w
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (koszulCovecCc (I := I) g₀ T))).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
      g₀ 0 6 τ
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (koszulCovecCc (I := I) g₀ T))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
        (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
        (koszulCovecCc (I := I) g₀ T)))
      (fun y d => by
        rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) w x
  rw [hperm]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ w 0 3 6
    (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
    (koszulCovecCc (I := I) g₀ T) x) ?_
  have hΦ : ∀ w₁ : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₁) x
        ((iteratedCovGrad (I := I) g₀ 3 6 w₁
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3
            (koszulCovGradRaw (I := I) (M := M) g₀ T))).toSection x) ≤
      fr * (fr * (fr * (10 * b (w₁ + 1)))) := by
    intro w₁
    have h3 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 5
      (slotExtendIter (I := I) (M := M) g₀ 0 3 2 (koszulCovGradRaw (I := I) (M := M) g₀ T)) w₁ x
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 4
      (slotExtendIter (I := I) (M := M) g₀ 0 3 1 (koszulCovGradRaw (I := I) (M := M) g₀ T)) w₁ x
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 3
      (koszulCovGradRaw (I := I) (M := M) g₀ T) w₁ x
    have h0 := riemannianFiberNormSq_iteratedCovGrad_bdKRaw_le (I := I) (M := M) g₀ T w₁ x
    refine le_trans h3 ?_
    refine mul_le_mul_of_nonneg_left (le_trans h2 ?_) hfr_nn
    refine mul_le_mul_of_nonneg_left (le_trans h1 ?_) hfr_nn
    exact mul_le_mul_of_nonneg_left h0 hfr_nn
  have hK : ∀ w₂ : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₂) x
        ((iteratedCovGrad (I := I) g₀ 0 3 w₂ (koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      10 * b (w₂ + 1) :=
    fun w₂ => palatiniRiemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le (I := I) (M := M) g₀ T w₂ x
  have hcell : ∀ w₁ ∈ Finset.range (w + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₁) x
          ((iteratedCovGrad (I := I) g₀ 3 6 w₁
            (slotExtendIter (I := I) (M := M) g₀ 0 3 3
              (koszulCovGradRaw (I := I) (M := M) g₀ T))).toSection x) *
        ∑ w₂ ∈ Finset.range (w + 1 - w₁),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₂) x
            ((iteratedCovGrad (I := I) g₀ 0 3 w₂ (koszulCovecCc (I := I) g₀ T)).toSection x) ≤
      (((w : ℝ) + 1) * (100 * fr ^ 3)) * W3 := by
    intro w₁ hw₁
    rw [Finset.mem_range] at hw₁
    have hsum2 : ∑ w₂ ∈ Finset.range (w + 1 - w₁),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + w₂) x
          ((iteratedCovGrad (I := I) g₀ 0 3 w₂ (koszulCovecCc (I := I) g₀ T)).toSection x) ≤
        ∑ w₂ ∈ Finset.range (w + 1 - w₁), 10 * b (w₂ + 1) :=
      Finset.sum_le_sum fun w₂ _ => hK w₂
    have hΦnn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 3 (6 + w₁) x
        ((iteratedCovGrad (I := I) g₀ 3 6 w₁
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3
            (koszulCovGradRaw (I := I) (M := M) g₀ T))).toSection x) :=
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 (6 + w₁) x _
    have hsum2nn : (0 : ℝ) ≤ ∑ w₂ ∈ Finset.range (w + 1 - w₁), 10 * b (w₂ + 1) :=
      Finset.sum_nonneg fun w₂ _ => mul_nonneg (by norm_num) (hb (w₂ + 1))
    refine le_trans (mul_le_mul (hΦ w₁) hsum2
      (Finset.sum_nonneg fun w₂ _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + w₂) x _)
      (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg hfr_nn
        (mul_nonneg (by norm_num) (hb (w₁ + 1))))))) ?_
    rw [Finset.mul_sum]
    have hterm : ∀ w₂ ∈ Finset.range (w + 1 - w₁),
        fr * (fr * (fr * (10 * b (w₁ + 1)))) * (10 * b (w₂ + 1)) ≤
        (100 * fr ^ 3) * W3 := by
      intro w₂ hw₂
      rw [Finset.mem_range] at hw₂
      have hpair : b (w₁ + 1) * b (w₂ + 1) ≤ W3 := by
        rw [hW3_def]
        exact palatiniPairCell_le_boundedWindow b hb (by omega) (by omega) (by omega) (by omega)
          (by omega)
      calc fr * (fr * (fr * (10 * b (w₁ + 1)))) * (10 * b (w₂ + 1))
          = (100 * fr ^ 3) * (b (w₁ + 1) * b (w₂ + 1)) := by ring
        _ ≤ (100 * fr ^ 3) * W3 :=
            mul_le_mul_of_nonneg_left hpair (by positivity)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have hcard : ((w + 1 - w₁ : ℕ) : ℝ) ≤ (w : ℝ) + 1 := by
      have : (w + 1 - w₁ : ℕ) ≤ w + 1 := by omega
      exact_mod_cast this
    have hWnn : (0 : ℝ) ≤ (100 * fr ^ 3) * W3 := by positivity
    calc ((w + 1 - w₁ : ℕ) : ℝ) * ((100 * fr ^ 3) * W3)
        ≤ ((w : ℝ) + 1) * ((100 * fr ^ 3) * W3) :=
          mul_le_mul_of_nonneg_right hcard hWnn
      _ = (((w : ℝ) + 1) * (100 * fr ^ 3)) * W3 := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) w)) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have h1 : ((w + 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast; ring
  rw [h1]
  exact le_of_eq (by ring)

private lemma sharpGradKoszulMvWeight_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ CW : ℕ → ℝ, (∀ l, 0 ≤ CW l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (τ : Equiv.Perm (Fin 6))
        (P T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (x : M)
        (_hPT : ∀ l' : ℕ,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x))
        (l K : ℕ), l + 1 ≤ K →
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ τ T T)).toSection x) ≤
          CW l * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) K (l + 3) := by
  classical
  obtain ⟨C4, hC4_nn, hC4⟩ := palatiniPureDT_tgrid (I := I) (M := M) g₀ 4 hδ₀
  obtain ⟨CZ, hCZ_nn, hCZ⟩ := sharpGradKoszulRaw_gridWindow (I := I) (M := M) g₀
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ u ∈ Finset.range (l + 1), C4 u *
        ∑ w ∈ Finset.range (l + 1 - u),
          CZ w * Combinatorics.windowPairCellCount (u + 1) (w + 3),
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun u _ => mul_nonneg (hC4_nn u)
        (Finset.sum_nonneg fun w _ => mul_nonneg (hCZ_nn w)
          (Combinatorics.windowPairCellCount_nonneg _ _))), ?_⟩
  intro g₁ τ P T htie δ hδ_le hδ0 hboundP x hPT l K hlK
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W3L : ℝ := Combinatorics.boundedFactorGridWindow b K (l + 3) with hW3L_def
  have hW3L_nn : 0 ≤ W3L := Combinatorics.boundedFactorGridWindow_nonneg b hb K (l + 3)
  rw [show sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ τ T T =
      ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4
        (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))) from rfl]
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ l 0 6 4
    (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T))) x) ?_
  have hcell : ∀ u ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u) x
          ((iteratedCovGrad (I := I) g₀ 6 4 u
            (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)).toSection x) *
        ∑ w ∈ Finset.range (l + 1 - u),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
            ((iteratedCovGrad (I := I) g₀ 0 6 w
              (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
      (C4 u * ∑ w ∈ Finset.range (l + 1 - u),
        CZ w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) * W3L := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hDT : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + u) x
        ((iteratedCovGrad (I := I) g₀ 6 4 u
          (cometricDoubleTraceCc (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
        C4 u * Combinatorics.boundedFactorGridWindow b K (u + 1) := by
      refine le_trans (hC4 g₁ P htie hδ_le hδ0 hboundP u x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hC4_nn u)
      refine le_trans (antidiagonalTupleGridWindow_mono bP b hbP (fun j => hPT j) (u + 1)) ?_
      exact palatiniTupleWindow_le_boundedWindow b hb (by omega)
    have hZw : ∀ w ∈ Finset.range (l + 1 - u),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
          ((iteratedCovGrad (I := I) g₀ 0 6 w
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
        CZ w * Combinatorics.boundedFactorGridWindow b K (w + 3) := by
      intro w hw
      rw [Finset.mem_range] at hw
      exact hCZ τ T w K (by omega) x
    have hsum2 : ∑ w ∈ Finset.range (l + 1 - u),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + w) x
          ((iteratedCovGrad (I := I) g₀ 0 6 w
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 τ
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 6
          (slotExtendIter (I := I) (M := M) g₀ 0 3 3 (koszulCovGradRaw (I := I) (M := M) g₀ T))
          (koszulCovecCc (I := I) g₀ T)))).toSection x) ≤
        ∑ w ∈ Finset.range (l + 1 - u),
          CZ w * Combinatorics.boundedFactorGridWindow b K (w + 3) :=
      Finset.sum_le_sum hZw
    refine le_trans (mul_le_mul hDT hsum2
      (Finset.sum_nonneg fun w _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (6 + w) x _)
      (mul_nonneg (hC4_nn u)
        (Combinatorics.boundedFactorGridWindow_nonneg b hb K (u + 1)))) ?_
    rw [Finset.mul_sum]
    have hgoal : ∀ w ∈ Finset.range (l + 1 - u),
        C4 u * Combinatorics.boundedFactorGridWindow b K (u + 1) *
          (CZ w * Combinatorics.boundedFactorGridWindow b K (w + 3)) ≤
        C4 u * (CZ w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) * W3L := by
      intro w hw
      rw [Finset.mem_range] at hw
      have hmul := Combinatorics.boundedFactorGridWindow_mul_le b hb K (u + 1) (w + 3)
        (by omega) (by omega)
      have hmono := Combinatorics.boundedFactorGridWindow_mono b hb
        (le_refl K) (show u + 1 + (w + 3) - 1 ≤ l + 3 by omega)
      calc C4 u * Combinatorics.boundedFactorGridWindow b K (u + 1) *
            (CZ w * Combinatorics.boundedFactorGridWindow b K (w + 3))
          = (C4 u * CZ w) *
              (Combinatorics.boundedFactorGridWindow b K (u + 1) *
                Combinatorics.boundedFactorGridWindow b K (w + 3)) := by ring
        _ ≤ (C4 u * CZ w) *
              (Combinatorics.windowPairCellCount (u + 1) (w + 3) *
                Combinatorics.boundedFactorGridWindow b K (u + 1 + (w + 3) - 1)) := by
            refine mul_le_mul_of_nonneg_left hmul ?_
            exact mul_nonneg (hC4_nn u) (hCZ_nn w)
        _ ≤ (C4 u * CZ w) *
              (Combinatorics.windowPairCellCount (u + 1) (w + 3) * W3L) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC4_nn u) (hCZ_nn w))
            refine mul_le_mul_of_nonneg_left hmono ?_
            exact Combinatorics.windowPairCellCount_nonneg _ _
        _ = C4 u * (CZ w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) * W3L := by
            ring
    refine le_trans (Finset.sum_le_sum hgoal) (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  have hrw : ∑ u ∈ Finset.range (l + 1),
      (C4 u * ∑ w ∈ Finset.range (l + 1 - u),
        CZ w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) * W3L =
      (∑ u ∈ Finset.range (l + 1),
        C4 u * ∑ w ∈ Finset.range (l + 1 - u),
          CZ w * Combinatorics.windowPairCellCount (u + 1) (w + 3)) * W3L := by
    rw [Finset.sum_mul]
  rw [hrw]
  exact le_of_eq (by ring)

private lemma sharpGradKoszulComposite_pointwise_boundedWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        (∀ l' : ℕ,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x)) →
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
                (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨CW, hCW_nn, hCW⟩ := sharpGradKoszulMvWeight_gridWindow (I := I) (M := M) g₀ hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), CP i' *
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr ^ 2 * (16 * CW l)) * Combinatorics.windowPairCellCount (i' + 1) (l + 3),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hCW_nn l)))
          (Combinatorics.windowPairCellCount_nonneg _ _))), ?_⟩
  intro g₁ P T htie δ hδ_le hδ0 hboundP i x hPT
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set WT : ℝ := Combinatorics.boundedFactorGridWindow b (i + 1) (i + 3) with hWT_def
  have hWT_nn : 0 ≤ WT :=
    Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (i + 3)
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 2 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))) x) ?_
  have hXiJet : ∀ l : ℕ, l ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) ≤
      (fr ^ 2 * (16 * CW l)) * Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3) := by
    intro l hl
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
                sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
        g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (slotExtendIter (I := I) (M := M) g₀ 0 4 1
        ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))) l x
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
      ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)) l x
    have hsub := palatiniRiemannianFiberNormSq_iteratedCovGrad_sub_le (I := I) (M := M) g₀ 0 4 l
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T)
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
        sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T) x
    have hadd12 := palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 4 l
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T)
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) x
    have hadd34 := palatiniRiemannianFiberNormSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 4 l
      (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T)
        (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T) x
    have hW1 := hCW g₁ sharpGradKoszulPermutationOne P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hW2 := hCW g₁ sharpGradKoszulPermutationTwo P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hW3 := hCW g₁ sharpGradKoszulPermutationThree P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hW4 := hCW g₁ sharpGradKoszulPermutationFour P T htie hδ_le hδ0 hboundP x hPT l (i + 1) (by omega)
    have hXi4 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))).toSection x) ≤
        (16 * CW l) * Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3) := by
      have hWnn : 0 ≤ Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3) :=
        Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (l + 3)
      nlinarith only [hsub, hadd12, hadd34, hW1, hW2, hW3, hW4, hWnn, hCW_nn l,
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T)).toSection x),
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)).toSection x)]
    refine le_trans h2 ?_
    have hstep : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 5 l
          (slotExtendIter (I := I) (M := M) g₀ 0 4 1
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
              sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T)))).toSection x) ≤
        fr * ((16 * CW l) * Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3)) :=
      le_trans h1 (mul_le_mul_of_nonneg_left hXi4 hfr_nn)
    refine le_trans (mul_le_mul_of_nonneg_left hstep hfr_nn) (le_of_eq (by ring))
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 6 l
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr ^ 2 * (16 * CW l)) * Combinatorics.windowPairCellCount (i' + 1) (l + 3)) * WT := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hPTO : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Combinatorics.boundedFactorGridWindow b (i + 1) (i' + 1) := by
      refine le_trans (hCP g₁ P htie hδ_le hδ0 hboundP i' x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCP_nn i')
      refine le_trans (antidiagonalTupleGridWindow_mono bP b hbP (fun j => hPT j) (i' + 1)) ?_
      exact palatiniTupleWindow_le_boundedWindow b hb (by omega)
    have hsum2 : ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationOne T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationThree T T +
            sharpGradKoszulWeightedTerm (I := I) (M := M) g₀ g₁ sharpGradKoszulPermutationFour T T))))).toSection x) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr ^ 2 * (16 * CW l)) *
            Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      exact hXiJet l (by omega)
    refine le_trans (mul_le_mul hPTO hsum2
      (Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
      (mul_nonneg (hCP_nn i')
        (Combinatorics.boundedFactorGridWindow_nonneg b hb (i + 1) (i' + 1)))) ?_
    rw [Finset.mul_sum]
    have hgoal : ∀ l ∈ Finset.range (i + 1 - i'),
        CP i' * Combinatorics.boundedFactorGridWindow b (i + 1) (i' + 1) *
          ((fr ^ 2 * (16 * CW l)) *
            Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3)) ≤
        CP i' * ((fr ^ 2 * (16 * CW l)) *
          Combinatorics.windowPairCellCount (i' + 1) (l + 3)) * WT := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hmul := Combinatorics.boundedFactorGridWindow_mul_le b hb (i + 1)
        (i' + 1) (l + 3) (by omega) (by omega)
      have hmono := Combinatorics.boundedFactorGridWindow_mono b hb
        (le_refl (i + 1)) (show i' + 1 + (l + 3) - 1 ≤ i + 3 by omega)
      have hcnn : (0 : ℝ) ≤ CP i' * (fr ^ 2 * (16 * CW l)) :=
        mul_nonneg (hCP_nn i')
          (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hCW_nn l)))
      calc CP i' * Combinatorics.boundedFactorGridWindow b (i + 1) (i' + 1) *
            ((fr ^ 2 * (16 * CW l)) *
              Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3))
          = (CP i' * (fr ^ 2 * (16 * CW l))) *
              (Combinatorics.boundedFactorGridWindow b (i + 1) (i' + 1) *
                Combinatorics.boundedFactorGridWindow b (i + 1) (l + 3)) := by ring
        _ ≤ (CP i' * (fr ^ 2 * (16 * CW l))) *
              (Combinatorics.windowPairCellCount (i' + 1) (l + 3) *
                Combinatorics.boundedFactorGridWindow b (i + 1)
                  (i' + 1 + (l + 3) - 1)) :=
            mul_le_mul_of_nonneg_left hmul hcnn
        _ ≤ (CP i' * (fr ^ 2 * (16 * CW l))) *
              (Combinatorics.windowPairCellCount (i' + 1) (l + 3) * WT) := by
            refine mul_le_mul_of_nonneg_left ?_ hcnn
            refine mul_le_mul_of_nonneg_left hmono ?_
            exact Combinatorics.windowPairCellCount_nonneg _ _
        _ = CP i' * ((fr ^ 2 * (16 * CW l)) *
              Combinatorics.windowPairCellCount (i' + 1) (l + 3)) * WT := by ring
    refine le_trans (Finset.sum_le_sum hgoal) (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  have hrw : ∑ i' ∈ Finset.range (i + 1),
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr ^ 2 * (16 * CW l)) * Combinatorics.windowPairCellCount (i' + 1) (l + 3)) * WT =
      (∑ i' ∈ Finset.range (i + 1),
        CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          (fr ^ 2 * (16 * CW l)) *
            Combinatorics.windowPairCellCount (i' + 1) (l + 3)) * WT := by
    rw [Finset.sum_mul]
  rw [hrw]
  exact le_of_eq (by ring)

theorem exists_ricciCovariantTermSharpGradKoszulResidualField_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ :=
    sharpGradKoszulComposite_pointwise_boundedWindow (I := I) (M := M) g₀ hδ₁_lt
  obtain ⟨Kflat, hKflat_nn, hKflat⟩ :=
    boundedFactorGridWindow_integral_ballUniform_flat_allOrders (I := I) (M := M) g₀ a
      ha_super hR
  refine ⟨fun i => 4 * (C i * Kflat i),
    fun i => mul_nonneg (by norm_num) (mul_nonneg (hC_nn i) (hKflat_nn i)), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    obtain ⟨hs0, hs1⟩ := hs
    have htie0 : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ (s • T) y v w := by
      intro y v w
      have h0 := htie0 y v w
      rwa [show convexPerturbation (I := I) g₀ T 0 s = s • T from by
        rw [convexPerturbation, smul_zero, zero_add]] at h0
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hfield : ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T) =
        ((2 : ℝ) * (s * s)) •
          ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))) := by
      rw [ricciCovariantTermSharpGradKoszulResidualField_eq_decomposition (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (s • T) (s • T) htie]
      rw [sharpGradKoszulDecomposition_smul (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T s]
      rw [operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 (s * s)
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))]
      rw [smul_smul]
    rw [hfield, iteratedCovGrad_smul_real, norm_smul, Real.norm_eq_abs, mul_pow]
    have hss : 0 ≤ s * s := mul_nonneg hs0 hs0
    have hs2 : s * s ≤ 1 := by nlinarith only [hs0, hs1]
    have habs2 : |(2 : ℝ) * (s * s)| ^ 2 ≤ 4 := by
      rw [abs_mul]
      have h1 : |(2 : ℝ)| = 2 := by norm_num
      have h2 : |s * s| = s * s := abs_of_nonneg hss
      rw [h1, h2]
      nlinarith only [hss, hs2]
    have hptx : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))))).toSection x) ≤
          C i * Combinatorics.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3) := by
      intro x
      refine hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (convexPerturbation (I := I) g₀ T 0 s) T
        htie0 hδ_le' hδ0 hδP i x
        (fun l' => ?_)
      rw [hcP, iteratedCovGrad_smul_real]
      rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x) =
          s • ((iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l') x]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x
        ((iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x), hs2, hss]
    obtain ⟨hWint, hWbound⟩ := hKflat T hball i
    have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      2 (2 + i)
      (iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T))))))
      (fun x => C i * Combinatorics.boundedFactorGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 1) (i + 3))
      (hWint.const_mul (C i)) hptx
    have key2 : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))))‖ ^ 2 ≤
        C i * (Kflat i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2)) := by
      refine le_trans key ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hWbound (hC_nn i)
    nlinarith only [key2, habs2, hwin_nn, hC_nn i, hKflat_nn i,
      sq_nonneg ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              ((sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationOne T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationTwo T T) -
          (sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationThree T T +
          sharpGradKoszulWeightedTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) sharpGradKoszulPermutationFour T T)))))‖,
      sq_abs ((2 : ℝ) * (s * s)),
      mul_nonneg (hC_nn i) (mul_nonneg (hKflat_nn i) hwin_nn)]
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ = 0 :=
      smoothCcTensor_norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ 4 * (C i * Kflat i) :=
      mul_nonneg (by norm_num) (mul_nonneg (hC_nn i) (hKflat_nn i))
    nlinarith only [hwin_nn, hK_nn]

private theorem ricciContractionWeightComposite_pointwise_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (Λ0 : ℝ) (hΛ0 : 0 ≤ Λ0) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hboundP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (_hPT : ∀ (l : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) ≤
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x))
        (_hT0 : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x (T.toSection x) ≤ Λ0)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 2 2 i
              (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
                (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
                (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))))).toSection x) ≤
          C i * Combinatorics.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x)) (i + 2) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  have hK4ex : ∀ l' : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ b : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l') b
        ((iteratedCovGrad (I := I) g₀ 6 4 l'
          (cometricDoubleTraceField (I := I) g₀ 4)).toSection b) ≤ K :=
    fun l' => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
      g₀ 6 (4 + l')
      (iteratedCovGrad (I := I) g₀ 6 4 l' (cometricDoubleTraceField (I := I) g₀ 4))
  choose K4 hK4_nn hK4 using hK4ex
  have hK5ex : ∀ m' : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ b : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + m') b
        ((iteratedCovGrad (I := I) g₀ 2 6 m'
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection b) ≤ K :=
    fun m' => exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
      g₀ 2 (6 + m')
      (iteratedCovGrad (I := I) g₀ 2 6 m'
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))
  choose K5 hK5_nn hK5 using hK5ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set C6 : ℕ → ℝ := fun m => diagonalGridGrowthFactor (E := E) m *
    ∑ m' ∈ Finset.range (m + 1),
      K5 m' * (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) with hC6_def
  have hC6_nn : ∀ m, 0 ≤ C6 m := by
    intro m
    rw [hC6_def]
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) m)
      (Finset.sum_nonneg fun m' _ => mul_nonneg (hK5_nn m')
        (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
  set C7 : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    ∑ l' ∈ Finset.range (l + 1),
      K4 l' * ∑ m ∈ Finset.range (l + 1 - l'), C6 m with hC7_def
  have hC7_nn : ∀ l, 0 ≤ C7 l := by
    intro l
    rw [hC7_def]
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun l' _ => mul_nonneg (hK4_nn l')
        (Finset.sum_nonneg fun m _ => hC6_nn m))
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (4 * C7 l))) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg (by norm_num) (hC7_nn l))))
          (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P T htie δ hδ_le hδ0 hboundP hPT hT0 i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' T).toSection x) with hb_def
  set bP : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hbP_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbP : ∀ l', 0 ≤ bP l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hbPb : ∀ l', bP l' ≤ b l' := fun l' => hPT l' x
  set W : ℝ := Combinatorics.antidiagonalTupleGridWindow b (i + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  have hTcell : ∀ n : ℕ, b n ≤ (Λ0 + 1) * Combinatorics.antidiagonalTupleGridWindow b (n + 1) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · subst hn0
      have h0 : b 0 ≤ Λ0 := by
        have := hT0 x
        rw [hb_def]
        simpa [iteratedCovGrad_zero] using this
      have hone : (1 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (0 + 1) :=
        Combinatorics.one_le_antidiagonalTupleGridWindow b hb (by norm_num)
      nlinarith only [hΛ0, hone, h0, hb 0]
    · have hsingle : b n ≤ Combinatorics.antidiagonalTupleGrid b n :=
        le_antidiagonalTupleGrid b hb n hn1
      have hgw : Combinatorics.antidiagonalTupleGrid b n ≤
          Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
        Combinatorics.antidiagonalTupleGrid_le_window b hb (by omega)
      have hwnn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (n + 1) :=
        Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (n + 1)
      nlinarith only [le_trans hsingle hgw, hΛ0, hwnn]
  have hInner : ∀ m : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
        ((iteratedCovGrad (I := I) g₀ 0 6 m
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) ≤
        C6 m * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
    intro m
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ m 0 2 6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T x) ?_
    have hwin_nn : (0 : ℝ) ≤ Combinatorics.antidiagonalTupleGridWindow b (m + 2) :=
      Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (m + 2)
    have hcell : ∀ m' ∈ Finset.range (m + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + m') x
            ((iteratedCovGrad (I := I) g₀ 2 6 m'
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) *
          ∑ n ∈ Finset.range (m + 1 - m'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
              ((iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x) ≤
        (K5 m' * (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1))) *
          Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
      intro m' hm'
      rw [Finset.mem_range] at hm'
      have hA1 := hK5 m' x
      have hA2 : (∑ n ∈ Finset.range (m + 1 - m'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x)) ≤
          (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) *
            Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
        have hstep : ∀ n ∈ Finset.range (m + 1 - m'), b n ≤
            (Λ0 + 1) * Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
          intro n hn
          rw [Finset.mem_range] at hn
          refine le_trans (hTcell n) ?_
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
        calc (∑ n ∈ Finset.range (m + 1 - m'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
                ((iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x))
            ≤ ∑ _n ∈ Finset.range (m + 1 - m'),
                (Λ0 + 1) * Combinatorics.antidiagonalTupleGridWindow b (m + 2) :=
              Finset.sum_le_sum hstep
          _ = (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) *
                Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
              ring
      have hsum_nn : (0 : ℝ) ≤ ∑ n ∈ Finset.range (m + 1 - m'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
            ((iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x) :=
        Finset.sum_nonneg fun n _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + n) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + m') x
            ((iteratedCovGrad (I := I) g₀ 2 6 m'
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) *
          ∑ n ∈ Finset.range (m + 1 - m'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + n) x
              ((iteratedCovGrad (I := I) g₀ 0 2 n T).toSection x)
          ≤ K5 m' * ((((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1)) *
              Combinatorics.antidiagonalTupleGridWindow b (m + 2)) :=
            mul_le_mul hA1 hA2 hsum_nn (hK5_nn m')
        _ = (K5 m' * (((m + 1 - m' : ℕ) : ℝ) * (Λ0 + 1))) *
              Combinatorics.antidiagonalTupleGridWindow b (m + 2) := by ring
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
      (operatorFieldApplicationGdiag_nonneg (E := E) m)) ?_
    rw [hC6_def, ← Finset.sum_mul, ← mul_assoc]
  have hWA : ∀ (σw : Equiv.Perm (Fin 6)) (l : ℕ),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)))).toSection x) ≤
        C7 l * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
    intro σw l
    refine le_trans
      (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
      (I := I) (M := M) g₀ l 0 6 4
      (cometricDoubleTraceField (I := I) g₀ 4)
      (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)) x) ?_
    have hperm : ∀ m : ℕ,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
          ((iteratedCovGrad (I := I) g₀ 0 6 m
            (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
              (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
          ((iteratedCovGrad (I := I) g₀ 0 6 m
            (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)).toSection x) :=
      fun m => riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M)
        g₀ 0 6 σw
        (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T)
        (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
          (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))
        (fun y d => by
          rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) m x
    have hcell : ∀ l' ∈ Finset.range (l + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l') x
            ((iteratedCovGrad (I := I) g₀ 6 4 l'
              (cometricDoubleTraceField (I := I) g₀ 4)).toSection x) *
          ∑ m ∈ Finset.range (l + 1 - l'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
              ((iteratedCovGrad (I := I) g₀ 0 6 m
                (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                  (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) ≤
        (K4 l' * ∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
          Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
      intro l' hl'
      rw [Finset.mem_range] at hl'
      have hA1 := hK4 l' x
      have hA2 : (∑ m ∈ Finset.range (l + 1 - l'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
            ((iteratedCovGrad (I := I) g₀ 0 6 m
              (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x)) ≤
          (∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [hperm m]
        refine le_trans (hInner m) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hC6_nn m)
        exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
      have hsum_nn : (0 : ℝ) ≤ ∑ m ∈ Finset.range (l + 1 - l'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
            ((iteratedCovGrad (I := I) g₀ 0 6 m
              (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                  (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x) :=
        Finset.sum_nonneg fun m _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (6 + m) x _
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l') x
            ((iteratedCovGrad (I := I) g₀ 6 4 l'
              (cometricDoubleTraceField (I := I) g₀ 4)).toSection x) *
          ∑ m ∈ Finset.range (l + 1 - l'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (6 + m) x
              ((iteratedCovGrad (I := I) g₀ 0 6 m
                (rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 σw
                  (ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
                    (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) T))).toSection x)
          ≤ K4 l' * ((∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 2)) :=
            mul_le_mul hA1 hA2 hsum_nn (hK4_nn l')
        _ = (K4 l' * ∑ m ∈ Finset.range (l + 1 - l'), C6 m) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by ring
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
      (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
    rw [hC7_def, ← Finset.sum_mul, ← mul_assoc]
  have hXitower : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) ≤
      (fr * (fr * (4 * C7 l))) * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
    intro l
    have hperm := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I)
      (M := M)
      g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))
      (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))
      (fun y d => by
        rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h2 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
      (slotExtendIter (I := I) (M := M) g₀ 0 4 1
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) l x
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) l x
    have hW4 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) ≤
        (4 * C7 l) * Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by
      rw [iteratedCovGrad_add]
      have hsplit : ((iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T) +
          iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) =
          (iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T)).toSection x +
            (iteratedCovGrad (I := I) g₀ 0 4 l
              (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x := by
        rw [SmoothCcTensor.toSection_add]
        rfl
      rw [hsplit]
      have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T)).toSection x)
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x)
      have hA' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T)).toSection x) ≤
          C7 l * Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
        hWA (Equiv.swap (1 : Fin 6) 3) l
      have hB' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x) ≤
          C7 l * Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
        hWA palatiniRicciContractionWeightBPerm l
      linarith
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)
        ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 5 l
              (slotExtendIter (I := I) (M := M) g₀ 0 4 1
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) := h2
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)).toSection x)) :=
          mul_le_mul_of_nonneg_left h1 hfr_nn
      _ ≤ fr * (fr * ((4 * C7 l) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW4 hfr_nn) hfr_nn
      _ = (fr * (fr * (4 * C7 l))) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) := by ring
  refine le_trans
    (riemannianFiberNormSq_iteratedCovGrad_ccTensorCompose_diagonalProductGrid_leftFactor_le
    (I := I) (M := M) g₀ i 2 6 2
    (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))) x) ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 6 2 i'
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 6 l
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                    palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) ≤
      (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (4 * C7 l))) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 6 2 i'
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CP i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) := by
      refine le_trans (hCP g₁ P htie hδ_le hδ0 hboundP i' x) ?_
      exact mul_le_mul_of_nonneg_left
        (antidiagonalTupleGridWindow_mono bP b hbP hbPb (i' + 1)) (hCP_nn i')
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr * (fr * (4 * C7 l))) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2) :=
      Finset.sum_le_sum fun l _ => hXitower l
    have hsum_nn : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _
    have hA1_rhs_nn : (0 : ℝ) ≤ CP i' *
        Combinatorics.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hCP_nn i')
        (Combinatorics.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * (4 * C7 l))) *
          Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1)) * W =
        ∑ l ∈ Finset.range (i + 1 - i'),
          (CP i' * ((fr * (fr * (4 * C7 l))) *
            Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
        Combinatorics.antidiagonalTupleGridWindow b (l + 1 + 1) ≤
        Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) *
          Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) :=
      Combinatorics.antidiagonalTupleGridWindow_mul_le b hb i' (l + 1)
    have hmono : Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) ≤ W := by
      rw [hW_def]
      exact Combinatorics.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hfrC_nn : (0 : ℝ) ≤ fr * (fr * (4 * C7 l)) :=
      mul_nonneg hfr_nn (mul_nonneg hfr_nn (mul_nonneg (by norm_num) (hC7_nn l)))
    calc CP i' * Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
          ((fr * (fr * (4 * C7 l))) *
            Combinatorics.antidiagonalTupleGridWindow b (l + 2))
        = (CP i' * (fr * (fr * (4 * C7 l)))) *
            (Combinatorics.antidiagonalTupleGridWindow b (i' + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (l + 1 + 1)) := by
          rw [show l + 2 = l + 1 + 1 from rfl]
          ring
      _ ≤ (CP i' * (fr * (fr * (4 * C7 l)))) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) *
              Combinatorics.antidiagonalTupleGridWindow b (i' + (l + 1) + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hCP_nn i') hfrC_nn
      _ ≤ (CP i' * (fr * (fr * (4 * C7 l)))) *
            (Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCP_nn i') hfrC_nn)
          exact mul_le_mul_of_nonneg_left hmono
            (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)
      _ = (CP i' * ((fr * (fr * (4 * C7 l))) *
            Combinatorics.antidiagonalTupleGridWindowMulConst i' (l + 1))) * W := by
          ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

theorem exists_ricciContractionRemainderField_metricPerturbationPath_l2JetWindow
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciContractionRemainderField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨Csob, hCsob_nn, hTcapAll⟩ :=
    exists_sobolevConst_riemannianFiberNormSq_T_le_sq (I := I) (M := M) g₀ a ha_super
  obtain ⟨C, hC_nn, hpt⟩ := ricciContractionWeightComposite_pointwise_gridWindow (I := I) (M := M)
    g₀ hδ₁_lt ((Csob * R) ^ 2) (sq_nonneg _)
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    palatiniL2_tameEnvelope_of_gridWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 2), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k), ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ T hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
      fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
    obtain ⟨hs0, hs1⟩ := hs
    have hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
      intro y v w
      have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
        ring
      rwa [heq] at hraw
    have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
      rw [convexPerturbation, smul_zero, zero_add]
    have hPT : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l
              (convexPerturbation (I := I) g₀ T 0 s)).toSection x) ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) := by
      intro l x
      rw [hcP, iteratedCovGrad_smul_real]
      rw [show ((s • iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) =
          s • ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) from by
        rw [SmoothCcTensor.toSection_smul]
        rfl]
      rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + l) x]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
      nlinarith only [riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x), hs2]
    have hfield : ricciContractionRemainderField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T) =
        ((-(1 / 2) : ℝ) * s) •
          ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))) := by
      rw [palatiniRicciContraction_eq_decomposition (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T)]
      rw [palatiniRicciContractionXi_smul (I := I) (M := M) g₀ T s]
      rw [operatorFieldComposition_smul_right (I := I) (M := M) g₀ 2 6 2 s
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)))]
      rw [smul_smul]
    rw [hfield, iteratedCovGrad_smul_real, norm_smul, Real.norm_eq_abs, mul_pow]
    have habs2 : |(-(1 / 2) : ℝ) * s| ^ 2 ≤ 1 := by
      rw [abs_mul]
      have h1 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      have h2 : |s| ≤ 1 := by
        rw [abs_of_nonneg hs0]
        exact hs1
      rw [h1]
      nlinarith only [abs_nonneg s, h2]
    have hmain := hKg T hball i (C i) (hC_nn i)
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))))
      (fun x => hpt (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (convexPerturbation (I := I) g₀ T 0 s) T htie hδ_le' hδ0 hδP hPT
        (fun x' => hTcapAll T hR hball x') i x)
    nlinarith only [hmain, habs2, sq_nonneg ‖iteratedCovGrad (I := I) g₀ 2 2 i
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 termPairTraceSlotPerm6
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))))‖,
      sq_abs ((-(1 / 2) : ℝ) * s)]
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciContractionRemainderField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) (s • T))‖ = 0 :=
      smoothCcTensor_norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 2), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k)
    nlinarith only [hwin_nn, hK_nn]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/ResidualCoefficientJetBounds.lean ======
