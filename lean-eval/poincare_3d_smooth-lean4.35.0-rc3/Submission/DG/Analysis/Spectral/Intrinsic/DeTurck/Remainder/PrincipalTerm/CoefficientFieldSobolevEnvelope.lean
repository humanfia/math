-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/PrincipalTerm/SpectralGarding.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CometricDoubleTraceTransport.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CurvatureCommutatorJetTower.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CoefficientFieldSobolevEnvelope.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.EnergyCrossTerm
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.PartitionOfUnityNormComparison
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.HigherOrderTame
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import Submission.DG.Analysis.Sobolev.TensorHilbert.ConnectionLaplacian.CommutatorCoefficientTame
import Submission.DG.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Garding.ChartSobolevBound
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedCovariantTensor
import Submission.DG.Analysis.Integration.L2.Tensor.FiberNormBounds
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import Submission.DG.Analysis.Integration.L2.Tensor.FiniteProductHolder
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ResolventFactorization
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedMixedTensor
import Submission.DG.Geometry.Curvature.RoughLaplacian.Commutator.TensorSlotSwap
import Submission.DG.Geometry.Curvature.RoughLaplacian.Commutator.HomFieldJetDecomposition
import Submission.DG.Analysis.Estimates.ProductBounds
import Submission.DG.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import Submission.DG.Analysis.Convex.LogConvexSequence
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Pairing.CrossScale

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/PrincipalTerm/SpectralGarding.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem deTurckPrincipalCometricTerm_spectralGarding_kernel [Nonempty M]
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 4 * Module.finrank ℝ E + 10 ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3)
    (hδ_fibre : ∀ (T₀ : SmoothCcTensor g₀ 0 2),
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
      metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T₀) δ) :
    ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ (m : ℕ) (T₀ : SmoothCcTensor g₀ 0 2)
        (hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ)
            (deTurckPrincipalCometricTerm (I := I) (M := M) g₀
              (tensorSectionRealizeMetric (I := I) g₀ T₀
                (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
                (hδ_fibre T₀ hball)) T₀)‖ ≤
          deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)) *
              ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ)
                (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ +
            Clower m * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((m : ℝ) + 1) T₀‖ :=
  deTurckPrincipalCometricTerm_realize_Hs_norm_le (I := I) (M := M) g₀ a
    ha_super hR₀ hδ_le hδ_fibre

theorem exists_smoothCcToTensorHs_deTurckPrincipalCometricTerm_principal_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 4 * Module.finrank ℝ E + 10 ≤ a) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3)
    (hδ_fibre : ∀ (T₀ : SmoothCcTensor g₀ 0 2),
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
      metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T₀) δ) :
    ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ (m : ℕ) (T₀ : SmoothCcTensor g₀ 0 2)
        (hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀),
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ)
            (deTurckPrincipalCometricTerm (I := I) (M := M) g₀
              (tensorSectionRealizeMetric (I := I) g₀ T₀
                (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
                (hδ_fibre T₀ hball)) T₀)‖ ≤
          deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)) *
              ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ)
                (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ +
            Clower m * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((m : ℝ) + 1) T₀‖ := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun _ => 0, fun _ => le_refl 0, fun m T₀ hball => ?_⟩
    have hzero : ∀ (τ : ℝ) (X : SmoothCcTensor g₀ 0 2),
        smoothCcToTensorHs (I := I) (M := M) g₀ τ X = 0 := by
      intro τ X
      have hL2norm : ‖SmoothCcTensor.toL2 X‖ = 0 := by
        rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_def,
          DifferentialGeometry.Integral.L2.tensorL2Norm,
          DifferentialGeometry.Integral.L2.tensorL2Inner,
          MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
      have hL2 : SmoothCcTensor.toL2 X = 0 := norm_eq_zero.mp hL2norm
      refine TensorHs.ext (funext fun i => ?_)
      rw [smoothCcToTensorHs_coeff, TensorHs.zero_coeff,
        hL2, tensorL2Coeff_eq_inner, inner_zero_right]
    rw [hzero, hzero, hzero]
    simp
  · exact deTurckPrincipalCometricTerm_spectralGarding_kernel (I := I) (M := M) g₀ a
      ha_super hR₀ hδ_le hδ_fibre

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/PrincipalTerm/SpectralGarding.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CometricDoubleTraceTransport.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tangentSpaceModel_cons_cons (x : M) {s : ℕ}
    (a b : TangentSpace I x) (m : Fin s → TangentSpace I x) :
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((Fin.cons a (Fin.cons b m) : Fin (s + 2) → TangentSpace I x) i)) =
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x a)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x b)
          (fun i : Fin s => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))) :
            Fin (s + 2) → E) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl

section BalLadder

variable (g₀ : SmoothRiemannianMetric I M)

open DifferentialGeometry.Tensor0SBundle in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
private lemma rawTensorConnLap_frame_sum_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) (D : Tensor0SSpace r I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (rawTensorConnLapSmooth (I := I) g r s Φ).toSection x) D) m =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            (iteratedCovGrad (I := I) g r s 2 Φ).toSection x) D)
          (Fin.cons (smoothOrthoFrame (I := I) g x i x)
            (Fin.cons (smoothOrthoFrame (I := I) g x i x) m)) := by
  classical
  have hsec : (rawTensorConnLapSmooth (I := I) g r s Φ).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun z : M => Φ.toSection z) x) := by
    rw [rawTensorConnLapSmooth_toSection_apply (I := I) g r s Φ x,
      rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g r s
        (fun z : M => Φ.toSection z) x]
  have happ : (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
      (rawTensorConnLapSmooth (I := I) g r s Φ).toSection x) D =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g r s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun z : M => Φ.toSection z) x) D := by
    rw [hsec, sum_apply]
  rw [happ, Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (iteratedCovGrad (I := I) g r s 2 Φ).toSection x =
      (covGrad (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s Φ)).toSection x from rfl]
  exact (secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) g r s Φ
    (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x i)
    x D m).symm

open DifferentialGeometry.Tensor0SBundle in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma operatorFieldComposition_cometricDoubleTrace_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (K : SmoothCcTensor g r (s + 2)) (x : M) (D : Tensor0SSpace r I x)
    (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
            (DeTurck.cometricDoubleTraceField (I := I) g s) K).toSection x) D) m =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
            K.toSection x) D)
          (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (DeTurck.cometricLmodel (I := I) g x
                (modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))))
            (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) m)) := by
  rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        (ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
          (DeTurck.cometricDoubleTraceField (I := I) g s) K).toSection x) D =
      DeTurck.cometricDoubleTraceFib (I := I) g s x
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          K.toSection x) D) from rfl]
  rw [← Tensor0SSpace.toModel_apply_tangent]
  rw [DeTurck.cometricDoubleTraceFib_toModel]
  simp only [← Tensor0SSpace.toModel_apply_tangent]
  simpa only [tangentSpaceModel_cons_cons, Fin.cons_zero, Fin.cons_succ,
    ContinuousLinearEquiv.apply_symm_apply] using
    DeTurck.modelDoubleTrace_apply (E := E) s (DeTurck.cometricLmodel (I := I) g x)
      (Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          K.toSection x) D))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))

open DifferentialGeometry.Tensor0SBundle in
omit [SigmaCompactSpace M] in
private lemma rawTensorConnLap_toSection_eq_cometricDoubleTrace (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (x : M) :
    (rawTensorConnLapSmooth (I := I) g r s Φ).toSection x =
      (ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
        (DeTurck.cometricDoubleTraceField (I := I) g s)
        (iteratedCovGrad (I := I) g r s 2 Φ)).toSection x := by
  classical
  apply tensorRS_eq_of_eval_eq
  intro D m
  refine (rawTensorConnLap_frame_sum_apply (I := I) g r s Φ x D m).trans ?_
  refine Eq.trans ?_ (operatorFieldComposition_cometricDoubleTrace_apply (I := I) g r s
    (iteratedCovGrad (I := I) g r s 2 Φ) x D m).symm
  simp only [← Tensor0SSpace.toModel_apply_tangent]
  simpa only [tangentSpaceModel_cons_cons, Fin.cons_zero, Fin.cons_succ,
    ContinuousLinearEquiv.apply_symm_apply] using
    (DeTurck.cometric_dualTrace_eq_orthoFrame_diag (I := I) g (s := s) x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          (iteratedCovGrad (I := I) g r s 2 Φ).toSection x) D))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))).symm

omit [SigmaCompactSpace M] in
theorem rawTensorConnLapSmooth_eq_operatorFieldComposition_cometricDoubleTrace_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Φ : SmoothCcTensor g r s) :
    rawTensorConnLapSmooth (I := I) g r s Φ =
      ccOperatorFieldComp (I := I) (M := M) g r (s + 2) s
        (DeTurck.cometricDoubleTraceField (I := I) g s)
        (iteratedCovGrad (I := I) g r s 2 Φ) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  exact rawTensorConnLap_toSection_eq_cometricDoubleTrace (I := I) g r s Φ x

omit [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] in
lemma oneMinusConnLapSmoothIter_sub (g : SmoothRiemannianMetric I M) (r s : ℕ) (q : ℕ)
    (A B : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s q (A - B) =
      oneMinusConnLapSmoothIter (I := I) g r s q A -
        oneMinusConnLapSmoothIter (I := I) g r s q B := by
  induction q with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ k ih =>
    rw [oneMinusConnLapSmoothIter_succ, oneMinusConnLapSmoothIter_succ,
      oneMinusConnLapSmoothIter_succ, ih]
    unfold oneMinusConnLapSmooth
    rw [rawTensorConnLapSmooth_sub]
    abel

omit [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] in
private lemma rawTensorConnLap_add (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A B : SmoothCcTensor g r s) :
    rawTensorConnLapSmooth (I := I) g r s (A + B) =
      rawTensorConnLapSmooth (I := I) g r s A + rawTensorConnLapSmooth (I := I) g r s B := by
  have h0 : rawTensorConnLapSmooth (I := I) g r s (0 : SmoothCcTensor g r s) = 0 := by
    have := rawTensorConnLapSmooth_sub (I := I) (M := M) g r s A A
    rw [sub_self, sub_self] at this
    exact this
  have hneg : rawTensorConnLapSmooth (I := I) g r s (-B) =
      -rawTensorConnLapSmooth (I := I) g r s B := by
    have := rawTensorConnLapSmooth_sub (I := I) (M := M) g r s 0 B
    rw [zero_sub, h0, zero_sub] at this
    exact this
  have := rawTensorConnLapSmooth_sub (I := I) (M := M) g r s A (-B)
  rw [sub_neg_eq_add, hneg, sub_neg_eq_add] at this
  exact this

omit [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] in
private lemma commutatorCorrection_add (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (A B : SmoothCcTensor g r s) :
    oneMinusConnLapSmooth (I := I) g r s (A + B) =
      oneMinusConnLapSmooth (I := I) g r s A + oneMinusConnLapSmooth (I := I) g r s B := by
  unfold oneMinusConnLapSmooth
  rw [rawTensorConnLap_add]
  abel

omit [SigmaCompactSpace M] in
private lemma operatorFieldApplication_connLap_commutator (Φ : SmoothCcTensor g₀ 2 2) (W : SmoothCcTensor g₀ 0 2) :
    oneMinusConnLapSmooth (I := I) g₀ 0 2 (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W) =
      operatorFieldApply (I := I) (M := M) g₀ 2 2 (oneMinusConnLapSmooth (I := I) g₀ 2 2 Φ) W +
        (-(operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ (rawTensorConnLapSmooth (I := I) g₀ 0 2 W))
          - operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
            (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
              (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                (slotExtend (I := I) (M := M) g₀ 2 (2 + 1) (covGrad (I := I) (M := M) g₀ 2 2 Φ))
                (covGrad (I := I) (M := M) g₀ 0 2 W))
          - operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
            (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
              (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                  (slotExtend (I := I) (M := M) g₀ 2 2 Φ))
                (covGrad (I := I) (M := M) g₀ 0 2 W))) := by
  have hlap : operatorFieldApply (I := I) (M := M) g₀ 2 2 (rawTensorConnLapSmooth (I := I) g₀ 2 2 Φ)
    W =
      operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
        (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
        (operatorFieldApply (I := I) (M := M) g₀ 2 (2 + 2)
          (covGrad (I := I) (M := M) g₀ 2 (2 + 1) (covGrad (I := I) (M := M) g₀ 2 2 Φ)) W) := by
    rw [rawTensorConnLapSmooth_eq_operatorFieldComposition_cometricDoubleTrace_rs (I := I) (M := M) g₀ 2 2 Φ]
    rw [show iteratedCovGrad (I := I) g₀ 2 2 2 Φ =
        covGrad (I := I) (M := M) g₀ 2 (2 + 1) (covGrad (I := I) (M := M) g₀ 2 2 Φ) from rfl]
    exact (SmoothCcTensor.ext_iff.mpr rfl).symm
  have hpeel := rawTensorConnLap_operatorFieldApplication_comm_of_rank (I := I) g₀ 2 2 Φ W
  unfold oneMinusConnLapSmooth
  rw [hpeel, operatorFieldApplication_sub_left (I := I) (M := M) g₀ 2 2 Φ
    (rawTensorConnLapSmooth (I := I) g₀ 2 2 Φ) W, hlap]
  abel

omit [SigmaCompactSpace M] in
lemma DeTurckRemainderPrincipalTerm.connLapIterate_operatorFieldApplication_decomposition (Φ : SmoothCcTensor g₀ 2 2) (W : SmoothCcTensor g₀ 0 2) (p : ℕ) :
    oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W) =
      operatorFieldApply (I := I) (M := M) g₀ 2 2 (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W
        +
        ∑ q ∈ Finset.range p, oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q)
          (-(operatorFieldApply (I := I) (M := M) g₀ 2 2
            (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)
                (rawTensorConnLapSmooth (I := I) g₀ 0 2 W))
            - operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
              (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
                (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                  (slotExtend (I := I) (M := M) g₀ 2 (2 + 1)
                    (covGrad (I := I) (M := M) g₀ 2 2
                      (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
                  (covGrad (I := I) (M := M) g₀ 0 2 W))
            - operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
              (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
                (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
                  (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
                    (slotExtend (I := I) (M := M) g₀ 2 2
                      (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
                  (covGrad (I := I) (M := M) g₀ 0 2 W))) := by
  classical
  set Efun : ℕ → SmoothCcTensor g₀ 0 2 := fun q =>
    -(operatorFieldApply (I := I) (M := M) g₀ 2 2 (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 W))
      - operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
        (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
          (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
            (slotExtend (I := I) (M := M) g₀ 2 (2 + 1)
              (covGrad (I := I) (M := M) g₀ 2 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
            (covGrad (I := I) (M := M) g₀ 0 2 W))
      - operatorFieldApply (I := I) (M := M) g₀ (2 + 2) 2
        (DeTurck.cometricDoubleTraceField (I := I) g₀ 2)
          (operatorFieldApply (I := I) (M := M) g₀ (2 + 1) (2 + 2)
            (covGrad (I := I) (M := M) g₀ (2 + 1) (2 + 1)
              (slotExtend (I := I) (M := M) g₀ 2 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q Φ)))
            (covGrad (I := I) (M := M) g₀ 0 2 W)) with hEfun
  induction p with
  | zero =>
    simp only [oneMinusConnLapSmoothIter_zero, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ p ih =>
    have hPhom : ∀ (A B : SmoothCcTensor g₀ 0 2),
        oneMinusConnLapSmooth (I := I) g₀ 0 2 (A + B) =
          oneMinusConnLapSmooth (I := I) g₀ 0 2 A +
            oneMinusConnLapSmooth (I := I) g₀ 0 2 B :=
      fun A B => commutatorCorrection_add (I := I) (M := M) g₀ 0 2 A B
    have hpeelp := operatorFieldApplication_connLap_commutator (I := I) (M := M) g₀
      (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W
    calc oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1)
          (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W) = oneMinusConnLapSmooth (I := I) g₀ 0 2
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p
              (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ W)) := by
          rw [oneMinusConnLapSmoothIter_succ]
      _ = oneMinusConnLapSmooth (I := I) g₀ 0 2
            (operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W +
              ∑ q ∈ Finset.range p,
                oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q) (Efun q)) := by
          rw [ih]
      _ = oneMinusConnLapSmooth (I := I) g₀ 0 2
            (operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 p Φ) W) +
            ∑ q ∈ Finset.range p,
              oneMinusConnLapSmooth (I := I) g₀ 0 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q) (Efun q)) := by
          rw [hPhom]
          congr 1
          exact map_sum (AddMonoidHom.mk' (oneMinusConnLapSmooth (I := I) g₀ 0 2)
            (fun A B => hPhom A B)) (fun q => oneMinusConnLapSmoothIter (I := I) g₀ 0 2
              (p - 1 - q) (Efun q)) (Finset.range p)
      _ = (operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 (p + 1) Φ) W + Efun p) +
            ∑ q ∈ Finset.range p,
              oneMinusConnLapSmooth (I := I) g₀ 0 2
                (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p - 1 - q) (Efun q)) := by
          rw [hpeelp, ← oneMinusConnLapSmoothIter_succ (I := I) g₀ 2 2 p Φ]
      _ = (operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 (p + 1) Φ) W + Efun p) +
            ∑ q ∈ Finset.range p,
              oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1 - 1 - q) (Efun q) := by
          congr 1
          refine Finset.sum_congr rfl (fun q hq => ?_)
          have hqlt : q < p := Finset.mem_range.mp hq
          rw [← oneMinusConnLapSmoothIter_succ (I := I) g₀ 0 2 (p - 1 - q) (Efun q),
            show p - 1 - q + 1 = p + 1 - 1 - q from by omega]
      _ = operatorFieldApply (I := I) (M := M) g₀ 2 2
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 (p + 1) Φ) W +
            ∑ q ∈ Finset.range (p + 1),
              oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1 - 1 - q) (Efun q) := by
          rw [Finset.sum_range_succ,
            show p + 1 - 1 - p = 0 from by omega, oneMinusConnLapSmoothIter_zero]
          abel

end BalLadder

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CometricDoubleTraceTransport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CurvatureCommutatorJetTower.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section BalLadder

variable (g₀ : SmoothRiemannianMetric I M)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma norm_iteratedCovGrad_iteratedCovGrad_eq (g : SmoothRiemannianMetric I M) (r s j i : ℕ)
    (Ψ : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r (s + j) i (iteratedCovGrad (I := I) g r s j Ψ)‖ =
      ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖ := by
  have hnn1 : 0 ≤ ‖iteratedCovGrad (I := I) g r (s + j) i
      (iteratedCovGrad (I := I) g r s j Ψ)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖ := norm_nonneg _
  have hsq : ‖iteratedCovGrad (I := I) g r (s + j) i
        (iteratedCovGrad (I := I) g r s j Ψ)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖ ^ 2 := by
    simp only [SmoothCcTensor.norm_def]
    rw [tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r
        ((s + j) + i),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r
        (s + (j + i))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g r s j i Ψ x
  nlinarith [hsq, hnn1, hnn2,
    sq_nonneg (‖iteratedCovGrad (I := I) g r (s + j) i
        (iteratedCovGrad (I := I) g r s j Ψ)‖ -
      ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
lemma normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (g : SmoothRiemannianMetric I M)
    {rz sz rw : ℕ} (Z : SmoothCcTensor g rz sz) (c : ℝ)
    (sw : ℕ → ℕ) (F : (i : ℕ) → SmoothCcTensor g rw (sw i)) (n : ℕ)
    (hpt : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g rz sz x (Z.toSection x) ≤
      c * ∑ i ∈ Finset.range n,
        riemannianFiberNormSq (I := I) (M := M) g rw (sw i) x ((F i).toSection x)) :
    ‖Z‖ ^ 2 ≤ c * ∑ i ∈ Finset.range n, ‖F i‖ ^ 2 := by
  have hint : MeasureTheory.Integrable
      (fun x => c * ∑ i ∈ Finset.range n,
        riemannianFiberNormSq (I := I) (M := M) g rw (sw i) x ((F i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.Integrable.const_mul ?_ c
    exact MeasureTheory.integrable_finsetSum _ (fun i _ =>
      integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g rw (sw i) (F i))
  have h1 := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g rz sz
    Z _ hint hpt
  rw [MeasureTheory.integral_const_mul] at h1
  rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
    integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g rw (sw i) (F i))] at h1
  refine le_trans h1 (le_of_eq ?_)
  refine congrArg (fun t => c * t) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g rw (sw i)]

private lemma shift_sq_sum_le (u : ℕ → ℝ) (hu : ∀ b, 0 ≤ u b) (j m : ℕ) (hm : m ≤ 2) :
    ∑ i ∈ Finset.range (1 + j), (u (i + m)) ^ 2 ≤ (∑ b ∈ Finset.range (j + 3), u b) ^ 2 := by
  have h1 : ∑ i ∈ Finset.range (1 + j), (u (i + m)) ^ 2 =
      ∑ b ∈ Finset.image (· + m) (Finset.range (1 + j)), (u b) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => sq_nonneg _))
    (DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg u hu)
  intro b hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  have := Finset.mem_range.mp hi
  exact Finset.mem_range.mpr (by omega)

private lemma pointwiseTensorCurvRS_jet_le (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (j : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r (s + 1) j
            (pointwiseTensorCurvRS (I := I) (M := M) g r s S)‖ ≤
          K j * ∑ b ∈ Finset.range (j + 3), ‖iteratedCovGrad (I := I) g r s b S‖ := by
  classical
  obtain ⟨Q₀, Q₁, Q₂, hQ⟩ :=
    exists_pointwiseTensorCurvRS_homField_jetDecomposition (I := I) (M := M) g r s
  obtain ⟨cc₀, hcc₀_nn, hcc₀⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound (I := I) (M := M) g r s (s + 1) Q₀
  obtain ⟨cc₁, hcc₁_nn, hcc₁⟩ :=
    exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g r s 1 (s + 1) Q₁
  obtain ⟨cc₂, hcc₂_nn, hcc₂⟩ :=
    exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g r s 2 (s + 1) Q₂
  refine ⟨fun j => Real.sqrt (cc₀ j) + Real.sqrt (cc₁ j) + Real.sqrt (cc₂ j),
    fun j => by positivity, fun j S => ?_⟩
  set Sj : ℝ := ∑ b ∈ Finset.range (j + 3), ‖iteratedCovGrad (I := I) g r s b S‖ with hSj_def
  have hSj_nn : 0 ≤ Sj := Finset.sum_nonneg (fun b _ => norm_nonneg _)
  have h₀ : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S)‖ ≤ Real.sqrt (cc₀ j) * Sj := by
    have hsq := normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (I := I) (M := M) g
      (iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S))
      (cc₀ j) (fun i => s + i)
      (fun i => iteratedCovGrad (I := I) g r s i S) (j + 1) (fun x => hcc₀ S j x)
    have hsum_le : ∑ i ∈ Finset.range (j + 1),
        ‖iteratedCovGrad (I := I) g r s i S‖ ^ 2 ≤ Sj ^ 2 := by
      have := shift_sq_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b => norm_nonneg _) j 0 (by omega)
      simpa [Nat.add_comm 1 j] using this
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hSj_nn)
    rw [mul_pow, Real.sq_sqrt (hcc₀_nn j)]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_le (hcc₀_nn j))
  have h₁ : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
        (iteratedCovGrad (I := I) g r s 1 S))‖ ≤ Real.sqrt (cc₁ j) * Sj := by
    have hsq := normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (I := I) (M := M) g
      (iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (iteratedCovGrad (I := I) g r s 1 S)))
      (cc₁ j) (fun i => s + (i + 1))
      (fun i => iteratedCovGrad (I := I) g r s (i + 1) S) (1 + j) (fun x => hcc₁ S j x)
    have hsum_le : ∑ i ∈ Finset.range (1 + j),
        ‖iteratedCovGrad (I := I) g r s (i + 1) S‖ ^ 2 ≤ Sj ^ 2 :=
      shift_sq_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b => norm_nonneg _) j 1 (by omega)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hSj_nn)
    rw [mul_pow, Real.sq_sqrt (hcc₁_nn j)]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_le (hcc₁_nn j))
  have h₂ : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
        (iteratedCovGrad (I := I) g r s 2 S))‖ ≤ Real.sqrt (cc₂ j) * Sj := by
    have hsq := normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (I := I) (M := M) g
      (iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
          (iteratedCovGrad (I := I) g r s 2 S)))
      (cc₂ j) (fun i => s + (i + 2))
      (fun i => iteratedCovGrad (I := I) g r s (i + 2) S) (1 + j) (fun x => hcc₂ S j x)
    have hsum_le : ∑ i ∈ Finset.range (1 + j),
        ‖iteratedCovGrad (I := I) g r s (i + 2) S‖ ^ 2 ≤ Sj ^ 2 :=
      shift_sq_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b => norm_nonneg _) j 2 (by omega)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hSj_nn)
    rw [mul_pow, Real.sq_sqrt (hcc₂_nn j)]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_le (hcc₂_nn j))
  have htri : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (pointwiseTensorCurvRS (I := I) (M := M) g r s S)‖ ≤
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S)‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (covGrad (I := I) (M := M) g r s S))‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
          (iteratedCovGrad (I := I) g r s 2 S))‖ := by
    rw [hQ S, iteratedCovGrad_add, iteratedCovGrad_add]
    refine le_trans (norm_add_le _ _) ?_
    have h := norm_add_le
      (iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S))
      (iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (covGrad (I := I) (M := M) g r s S)))
    linarith
  have hcov1 : covGrad (I := I) (M := M) g r s S = iteratedCovGrad (I := I) g r s 1 S := rfl
  rw [hcov1] at htri
  refine le_trans htri ?_
  calc ‖iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S)‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (iteratedCovGrad (I := I) g r s 1 S))‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
          (iteratedCovGrad (I := I) g r s 2 S))‖
      ≤ Real.sqrt (cc₀ j) * Sj + Real.sqrt (cc₁ j) * Sj + Real.sqrt (cc₂ j) * Sj :=
        add_le_add (add_le_add h₀ h₁) h₂
    _ = (Real.sqrt (cc₀ j) + Real.sqrt (cc₁ j) + Real.sqrt (cc₂ j)) * Sj := by ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma covGrad_eq_iteratedCovGrad_one (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s X = iteratedCovGrad (I := I) g r s 1 X := rfl

private lemma shift_sum_le (u : ℕ → ℝ) (hu : ∀ b, 0 ≤ u b) (k m n : ℕ)
    (hkm : ∀ i < k, i + m < n) :
    ∑ b ∈ Finset.range k, u (b + m) ≤ ∑ b ∈ Finset.range n, u b := by
  have h1 : ∑ b ∈ Finset.range k, u (b + m) =
      ∑ b ∈ Finset.image (· + m) (Finset.range k), u b := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => hu b)
  intro b hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_range.mpr (hkm i (Finset.mem_range.mp hi))

private lemma curvature_commutator_jet_tower (g : SmoothRiemannianMetric I M) (r s : ℕ) (m : ℕ) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (j : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r (s + m) j
            (rawTensorConnLapSmooth (I := I) g r (s + m)
                (iteratedCovGrad (I := I) g r s m S) -
              iteratedCovGrad (I := I) g r s m
                (rawTensorConnLapSmooth (I := I) g r s S))‖ ≤
          K j * ∑ b ∈ Finset.range (m + j + 2), ‖iteratedCovGrad (I := I) g r s b S‖ := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_refl 0, fun j S => ?_⟩
    have hz : rawTensorConnLapSmooth (I := I) g r (s + 0)
          (iteratedCovGrad (I := I) g r s 0 S) -
        iteratedCovGrad (I := I) g r s 0 (rawTensorConnLapSmooth (I := I) g r s S) = 0 := by
      simp only [iteratedCovGrad_zero]
      exact sub_self _
    rw [hz, DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero_section, norm_zero, zero_mul]
  | succ m ih =>
    obtain ⟨Km, hKm_nn, hKm⟩ := ih
    obtain ⟨Kp, hKp_nn, hKp⟩ := pointwiseTensorCurvRS_jet_le (I := I) (M := M) g r (s + m)
    refine ⟨fun j => Kp j + Km (j + 1), fun j => add_nonneg (hKp_nn j) (hKm_nn (j + 1)),
      fun j S => ?_⟩
    set Y : SmoothCcTensor g r (s + m) := iteratedCovGrad (I := I) g r s m S with hY_def
    set Cm : SmoothCcTensor g r (s + m) :=
      rawTensorConnLapSmooth (I := I) g r (s + m) Y -
        iteratedCovGrad (I := I) g r s m (rawTensorConnLapSmooth (I := I) g r s S)
      with hCm_def
    have hid : rawTensorConnLapSmooth (I := I) g r (s + (m + 1))
          (iteratedCovGrad (I := I) g r s (m + 1) S) -
        iteratedCovGrad (I := I) g r s (m + 1) (rawTensorConnLapSmooth (I := I) g r s S) =
        pointwiseTensorCurvRS (I := I) (M := M) g r (s + m) Y +
          covGrad (I := I) (M := M) g r (s + m) Cm := by
      rw [iteratedCovGrad_succ, iteratedCovGrad_succ, hCm_def]
      rw [covGrad_sub (I := I) (M := M) g r (s + m)]
      change rawTensorConnLapSmooth (I := I) g r ((s + m) + 1)
          (covGrad (I := I) (M := M) g r (s + m) Y) -
          covGrad (I := I) (M := M) g r (s + m)
            (iteratedCovGrad (I := I) g r s m (rawTensorConnLapSmooth (I := I) g r s S)) =
        (rawTensorConnLapSmooth (I := I) g r ((s + m) + 1)
            (covGrad (I := I) (M := M) g r (s + m) Y) -
          covGrad (I := I) (M := M) g r (s + m)
            (rawTensorConnLapSmooth (I := I) g r (s + m) Y)) +
        (covGrad (I := I) (M := M) g r (s + m) (rawTensorConnLapSmooth (I := I) g r (s + m) Y) -
          covGrad (I := I) (M := M) g r (s + m)
            (iteratedCovGrad (I := I) g r s m (rawTensorConnLapSmooth (I := I) g r s S)))
      abel
    rw [hid, iteratedCovGrad_add]
    refine le_trans (norm_add_le _ _) ?_
    have hpiece1 : ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
        (pointwiseTensorCurvRS (I := I) (M := M) g r (s + m) Y)‖ ≤
        Kp j * ∑ b ∈ Finset.range ((m + 1) + j + 2),
          ‖iteratedCovGrad (I := I) g r s b S‖ := by
      refine le_trans (hKp j Y) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKp_nn j)
      have hcomp : ∀ b, ‖iteratedCovGrad (I := I) g r (s + m) b Y‖ =
          ‖iteratedCovGrad (I := I) g r s (m + b) S‖ := fun b =>
        norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g r s m b S
      calc ∑ b ∈ Finset.range (j + 3), ‖iteratedCovGrad (I := I) g r (s + m) b Y‖
          = ∑ b ∈ Finset.range (j + 3),
              ‖iteratedCovGrad (I := I) g r s (b + m) S‖ := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [hcomp b, show m + b = b + m from by omega]
        _ ≤ ∑ b ∈ Finset.range ((m + 1) + j + 2),
              ‖iteratedCovGrad (I := I) g r s b S‖ :=
            shift_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
              (fun b => norm_nonneg _) (j + 3) m ((m + 1) + j + 2) (fun i hi => by omega)
    have hpiece2 : ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
        (covGrad (I := I) (M := M) g r (s + m) Cm)‖ ≤
        Km (j + 1) * ∑ b ∈ Finset.range ((m + 1) + j + 2),
          ‖iteratedCovGrad (I := I) g r s b S‖ := by
      have hnc : ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
          (covGrad (I := I) (M := M) g r (s + m) Cm)‖ =
          ‖iteratedCovGrad (I := I) g r (s + m) (1 + j) Cm‖ := by
        rw [covGrad_eq_iteratedCovGrad_one (I := I) (M := M) g r (s + m) Cm]
        exact norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g r (s + m) 1 j Cm
      rw [hnc, show 1 + j = j + 1 from by omega]
      refine le_trans (hKm (j + 1) S) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKm_nn (j + 1))
      have hsub : Finset.range (m + (j + 1) + 2) ⊆ Finset.range ((m + 1) + j + 2) :=
        fun x hx => Finset.mem_range.mpr
          (by have := Finset.mem_range.mp hx; omega)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => norm_nonneg _)
    calc ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
          (pointwiseTensorCurvRS (I := I) (M := M) g r (s + m) Y)‖ +
        ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
          (covGrad (I := I) (M := M) g r (s + m) Cm)‖
        ≤ Kp j * ∑ b ∈ Finset.range ((m + 1) + j + 2),
              ‖iteratedCovGrad (I := I) g r s b S‖ +
            Km (j + 1) * ∑ b ∈ Finset.range ((m + 1) + j + 2),
              ‖iteratedCovGrad (I := I) g r s b S‖ := add_le_add hpiece1 hpiece2
      _ = (Kp j + Km (j + 1)) * ∑ b ∈ Finset.range ((m + 1) + j + 2),
            ‖iteratedCovGrad (I := I) g r s b S‖ := by ring

private lemma curvature_commutator_second_order_bound (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ S : SmoothCcTensor g r s,
      ‖rawTensorConnLapSmooth (I := I) g r s S‖ ≤
        ‖iteratedCovGrad (I := I) g r s 2 S‖ +
          c * (‖iteratedCovGrad (I := I) g r s 1 S‖ + ‖S‖) := by
  classical
  obtain ⟨Kp, hKp_nn, hKp⟩ := pointwiseTensorCurvRS_jet_le (I := I) (M := M) g r s
  refine ⟨Kp 0 + 1, by linarith [hKp_nn 0], fun S => ?_⟩
  have hW := weitzenbock_integrated_covGrad_l2_normSq_rs (I := I) (M := M) g r s S
  have hiteratedCovGrad2 : covGrad (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s S) =
      iteratedCovGrad (I := I) g r s 2 S := rfl
  have hiteratedCovGrad1 : covGrad (I := I) (M := M) g r s S = iteratedCovGrad (I := I) g r s 1 S := rfl
  have hptc : rawTensorConnLapSmooth (I := I) g r (s + 1) (covGrad (I := I) (M := M) g r s S) -
      covGrad (I := I) (M := M) g r s (rawTensorConnLapSmooth (I := I) g r s S) =
      pointwiseTensorCurvRS (I := I) (M := M) g r s S := rfl
  rw [hiteratedCovGrad2, hptc] at hW
  rw [show tensorL2Norm (I := I) (M := M) g r (s + 1 + 1)
      (iteratedCovGrad (I := I) g r s 2 S).toFun =
      ‖iteratedCovGrad (I := I) g r s 2 S‖ from (SmoothCcTensor.norm_def _).symm] at hW
  rw [show tensorL2Norm (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s S).toFun =
      ‖rawTensorConnLapSmooth (I := I) g r s S‖ from (SmoothCcTensor.norm_def _).symm] at hW
  have hCS : |tensorL2Inner (I := I) (M := M) g r (s + 1)
      (pointwiseTensorCurvRS (I := I) (M := M) g r s S).toFun
      (covGrad (I := I) (M := M) g r s S).toFun| ≤
      ‖pointwiseTensorCurvRS (I := I) (M := M) g r s S‖ *
        ‖covGrad (I := I) (M := M) g r s S‖ := by
    have h := DifferentialGeometry.Integral.L2.abs_tensorL2Inner_le (I := I) (M := M) g r (s + 1)
      (pointwiseTensorCurvRS (I := I) (M := M) g r s S).toFun
      (covGrad (I := I) (M := M) g r s S).toFun
      (SmoothCcTensor.memL2_toFun (I := I) (M := M)
        (pointwiseTensorCurvRS (I := I) (M := M) g r s S))
      (SmoothCcTensor.memL2_toFun (I := I) (M := M) (covGrad (I := I) (M := M) g r s S))
      (SmoothCcTensor.integrable_inner_cross (I := I) (M := M)
        (pointwiseTensorCurvRS (I := I) (M := M) g r s S)
        (covGrad (I := I) (M := M) g r s S))
    rw [show tensorL2Norm (I := I) (M := M) g r (s + 1)
        (pointwiseTensorCurvRS (I := I) (M := M) g r s S).toFun =
        ‖pointwiseTensorCurvRS (I := I) (M := M) g r s S‖ from
      (SmoothCcTensor.norm_def _).symm] at h
    rw [show tensorL2Norm (I := I) (M := M) g r (s + 1)
        (covGrad (I := I) (M := M) g r s S).toFun =
        ‖covGrad (I := I) (M := M) g r s S‖ from (SmoothCcTensor.norm_def _).symm] at h
    exact h
  have hptc_le : ‖pointwiseTensorCurvRS (I := I) (M := M) g r s S‖ ≤
      Kp 0 * (‖S‖ + ‖iteratedCovGrad (I := I) g r s 1 S‖ +
        ‖iteratedCovGrad (I := I) g r s 2 S‖) := by
    have h := hKp 0 S
    have h0 : ‖iteratedCovGrad (I := I) g r (s + 1) 0
        (pointwiseTensorCurvRS (I := I) (M := M) g r s S)‖ =
        ‖pointwiseTensorCurvRS (I := I) (M := M) g r s S‖ := by
      rw [iteratedCovGrad_zero]
    have hsum : ∑ b ∈ Finset.range (0 + 3), ‖iteratedCovGrad (I := I) g r s b S‖ =
        ‖S‖ + ‖iteratedCovGrad (I := I) g r s 1 S‖ +
          ‖iteratedCovGrad (I := I) g r s 2 S‖ := by
      rw [show (0 + 3 : ℕ) = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, iteratedCovGrad_zero]
    rw [h0, hsum] at h
    exact h
  set a0 : ℝ := ‖S‖ with ha0
  set a1 : ℝ := ‖iteratedCovGrad (I := I) g r s 1 S‖ with ha1
  set a2 : ℝ := ‖iteratedCovGrad (I := I) g r s 2 S‖ with ha2
  have ha0_nn : 0 ≤ a0 := norm_nonneg _
  have ha1_nn : 0 ≤ a1 := norm_nonneg _
  have ha2_nn : 0 ≤ a2 := norm_nonneg _
  have hgrad_eq : ‖covGrad (I := I) (M := M) g r s S‖ = a1 := by rw [hiteratedCovGrad1]
  have hsq : ‖rawTensorConnLapSmooth (I := I) g r s S‖ ^ 2 ≤
      a2 ^ 2 + Kp 0 * (a0 + a1 + a2) * a1 := by
    have h1 : ‖rawTensorConnLapSmooth (I := I) g r s S‖ ^ 2 =
        a2 ^ 2 + tensorL2Inner (I := I) (M := M) g r (s + 1)
          (pointwiseTensorCurvRS (I := I) (M := M) g r s S).toFun
          (covGrad (I := I) (M := M) g r s S).toFun := by linarith [hW]
    rw [h1]
    have h2 : tensorL2Inner (I := I) (M := M) g r (s + 1)
        (pointwiseTensorCurvRS (I := I) (M := M) g r s S).toFun
        (covGrad (I := I) (M := M) g r s S).toFun ≤
        Kp 0 * (a0 + a1 + a2) * a1 := by
      refine le_trans (le_abs_self _) (le_trans hCS ?_)
      rw [hgrad_eq]
      exact mul_le_mul_of_nonneg_right hptc_le (by rw [← hgrad_eq]; exact norm_nonneg _)
    linarith
  have hrhs_nn : 0 ≤ a2 + (Kp 0 + 1) * (a1 + a0) := by
    have := hKp_nn 0
    nlinarith
  refine le_of_sq_le_sq ?_ hrhs_nn
  have e1 : Kp 0 * a2 * a1 ≤ 2 * (Kp 0 + 1) * a2 * (a1 + a0) := by
    have hK_le : Kp 0 ≤ 2 * (Kp 0 + 1) := by linarith [hKp_nn 0]
    have ha1_le : a1 ≤ a1 + a0 := by linarith
    calc
      Kp 0 * a2 * a1 ≤ (2 * (Kp 0 + 1)) * a2 * a1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le ha2_nn) ha1_nn
      _ ≤ (2 * (Kp 0 + 1)) * a2 * (a1 + a0) :=
        mul_le_mul_of_nonneg_left ha1_le
          (mul_nonneg (by linarith [hKp_nn 0]) ha2_nn)
      _ = 2 * (Kp 0 + 1) * a2 * (a1 + a0) := by ring
  have e2 : Kp 0 * (a0 + a1) * a1 ≤ (Kp 0 + 1) ^ 2 * (a1 + a0) ^ 2 := by
    have hsum_nn : 0 ≤ a0 + a1 := add_nonneg ha0_nn ha1_nn
    have ha1_le : a1 ≤ a0 + a1 := by linarith
    have hK_le : Kp 0 ≤ (Kp 0 + 1) ^ 2 := by
      calc
        Kp 0 ≤ Kp 0 + 1 := by linarith
        _ = (Kp 0 + 1) * 1 := by ring
        _ ≤ (Kp 0 + 1) * (Kp 0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hKp_nn 0]) (by linarith [hKp_nn 0])
        _ = (Kp 0 + 1) ^ 2 := by ring
    calc
      Kp 0 * (a0 + a1) * a1 ≤ Kp 0 * (a0 + a1) * (a0 + a1) :=
        mul_le_mul_of_nonneg_left ha1_le (mul_nonneg (hKp_nn 0) hsum_nn)
      _ = Kp 0 * (a0 + a1) ^ 2 := by ring
      _ ≤ (Kp 0 + 1) ^ 2 * (a0 + a1) ^ 2 :=
        mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
      _ = (Kp 0 + 1) ^ 2 * (a1 + a0) ^ 2 := by ring
  have esplit : Kp 0 * (a0 + a1 + a2) * a1 =
      Kp 0 * (a0 + a1) * a1 + Kp 0 * a2 * a1 := by ring
  have expand : (a2 + (Kp 0 + 1) * (a1 + a0)) ^ 2 =
      a2 ^ 2 + 2 * (Kp 0 + 1) * a2 * (a1 + a0) + (Kp 0 + 1) ^ 2 * (a1 + a0) ^ 2 := by ring
  rw [expand]
  linarith [hsq, e1, e2, esplit]

lemma exists_iteratedCovGrad_rawTensorConnLapSmooth_window_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) :
    ∃ c : ℕ → ℝ, (∀ b, 0 ≤ c b) ∧
      ∀ (b : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖ ≤
          c b * ∑ b' ∈ Finset.range (b + 3), ‖iteratedCovGrad (I := I) g r s b' S‖ := by
  classical
  have hG2fam : ∀ b : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ Y : SmoothCcTensor g r (s + b),
      ‖rawTensorConnLapSmooth (I := I) g r (s + b) Y‖ ≤
        ‖iteratedCovGrad (I := I) g r (s + b) 2 Y‖ +
          c * (‖iteratedCovGrad (I := I) g r (s + b) 1 Y‖ + ‖Y‖) :=
    fun b => curvature_commutator_second_order_bound (I := I) (M := M) g r (s + b)
  choose cG hcG_nn hcG using hG2fam
  have hTfam : ∀ m : ℕ, ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (j : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r (s + m) j
            (rawTensorConnLapSmooth (I := I) g r (s + m)
                (iteratedCovGrad (I := I) g r s m S) -
              iteratedCovGrad (I := I) g r s m
                (rawTensorConnLapSmooth (I := I) g r s S))‖ ≤
          K j * ∑ b ∈ Finset.range (m + j + 2), ‖iteratedCovGrad (I := I) g r s b S‖ :=
    fun m => curvature_commutator_jet_tower (I := I) (M := M) g r s m
  choose KT hKT_nn hKT using hTfam
  refine ⟨fun b => 1 + 2 * cG b + KT b 0,
    fun b => by have := hcG_nn b; have := hKT_nn b 0; linarith, fun b S => ?_⟩
  set Sb : ℝ := ∑ b' ∈ Finset.range (b + 3), ‖iteratedCovGrad (I := I) g r s b' S‖
    with hSb_def
  have hSb_nn : 0 ≤ Sb := Finset.sum_nonneg (fun b' _ => norm_nonneg _)
  have hsingle : ∀ b' : ℕ, b' < b + 3 →
      ‖iteratedCovGrad (I := I) g r s b' S‖ ≤ Sb := by
    intro b' hb'
    exact Finset.single_le_sum (f := fun b'' => ‖iteratedCovGrad (I := I) g r s b'' S‖)
      (fun b'' _ => norm_nonneg _) (Finset.mem_range.mpr hb')
  have hdecomp : iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S) =
      rawTensorConnLapSmooth (I := I) g r (s + b) (iteratedCovGrad (I := I) g r s b S) -
        (rawTensorConnLapSmooth (I := I) g r (s + b) (iteratedCovGrad (I := I) g r s b S) -
          iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)) := by
    abel
  rw [hdecomp]
  refine le_trans (norm_sub_le _ _) ?_
  have hpiece1 : ‖rawTensorConnLapSmooth (I := I) g r (s + b)
      (iteratedCovGrad (I := I) g r s b S)‖ ≤ (1 + 2 * cG b) * Sb := by
    refine le_trans (hcG b (iteratedCovGrad (I := I) g r s b S)) ?_
    have h2 : ‖iteratedCovGrad (I := I) g r (s + b) 2 (iteratedCovGrad (I := I) g r s b S)‖ =
        ‖iteratedCovGrad (I := I) g r s (b + 2) S‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g r s b 2 S
    have h1 : ‖iteratedCovGrad (I := I) g r (s + b) 1 (iteratedCovGrad (I := I) g r s b S)‖ =
        ‖iteratedCovGrad (I := I) g r s (b + 1) S‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g r s b 1 S
    rw [h2, h1]
    have e2 : ‖iteratedCovGrad (I := I) g r s (b + 2) S‖ ≤ Sb := hsingle (b + 2) (by omega)
    have e1 : ‖iteratedCovGrad (I := I) g r s (b + 1) S‖ ≤ Sb := hsingle (b + 1) (by omega)
    have e0 : ‖iteratedCovGrad (I := I) g r s b S‖ ≤ Sb := hsingle b (by omega)
    nlinarith [hcG_nn b, hSb_nn]
  have hpiece2 : ‖rawTensorConnLapSmooth (I := I) g r (s + b)
      (iteratedCovGrad (I := I) g r s b S) -
        iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖ ≤
      KT b 0 * Sb := by
    have h := hKT b 0 S
    have h0 : ‖iteratedCovGrad (I := I) g r (s + b) 0
        (rawTensorConnLapSmooth (I := I) g r (s + b)
            (iteratedCovGrad (I := I) g r s b S) -
          iteratedCovGrad (I := I) g r s b
            (rawTensorConnLapSmooth (I := I) g r s S))‖ =
        ‖rawTensorConnLapSmooth (I := I) g r (s + b)
            (iteratedCovGrad (I := I) g r s b S) -
          iteratedCovGrad (I := I) g r s b
            (rawTensorConnLapSmooth (I := I) g r s S)‖ := by
      rw [iteratedCovGrad_zero]
    rw [h0] at h
    refine le_trans h ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKT_nn b 0)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b' _ _ => norm_nonneg _)
    exact fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  calc ‖rawTensorConnLapSmooth (I := I) g r (s + b)
        (iteratedCovGrad (I := I) g r s b S)‖ +
      ‖rawTensorConnLapSmooth (I := I) g r (s + b)
          (iteratedCovGrad (I := I) g r s b S) -
        iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖
      ≤ (1 + 2 * cG b) * Sb + KT b 0 * Sb := add_le_add hpiece1 hpiece2
    _ = (1 + 2 * cG b + KT b 0) * Sb := by ring

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma connLapIterate_one_expansion (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s 1 S =
      S - rawTensorConnLapSmooth (I := I) g r s S := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, oneMinusConnLapSmoothIter_succ,
    oneMinusConnLapSmoothIter_zero]
  rfl

omit [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] in
private lemma connLapIterate_succ_expansion (g : SmoothRiemannianMetric I M) (r s : ℕ) (q : ℕ)
    (S : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s (q + 1) S =
      oneMinusConnLapSmoothIter (I := I) g r s q S -
        oneMinusConnLapSmoothIter (I := I) g r s q
          (rawTensorConnLapSmooth (I := I) g r s S) := by
  rw [oneMinusConnLapSmoothIter_add (I := I) (M := M) g r s q 1 S,
    connLapIterate_one_expansion (I := I) (M := M) g r s S]
  exact oneMinusConnLapSmoothIter_sub (I := I) (M := M) g r s q S
    (rawTensorConnLapSmooth (I := I) g r s S)

omit [CompactSpace M] in
private lemma sum_rawTensorConnLap_jets_bound (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (cL : ℕ → ℝ) (hcL_nn : ∀ b, 0 ≤ cL b)
    (hcL : ∀ (b : ℕ) (S : SmoothCcTensor g r s),
      ‖iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖ ≤
        cL b * ∑ b' ∈ Finset.range (b + 3), ‖iteratedCovGrad (I := I) g r s b' S‖)
    (K : ℕ) (S : SmoothCcTensor g r s) :
    ∑ b ∈ Finset.range K,
        ‖iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖ ≤
      (∑ b ∈ Finset.range K, cL b) *
        ∑ b' ∈ Finset.range (K + 2), ‖iteratedCovGrad (I := I) g r s b' S‖ := by
  have hbig_nn : 0 ≤ ∑ b' ∈ Finset.range (K + 2), ‖iteratedCovGrad (I := I) g r s b' S‖ :=
    Finset.sum_nonneg (fun b' _ => norm_nonneg _)
  calc ∑ b ∈ Finset.range K,
      ‖iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖
      ≤ ∑ b ∈ Finset.range K, cL b *
          ∑ b' ∈ Finset.range (K + 2), ‖iteratedCovGrad (I := I) g r s b' S‖ := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        refine le_trans (hcL b S) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hcL_nn b)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b' _ _ => norm_nonneg _)
        have hbK := Finset.mem_range.mp hb
        exact fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    _ = (∑ b ∈ Finset.range K, cL b) *
          ∑ b' ∈ Finset.range (K + 2), ‖iteratedCovGrad (I := I) g r s b' S‖ := by
        rw [Finset.sum_mul]

lemma exists_iteratedCovGrad_connLapSmoothingIterate_window_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) :
    ∃ c : ℕ → ℕ → ℝ, (∀ γ q, 0 ≤ c γ q) ∧
      ∀ (γ q : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r s γ (oneMinusConnLapSmoothIter (I := I) g r s q S)‖ ≤
          c γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1), ‖iteratedCovGrad (I := I) g r s b S‖ := by
  classical
  obtain ⟨cL, hcL_nn, hcL⟩ := exists_iteratedCovGrad_rawTensorConnLapSmooth_window_le (I := I)
    (M := M) g r s
  have hmain : ∀ q : ℕ, ∃ c : ℕ → ℝ, (∀ γ, 0 ≤ c γ) ∧
      ∀ (γ : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r s γ (oneMinusConnLapSmoothIter (I := I) g r s q S)‖ ≤
          c γ * ∑ b ∈ Finset.range (γ + 2 * q + 1), ‖iteratedCovGrad (I := I) g r s b S‖ := by
    intro q
    induction q with
    | zero =>
      refine ⟨fun _ => 1, fun _ => zero_le_one, fun γ S => ?_⟩
      rw [oneMinusConnLapSmoothIter_zero, one_mul]
      exact Finset.single_le_sum
        (f := fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    | succ q ih =>
      obtain ⟨cq, hcq_nn, hcq⟩ := ih
      refine ⟨fun γ => cq γ * (1 + ∑ b ∈ Finset.range (γ + 2 * q + 1), cL b),
        fun γ => mul_nonneg (hcq_nn γ)
          (by have : 0 ≤ ∑ b ∈ Finset.range (γ + 2 * q + 1), cL b :=
                Finset.sum_nonneg (fun b _ => hcL_nn b)
              linarith),
        fun γ S => ?_⟩
      have hsplit := connLapIterate_succ_expansion (I := I) (M := M) g r s q S
      rw [hsplit, iteratedCovGrad_sub]
      refine le_trans (norm_sub_le _ _) ?_
      have hbig_nn : 0 ≤ ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
          ‖iteratedCovGrad (I := I) g r s b S‖ :=
        Finset.sum_nonneg (fun b _ => norm_nonneg _)
      have hmono : ∑ b ∈ Finset.range (γ + 2 * q + 1),
          ‖iteratedCovGrad (I := I) g r s b S‖ ≤
          ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
            ‖iteratedCovGrad (I := I) g r s b S‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun b _ _ => norm_nonneg _)
      have h1 : ‖iteratedCovGrad (I := I) g r s γ
          (oneMinusConnLapSmoothIter (I := I) g r s q S)‖ ≤
          cq γ * ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
            ‖iteratedCovGrad (I := I) g r s b S‖ :=
        le_trans (hcq γ S) (mul_le_mul_of_nonneg_left hmono (hcq_nn γ))
      have h2 : ‖iteratedCovGrad (I := I) g r s γ
          (oneMinusConnLapSmoothIter (I := I) g r s q
            (rawTensorConnLapSmooth (I := I) g r s S))‖ ≤
          (cq γ * ∑ b ∈ Finset.range (γ + 2 * q + 1), cL b) *
            ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
              ‖iteratedCovGrad (I := I) g r s b S‖ := by
        refine le_trans (hcq γ (rawTensorConnLapSmooth (I := I) g r s S)) ?_
        have hsum := sum_rawTensorConnLap_jets_bound (I := I) (M := M) g r s cL hcL_nn hcL
          (γ + 2 * q + 1) S
        have hK2 : γ + 2 * q + 1 + 2 = γ + 2 * (q + 1) + 1 := by omega
        rw [hK2] at hsum
        calc cq γ * ∑ b ∈ Finset.range (γ + 2 * q + 1),
            ‖iteratedCovGrad (I := I) g r s b
              (rawTensorConnLapSmooth (I := I) g r s S)‖
            ≤ cq γ * ((∑ b ∈ Finset.range (γ + 2 * q + 1), cL b) *
                ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
                  ‖iteratedCovGrad (I := I) g r s b S‖) :=
              mul_le_mul_of_nonneg_left hsum (hcq_nn γ)
          _ = (cq γ * ∑ b ∈ Finset.range (γ + 2 * q + 1), cL b) *
                ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
                  ‖iteratedCovGrad (I := I) g r s b S‖ := by ring
      calc ‖iteratedCovGrad (I := I) g r s γ
            (oneMinusConnLapSmoothIter (I := I) g r s q S)‖ +
          ‖iteratedCovGrad (I := I) g r s γ
            (oneMinusConnLapSmoothIter (I := I) g r s q
              (rawTensorConnLapSmooth (I := I) g r s S))‖
          ≤ cq γ * ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
                ‖iteratedCovGrad (I := I) g r s b S‖ +
              (cq γ * ∑ b ∈ Finset.range (γ + 2 * q + 1), cL b) *
                ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
                  ‖iteratedCovGrad (I := I) g r s b S‖ := add_le_add h1 h2
        _ = cq γ * (1 + ∑ b ∈ Finset.range (γ + 2 * q + 1), cL b) *
              ∑ b ∈ Finset.range (γ + 2 * (q + 1) + 1),
                ‖iteratedCovGrad (I := I) g r s b S‖ := by ring
  choose cfun hcfun_nn hcfun using hmain
  exact ⟨fun γ q => cfun q γ, fun γ q => hcfun_nn q γ, fun γ q S => hcfun q γ S⟩

private lemma rawTensorConnLap_jets_bound (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c : ℕ → ℝ, (∀ b, 0 ≤ c b) ∧
      ∀ (b : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖ ≤
          ‖iteratedCovGrad (I := I) g r s (b + 2) S‖ +
            c b * ∑ b' ∈ Finset.range (b + 2), ‖iteratedCovGrad (I := I) g r s b' S‖ := by
  classical
  have hG2fam : ∀ b : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ Y : SmoothCcTensor g r (s + b),
      ‖rawTensorConnLapSmooth (I := I) g r (s + b) Y‖ ≤
        ‖iteratedCovGrad (I := I) g r (s + b) 2 Y‖ +
          c * (‖iteratedCovGrad (I := I) g r (s + b) 1 Y‖ + ‖Y‖) :=
    fun b => curvature_commutator_second_order_bound (I := I) (M := M) g r (s + b)
  choose cG hcG_nn hcG using hG2fam
  have hTfam : ∀ m : ℕ, ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (j : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r (s + m) j
            (rawTensorConnLapSmooth (I := I) g r (s + m)
                (iteratedCovGrad (I := I) g r s m S) -
              iteratedCovGrad (I := I) g r s m
                (rawTensorConnLapSmooth (I := I) g r s S))‖ ≤
          K j * ∑ b ∈ Finset.range (m + j + 2), ‖iteratedCovGrad (I := I) g r s b S‖ :=
    fun m => curvature_commutator_jet_tower (I := I) (M := M) g r s m
  choose KT hKT_nn hKT using hTfam
  refine ⟨fun b => cG b + cG b + KT b 0,
    fun b => by have := hcG_nn b; have := hKT_nn b 0; linarith, fun b S => ?_⟩
  set Sb : ℝ := ∑ b' ∈ Finset.range (b + 2), ‖iteratedCovGrad (I := I) g r s b' S‖
    with hSb_def
  have hSb_nn : 0 ≤ Sb := Finset.sum_nonneg (fun b' _ => norm_nonneg _)
  have hsingle : ∀ b' : ℕ, b' < b + 2 →
      ‖iteratedCovGrad (I := I) g r s b' S‖ ≤ Sb := by
    intro b' hb'
    exact Finset.single_le_sum (f := fun b'' => ‖iteratedCovGrad (I := I) g r s b'' S‖)
      (fun b'' _ => norm_nonneg _) (Finset.mem_range.mpr hb')
  have hdecomp : iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S) =
      rawTensorConnLapSmooth (I := I) g r (s + b) (iteratedCovGrad (I := I) g r s b S) -
        (rawTensorConnLapSmooth (I := I) g r (s + b) (iteratedCovGrad (I := I) g r s b S) -
          iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)) := by
    abel
  rw [hdecomp]
  refine le_trans (norm_sub_le _ _) ?_
  have hpiece1 : ‖rawTensorConnLapSmooth (I := I) g r (s + b)
      (iteratedCovGrad (I := I) g r s b S)‖ ≤
      ‖iteratedCovGrad (I := I) g r s (b + 2) S‖ + (cG b + cG b) * Sb := by
    refine le_trans (hcG b (iteratedCovGrad (I := I) g r s b S)) ?_
    have h2 : ‖iteratedCovGrad (I := I) g r (s + b) 2 (iteratedCovGrad (I := I) g r s b S)‖ =
        ‖iteratedCovGrad (I := I) g r s (b + 2) S‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g r s b 2 S
    have h1 : ‖iteratedCovGrad (I := I) g r (s + b) 1 (iteratedCovGrad (I := I) g r s b S)‖ =
        ‖iteratedCovGrad (I := I) g r s (b + 1) S‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g r s b 1 S
    rw [h2, h1]
    have e1 : ‖iteratedCovGrad (I := I) g r s (b + 1) S‖ ≤ Sb := hsingle (b + 1) (by omega)
    have e0 : ‖iteratedCovGrad (I := I) g r s b S‖ ≤ Sb := hsingle b (by omega)
    nlinarith [hcG_nn b]
  have hpiece2 : ‖rawTensorConnLapSmooth (I := I) g r (s + b)
      (iteratedCovGrad (I := I) g r s b S) -
        iteratedCovGrad (I := I) g r s b (rawTensorConnLapSmooth (I := I) g r s S)‖ ≤
      KT b 0 * Sb := by
    have h := hKT b 0 S
    have h0 : ‖iteratedCovGrad (I := I) g r (s + b) 0
        (rawTensorConnLapSmooth (I := I) g r (s + b)
            (iteratedCovGrad (I := I) g r s b S) -
          iteratedCovGrad (I := I) g r s b
            (rawTensorConnLapSmooth (I := I) g r s S))‖ =
        ‖rawTensorConnLapSmooth (I := I) g r (s + b)
            (iteratedCovGrad (I := I) g r s b S) -
          iteratedCovGrad (I := I) g r s b
            (rawTensorConnLapSmooth (I := I) g r s S)‖ := by
      rw [iteratedCovGrad_zero]
    rw [h0] at h
    exact h
  linarith [hpiece1, hpiece2]

lemma DeTurckRemainderPrincipalTerm.connLapIterate_jet_bound (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ c : ℕ → ℝ, (∀ p, 0 ≤ c p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g r s),
        ‖oneMinusConnLapSmoothIter (I := I) g r s p S‖ ≤
          ‖iteratedCovGrad (I := I) g r s (2 * p) S‖ +
            c p * ∑ b ∈ Finset.range (2 * p), ‖iteratedCovGrad (I := I) g r s b S‖ ∧
        ‖covGrad (I := I) (M := M) g r s (oneMinusConnLapSmoothIter (I := I) g r s p S)‖ ≤
          ‖iteratedCovGrad (I := I) g r s (2 * p + 1) S‖ +
            c p * ∑ b ∈ Finset.range (2 * p + 1), ‖iteratedCovGrad (I := I) g r s b S‖ := by
  classical
  obtain ⟨cL, hcL_nn, hcL⟩ := exists_iteratedCovGrad_rawTensorConnLapSmooth_window_le (I := I)
    (M := M) g r s
  obtain ⟨cE, hcE_nn, hcE⟩ := rawTensorConnLap_jets_bound (I := I) (M := M) g r s
  have hmain : ∀ p : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ S : SmoothCcTensor g r s,
        ‖oneMinusConnLapSmoothIter (I := I) g r s p S‖ ≤
          ‖iteratedCovGrad (I := I) g r s (2 * p) S‖ +
            c * ∑ b ∈ Finset.range (2 * p), ‖iteratedCovGrad (I := I) g r s b S‖ ∧
        ‖covGrad (I := I) (M := M) g r s (oneMinusConnLapSmoothIter (I := I) g r s p S)‖ ≤
          ‖iteratedCovGrad (I := I) g r s (2 * p + 1) S‖ +
            c * ∑ b ∈ Finset.range (2 * p + 1), ‖iteratedCovGrad (I := I) g r s b S‖ := by
    intro p
    induction p with
    | zero =>
      refine ⟨0, le_refl 0, fun S => ⟨?_, ?_⟩⟩
      · rw [oneMinusConnLapSmoothIter_zero]
        simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        rw [iteratedCovGrad_zero]
      · rw [oneMinusConnLapSmoothIter_zero]
        change ‖covGrad (I := I) (M := M) g r s S‖ ≤
          ‖iteratedCovGrad (I := I) g r s 1 S‖ +
            0 * ∑ b ∈ Finset.range 1, ‖iteratedCovGrad (I := I) g r s b S‖
        rw [covGrad_eq_iteratedCovGrad_one (I := I) (M := M) g r s S]
        simp
    | succ p ih =>
      obtain ⟨cp, hcp_nn, hcp⟩ := ih
      set CL : ℝ := ∑ b ∈ Finset.range (2 * p + 1), cL b with hCL_def
      have hCL_nn : 0 ≤ CL := Finset.sum_nonneg (fun b _ => hcL_nn b)
      refine ⟨1 + cE (2 * p) + cE (2 * p + 1) + cp * (2 + CL),
        by nlinarith [hcE_nn (2 * p), hcE_nn (2 * p + 1)], fun S => ?_⟩
      set ΔS : SmoothCcTensor g r s := rawTensorConnLapSmooth (I := I) g r s S with hΔS_def
      have hsplit := connLapIterate_succ_expansion (I := I) (M := M) g r s p S
      constructor
      · set Big : ℝ := ∑ b ∈ Finset.range (2 * (p + 1)),
          ‖iteratedCovGrad (I := I) g r s b S‖ with hBig_def
        have hBig_nn : 0 ≤ Big := Finset.sum_nonneg (fun b _ => norm_nonneg _)
        have hsingleB : ∀ b' : ℕ, b' < 2 * (p + 1) →
            ‖iteratedCovGrad (I := I) g r s b' S‖ ≤ Big := fun b' hb' =>
          Finset.single_le_sum (f := fun b'' => ‖iteratedCovGrad (I := I) g r s b'' S‖)
            (fun b'' _ => norm_nonneg _) (Finset.mem_range.mpr hb')
        have hmonoB : ∑ b ∈ Finset.range (2 * p),
            ‖iteratedCovGrad (I := I) g r s b S‖ ≤ Big :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun b _ _ => norm_nonneg _)
        rw [hsplit]
        refine le_trans (norm_sub_le _ _) ?_
        have h1 := (hcp S).1
        have h2 := (hcp ΔS).1
        have htop : ‖iteratedCovGrad (I := I) g r s (2 * p) ΔS‖ ≤
            ‖iteratedCovGrad (I := I) g r s (2 * (p + 1)) S‖ + cE (2 * p) * Big := by
          have h := hcE (2 * p) S
          rw [show 2 * p + 2 = 2 * (p + 1) from by omega, ← hBig_def] at h
          exact h
        have hlow : ∑ b ∈ Finset.range (2 * p),
            ‖iteratedCovGrad (I := I) g r s b ΔS‖ ≤ CL * Big := by
          have h := sum_rawTensorConnLap_jets_bound (I := I) (M := M) g r s cL hcL_nn hcL (2 * p) S
          have hle1 : ∑ b ∈ Finset.range (2 * p), cL b ≤ CL := by
            rw [hCL_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
              (fun b _ _ => hcL_nn b)
          rw [show 2 * p + 2 = 2 * (p + 1) from by omega, ← hBig_def] at h
          refine le_trans h (mul_le_mul_of_nonneg_right hle1 hBig_nn)
        have htop_prev : ‖iteratedCovGrad (I := I) g r s (2 * p) S‖ ≤ Big :=
          hsingleB (2 * p) (by omega)
        calc ‖oneMinusConnLapSmoothIter (I := I) g r s p S‖ +
            ‖oneMinusConnLapSmoothIter (I := I) g r s p ΔS‖
            ≤ (‖iteratedCovGrad (I := I) g r s (2 * p) S‖ +
                cp * ∑ b ∈ Finset.range (2 * p), ‖iteratedCovGrad (I := I) g r s b S‖) +
              (‖iteratedCovGrad (I := I) g r s (2 * p) ΔS‖ +
                cp * ∑ b ∈ Finset.range (2 * p),
                  ‖iteratedCovGrad (I := I) g r s b ΔS‖) := add_le_add h1 h2
          _ ≤ ‖iteratedCovGrad (I := I) g r s (2 * (p + 1)) S‖ +
              (1 + cE (2 * p) + cE (2 * p + 1) + cp * (2 + CL)) * Big := by
            have e1 : cp * ∑ b ∈ Finset.range (2 * p),
                ‖iteratedCovGrad (I := I) g r s b S‖ ≤ cp * Big :=
              mul_le_mul_of_nonneg_left hmonoB hcp_nn
            have e2 : cp * ∑ b ∈ Finset.range (2 * p),
                ‖iteratedCovGrad (I := I) g r s b ΔS‖ ≤ cp * (CL * Big) :=
              mul_le_mul_of_nonneg_left hlow hcp_nn
            nlinarith only [e1, e2, hcE_nn (2 * p + 1), hcp_nn, hCL_nn, hBig_nn,
              htop, htop_prev]
      · set Big : ℝ := ∑ b ∈ Finset.range (2 * (p + 1) + 1),
          ‖iteratedCovGrad (I := I) g r s b S‖ with hBig_def
        have hBig_nn : 0 ≤ Big := Finset.sum_nonneg (fun b _ => norm_nonneg _)
        have hsingleB : ∀ b' : ℕ, b' < 2 * (p + 1) + 1 →
            ‖iteratedCovGrad (I := I) g r s b' S‖ ≤ Big := fun b' hb' =>
          Finset.single_le_sum (f := fun b'' => ‖iteratedCovGrad (I := I) g r s b'' S‖)
            (fun b'' _ => norm_nonneg _) (Finset.mem_range.mpr hb')
        have hmonoB : ∑ b ∈ Finset.range (2 * p + 1),
            ‖iteratedCovGrad (I := I) g r s b S‖ ≤ Big :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun b _ _ => norm_nonneg _)
        rw [hsplit, covGrad_sub]
        refine le_trans (norm_sub_le _ _) ?_
        have h1 := (hcp S).2
        have h2 := (hcp ΔS).2
        have htop : ‖iteratedCovGrad (I := I) g r s (2 * p + 1) ΔS‖ ≤
            ‖iteratedCovGrad (I := I) g r s (2 * (p + 1) + 1) S‖ +
              cE (2 * p + 1) * Big := by
          have h := hcE (2 * p + 1) S
          rw [show 2 * p + 1 + 2 = 2 * (p + 1) + 1 from by omega, ← hBig_def] at h
          exact h
        have hlow : ∑ b ∈ Finset.range (2 * p + 1),
            ‖iteratedCovGrad (I := I) g r s b ΔS‖ ≤ CL * Big := by
          have h := sum_rawTensorConnLap_jets_bound (I := I) (M := M) g r s cL hcL_nn hcL (2 * p + 1) S
          rw [show 2 * p + 1 + 2 = 2 * (p + 1) + 1 from by omega, ← hBig_def,
            ← hCL_def] at h
          exact h
        have htop_prev : ‖iteratedCovGrad (I := I) g r s (2 * p + 1) S‖ ≤ Big :=
          hsingleB (2 * p + 1) (by omega)
        calc ‖covGrad (I := I) (M := M) g r s (oneMinusConnLapSmoothIter (I := I) g r s p S)‖ +
            ‖covGrad (I := I) (M := M) g r s (oneMinusConnLapSmoothIter (I := I) g r s p ΔS)‖
            ≤ (‖iteratedCovGrad (I := I) g r s (2 * p + 1) S‖ +
                cp * ∑ b ∈ Finset.range (2 * p + 1), ‖iteratedCovGrad (I := I) g r s b S‖) +
              (‖iteratedCovGrad (I := I) g r s (2 * p + 1) ΔS‖ +
                cp * ∑ b ∈ Finset.range (2 * p + 1),
                  ‖iteratedCovGrad (I := I) g r s b ΔS‖) := add_le_add h1 h2
          _ ≤ ‖iteratedCovGrad (I := I) g r s (2 * (p + 1) + 1) S‖ +
              (1 + cE (2 * p) + cE (2 * p + 1) + cp * (2 + CL)) * Big := by
            have e1 : cp * ∑ b ∈ Finset.range (2 * p + 1),
                ‖iteratedCovGrad (I := I) g r s b S‖ ≤ cp * Big :=
              mul_le_mul_of_nonneg_left hmonoB hcp_nn
            have e2 : cp * ∑ b ∈ Finset.range (2 * p + 1),
                ‖iteratedCovGrad (I := I) g r s b ΔS‖ ≤ cp * (CL * Big) :=
              mul_le_mul_of_nonneg_left hlow hcp_nn
            nlinarith only [e1, e2, hcE_nn (2 * p), hcp_nn, hCL_nn, hBig_nn,
              htop, htop_prev]
  choose cfun hcfun_nn hcfun using hmain
  exact ⟨cfun, hcfun_nn, fun p S => hcfun p S⟩

end BalLadder

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CurvatureCommutatorJetTower.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CoefficientFieldSobolevEnvelope.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section BalLadder

variable (g₀ : SmoothRiemannianMetric I M)

private lemma smoothCcToTensorHs_norm_mono_local (g₀ : SmoothRiemannianMetric I M)
    {σ τ : ℝ} (hστ : σ ≤ τ) (w : SmoothCcTensor g₀ 0 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ σ w‖ ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ τ w‖ := by
  have hbσ : smoothCcToTensorHs (I := I) (M := M) g₀ σ w =
      ccSpectralEmbed (I := I) (M := M) g₀ σ w := TensorHs.ext (funext fun i => rfl)
  have hbτ : smoothCcToTensorHs (I := I) (M := M) g₀ τ w =
      ccSpectralEmbed (I := I) (M := M) g₀ τ w := TensorHs.ext (funext fun i => rfl)
  rw [hbσ, hbτ]
  exact ccSpectralEmbed_norm_mono (I := I) (M := M) g₀ hστ w

lemma exists_iteratedCovGrad_succ_le_tensorHs_add_mul_tensorHs (g₀ : SmoothRiemannianMetric I M)
    (n : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ u : SmoothCcTensor g₀ 0 2,
      ‖iteratedCovGrad (I := I) g₀ 0 2 (n + 1) u‖ ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((n : ℝ) + 1) u‖ +
          Cg * ‖smoothCcToTensorHs (I := I) (M := M) g₀ (n : ℝ) u‖ := by
  obtain ⟨Cgap, hCgap_nn, hgap⟩ :=
    exists_iteratedCovGrad_l2NormSq_le_smoothCcToTensorHs_succ_add_lower
      (I := I) (M := M) g₀ n
  refine ⟨Real.sqrt Cgap, Real.sqrt_nonneg _, fun u => ?_⟩
  have h := hgap u
  rw [SmoothCcTensor.norm_toL2] at h
  set A : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((n : ℝ) + 1) u‖ with hA_def
  set B : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ (n : ℝ) u‖ with hB_def
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hB_nn : 0 ≤ B := norm_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs : Real.sqrt Cgap ^ 2 = Cgap := Real.sq_sqrt hCgap_nn
  nlinarith [h, mul_nonneg (mul_nonneg hA_nn (Real.sqrt_nonneg Cgap)) hB_nn]

private lemma smoothCcToTensorHs_norm_logConvex (g₀ : SmoothRiemannianMetric I M)
    (T₀ : SmoothCcTensor g₀ 0 2) (k : ℕ) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((k + 1 : ℕ) : ℝ) T₀‖ ^ 2 ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((k + 2 : ℕ) : ℝ) T₀‖ *
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((k : ℕ) : ℝ) T₀‖ := by
  have hv := DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.tensorHsInclusion_norm_sq_le
    (I := I) (M := M) (g := g₀) (r := 0) (s := 2) (a := (k : ℝ))
    (smoothCcToTensorHs (I := I) (M := M) g₀ ((k : ℝ) + 2) T₀)
  rw [tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀
        (show (k : ℝ) + 1 ≤ (k : ℝ) + 2 by linarith) T₀,
      tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀
        (show (k : ℝ) ≤ (k : ℝ) + 2 by linarith) T₀] at hv
  rw [smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g₀
        (show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring) T₀,
      smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g₀
        (show ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring) T₀]
  exact hv

private lemma logConvex_extreme_product_le {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hlc : ∀ k, f (k + 1) ^ 2 ≤ f (k + 2) * f k)
    (hmono : ∀ {k k' : ℕ}, k ≤ k' → f k ≤ f k')
    {B : ℝ} {m₀ : ℕ} (hB : ∀ k, k ≤ m₀ → f k ≤ B)
    {α β γ : ℕ} (hαγ : α ≤ γ) (hβγ : β ≤ γ) (hsum : α + β ≤ m₀ + γ) :
    f α * f β ≤ B * f γ := by
  have hkey : ∀ σ₁ σ₂ : ℕ, σ₁ ≤ σ₂ → σ₁ ≤ γ → σ₂ ≤ γ → σ₁ + σ₂ ≤ m₀ + γ →
      f σ₁ * f σ₂ ≤ B * f γ := by
    intro σ₁ σ₂ hle h1γ h2γ hs
    by_cases hge : γ ≤ σ₁ + σ₂
    · have hex := DifferentialGeometry.Analysis.Convex.logConvex_extreme_pair
        hf_nn hlc (σ₁ := σ₁) (σ₂ := σ₂) (τ₁ := σ₁ + σ₂ - γ) (τ₂ := γ)
        (by omega) hle (by omega)
      have hlowB : f (σ₁ + σ₂ - γ) ≤ B := hB _ (by omega)
      exact le_trans hex (mul_le_mul_of_nonneg_right hlowB (hf_nn γ))
    · have hex := DifferentialGeometry.Analysis.Convex.logConvex_extreme_pair
        hf_nn hlc (σ₁ := σ₁) (σ₂ := σ₂) (τ₁ := 0) (τ₂ := σ₁ + σ₂)
        (Nat.zero_le _) hle (by omega)
      have hf0B : f 0 ≤ B := hB 0 (Nat.zero_le _)
      have hαβγ : f (σ₁ + σ₂) ≤ f γ := hmono (by omega)
      exact le_trans hex (mul_le_mul hf0B hαβγ (hf_nn _) (le_trans (hf_nn 0) hf0B))
  rcases le_total α β with hab | hab
  · exact hkey α β hab hαγ hβγ hsum
  · rw [mul_comm]; exact hkey β α hab hβγ hαγ (by omega)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sqrt_norm_covGrad_sum_le (g₀ : SmoothRiemannianMetric I M) (n : ℕ)
    (F : ℕ → SmoothCcTensor g₀ 0 2) :
    Real.sqrt (‖∑ i ∈ Finset.range n, F i‖ ^ 2 +
        ‖covGrad (I := I) (M := M) g₀ 0 2 (∑ i ∈ Finset.range n, F i)‖ ^ 2) ≤
      ∑ i ∈ Finset.range n,
        Real.sqrt (‖F i‖ ^ 2 + ‖covGrad (I := I) (M := M) g₀ 0 2 (F i)‖ ^ 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hcg0 : covGrad (I := I) (M := M) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2) = 0 := by
      have h := covGrad_sub (I := I) (M := M) g₀ 0 2
        (0 : SmoothCcTensor g₀ 0 2) (0 : SmoothCcTensor g₀ 0 2)
      rw [sub_self, sub_self] at h
      exact h
    rw [hcg0, norm_zero]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcg : covGrad (I := I) (M := M) g₀ 0 2 ((∑ i ∈ Finset.range n, F i) + F n) =
        covGrad (I := I) (M := M) g₀ 0 2 (∑ i ∈ Finset.range n, F i) +
          covGrad (I := I) (M := M) g₀ 0 2 (F n) :=
      covGrad_add (I := I) (M := M) g₀ 0 2 _ _
    have hm : Real.sqrt (‖(∑ i ∈ Finset.range n, F i) + F n‖ ^ 2 +
        ‖covGrad (I := I) (M := M) g₀ 0 2 ((∑ i ∈ Finset.range n, F i) + F n)‖ ^ 2) ≤
        Real.sqrt ((‖∑ i ∈ Finset.range n, F i‖ + ‖F n‖) ^ 2 +
          (‖covGrad (I := I) (M := M) g₀ 0 2 (∑ i ∈ Finset.range n, F i)‖ +
            ‖covGrad (I := I) (M := M) g₀ 0 2 (F n)‖) ^ 2) := by
      rw [hcg]
      exact DifferentialGeometry.Analysis.sqrt_sq_add_sq_mono (norm_nonneg _) (norm_nonneg _)
        (norm_add_le _ _) (norm_add_le _ _)
    have hp2 := DifferentialGeometry.Analysis.sqrt_pair_add_le ‖∑ i ∈ Finset.range n, F i‖ ‖F n‖
      ‖covGrad (I := I) (M := M) g₀ 0 2 (∑ i ∈ Finset.range n, F i)‖
      ‖covGrad (I := I) (M := M) g₀ 0 2 (F n)‖
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    refine le_trans hm (le_trans hp2 ?_)
    exact add_le_add ih (le_refl _)

lemma tensorHs_norm_mul_le_ball_mul_tensorHs (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀)
    (T₀ : SmoothCcTensor g₀ 0 2)
    (hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀)
    {u v γ : ℕ} (hv : v ≤ γ) (hsum : u + v ≤ (a + 2) + γ) (hu : u ≤ γ ∨ u ≤ a + 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((u : ℕ) : ℝ) T₀‖ *
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((v : ℕ) : ℝ) T₀‖ ≤
    R₀ * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((γ : ℕ) : ℝ) T₀‖ := by
  set f : ℕ → ℝ := fun k => ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((k : ℕ) : ℝ) T₀‖
    with hf_def
  have hf_nn : ∀ k, 0 ≤ f k := fun k => norm_nonneg _
  have hf_mono : ∀ {k k' : ℕ}, k ≤ k' → f k ≤ f k' := by
    intro k k' hk
    exact smoothCcToTensorHs_norm_mono_local (I := I) (M := M) g₀ (by exact_mod_cast hk) T₀
  have hf_lc : ∀ k, f (k + 1) ^ 2 ≤ f (k + 2) * f k := fun k =>
    smoothCcToTensorHs_norm_logConvex (I := I) (M := M) g₀ T₀ k
  have hf_ball : ∀ k, k ≤ a + 2 → f k ≤ R₀ := by
    intro k hk
    have h1 : f k ≤ f (a + 2) := hf_mono hk
    have h2 : f (a + 2) = ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ :=
      smoothCcToTensorHs_norm_order_congr (I := I) (M := M) g₀ (by push_cast; ring) T₀
    rw [h2] at h1
    exact le_trans h1 hball
  rcases hu with huγ | hua
  · exact logConvex_extreme_product_le hf_nn hf_lc (fun {k k'} h => hf_mono h) hf_ball
      huγ hv hsum
  · have h1 : f u ≤ R₀ := hf_ball u hua
    have h2 : f v ≤ f γ := hf_mono hv
    calc f u * f v ≤ R₀ * f v := mul_le_mul_of_nonneg_right h1 (hf_nn v)
      _ ≤ R₀ * f γ := mul_le_mul_of_nonneg_left h2 hR₀

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma iteratedCovGrad_le_of_sq_envelope_bound (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) (εa : ℝ) (hεa_nn : 0 ≤ εa)
    (C₀ : SmoothCcTensor g₀ 2 2) (T₀ : SmoothCcTensor g₀ 0 2)
    (henv : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2 ≤
        Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) +
          εa ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ ^ 2)
    (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ≤
      Real.sqrt (Kc i) * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) +
        εa * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ := by
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ :=
    Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (Kc i) * (1 + ∑ j ∈ Finset.range (i + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) +
      εa * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ := by
    have := Real.sqrt_nonneg (Kc i)
    have := norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀)
    nlinarith
  refine le_of_sq_le_sq ?_ hrhs_nn
  have hsq_sum : ∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2 ≤
      (∑ j ∈ Finset.range (i + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖) ^ 2 :=
    DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun j => norm_nonneg _)
  have hKsq : Real.sqrt (Kc i) ^ 2 = Kc i := Real.sq_sqrt (hKc_nn i)
  have h := henv i
  nlinarith [h, hsq_sum, hKc_nn i, hS_nn, Real.sqrt_nonneg (Kc i), hεa_nn,
    norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Kc i)) hS_nn)
      (mul_nonneg hεa_nn (norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀))),
    mul_nonneg (Real.sqrt_nonneg (Kc i))
      (mul_nonneg hεa_nn (norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀)))]

lemma exists_iteratedCovGrad_le_const_mul_tensorHs (g₀ : SmoothRiemannianMetric I M) :
    ∃ CJ : ℕ → ℝ, (∀ j, 0 ≤ CJ j) ∧
      ∀ (j : ℕ) (T : SmoothCcTensor g₀ 0 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
          CJ j * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) T‖ := by
  classical
  have hfam := fun n => exists_iteratedCovGrad_sum_le_smoothCcToTensorHs
    (I := I) (M := M) g₀ n
  choose CJ hCJ using hfam
  refine ⟨CJ, fun j => (hCJ j).1, fun j T => ?_⟩
  refine le_trans ?_ ((hCJ j).2 T)
  exact Finset.single_le_sum
    (f := fun b => ‖iteratedCovGrad (I := I) g₀ 0 2 b T‖)
    (fun b _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
lemma tensorL2NormSq_le_of_pointwise_fiberNormSq_le_two_sum (g : SmoothRiemannianMetric I M)
    {rz sz : ℕ} (Z : SmoothCcTensor g rz sz)
    (n1 n2 : ℕ) (c1 c2 : ℕ → ℝ)
    (rw1 sw1 : ℕ → ℕ) (F1 : (i : ℕ) → SmoothCcTensor g (rw1 i) (sw1 i))
    (rw2 sw2 : ℕ → ℕ) (F2 : (i : ℕ) → SmoothCcTensor g (rw2 i) (sw2 i))
    (hpt : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g rz sz x (Z.toSection x) ≤
      (∑ i ∈ Finset.range n1,
        c1 i * riemannianFiberNormSq (I := I) (M := M) g (rw1 i) (sw1 i) x
          ((F1 i).toSection x)) +
      ∑ i ∈ Finset.range n2,
        c2 i * riemannianFiberNormSq (I := I) (M := M) g (rw2 i) (sw2 i) x
          ((F2 i).toSection x)) :
    ‖Z‖ ^ 2 ≤ (∑ i ∈ Finset.range n1, c1 i * ‖F1 i‖ ^ 2) +
      ∑ i ∈ Finset.range n2, c2 i * ‖F2 i‖ ^ 2 := by
  have hint1 : ∀ i ∈ Finset.range n1, MeasureTheory.Integrable
      (fun x => c1 i * riemannianFiberNormSq (I := I) (M := M) g (rw1 i) (sw1 i) x
        ((F1 i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun i _ => (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g
      (rw1 i) (sw1 i) (F1 i)).const_mul _
  have hint2 : ∀ i ∈ Finset.range n2, MeasureTheory.Integrable
      (fun x => c2 i * riemannianFiberNormSq (I := I) (M := M) g (rw2 i) (sw2 i) x
        ((F2 i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun i _ => (integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g
      (rw2 i) (sw2 i) (F2 i)).const_mul _
  have hint : MeasureTheory.Integrable
      (fun x =>
        (∑ i ∈ Finset.range n1,
          c1 i * riemannianFiberNormSq (I := I) (M := M) g (rw1 i) (sw1 i) x
            ((F1 i).toSection x)) +
        ∑ i ∈ Finset.range n2,
          c2 i * riemannianFiberNormSq (I := I) (M := M) g (rw2 i) (sw2 i) x
            ((F2 i).toSection x))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) :=
    ((MeasureTheory.integrable_finsetSum _ hint1).add
      (MeasureTheory.integrable_finsetSum _ hint2))
  have h1 := normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g rz sz
    Z _ hint hpt
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ hint1)
    (MeasureTheory.integrable_finsetSum _ hint2),
    MeasureTheory.integral_finsetSum _ hint1,
    MeasureTheory.integral_finsetSum _ hint2] at h1
  refine le_trans h1 (le_of_eq ?_)
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul, SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g
        (rw1 i) (sw1 i)]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul, SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g
        (rw2 i) (sw2 i)]

lemma smoothCcToTensorHs_norm_mono_of_le (g₀ : SmoothRiemannianMetric I M)
    (T₀ : SmoothCcTensor g₀ 0 2)
    {j k : ℕ} (hjk : j ≤ k) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ) T₀‖ ≤
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((k : ℕ) : ℝ) T₀‖ :=
  smoothCcToTensorHs_norm_mono_local (I := I) (M := M) g₀ (by exact_mod_cast hjk) T₀

lemma exists_iteratedCovGrad_oneMinusConnLapSmoothIter_le_mul_tensorHs
    (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) (εa : ℝ) (hεa_nn : 0 ≤ εa) :
    ∃ CC : ℕ → ℕ → ℝ, (∀ γ q, 0 ≤ CC γ q) ∧
      ∀ (C₀ : SmoothCcTensor g₀ 2 2) (T₀ : SmoothCcTensor g₀ 0 2),
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) +
              εa ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ ^ 2) →
        ∀ (γ q : ℕ),
          ‖iteratedCovGrad (I := I) g₀ 2 2 γ
              (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)‖ ≤
            CC γ q * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀
              ((γ + 2 * q + 2 : ℕ) : ℝ) T₀‖) := by
  classical
  obtain ⟨cit, hcit_nn, hcit⟩ := exists_iteratedCovGrad_connLapSmoothingIterate_window_le (I := I)
    (M := M) g₀ 2 2
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_iteratedCovGrad_le_const_mul_tensorHs (I := I) (M := M) g₀
  refine ⟨fun γ q => cit γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1),
      (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2)),
    fun γ q => mul_nonneg (hcit_nn γ q) (Finset.sum_nonneg (fun b _ => by
      have h1 : 0 ≤ ∑ j ∈ Finset.range (b + 2), CJ j :=
        Finset.sum_nonneg (fun j _ => hCJ_nn j)
      have h2 := Real.sqrt_nonneg (Kc b)
      have h3 := hCJ_nn (b + 2)
      nlinarith)), ?_⟩
  intro C₀ T₀ henv γ q
  set fT : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((γ + 2 * q + 2 : ℕ) : ℝ) T₀‖
    with hfdef
  have hf_nn : 0 ≤ fT := norm_nonneg _
  refine le_trans (hcit γ q C₀) ?_
  have hterm : ∀ b ∈ Finset.range (γ + 2 * q + 1),
      ‖iteratedCovGrad (I := I) g₀ 2 2 b C₀‖ ≤
        (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2)) *
          (1 + fT) := by
    intro b hb
    have hbmem := Finset.mem_range.mp hb
    refine le_trans (iteratedCovGrad_le_of_sq_envelope_bound (I := I) (M := M) g₀ Kc hKc_nn εa
      hεa_nn C₀ T₀ henv b) ?_
    have hjets : ∀ j ∈ Finset.range (b + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ≤ CJ j * fT := by
      intro j hj
      have hjb := Finset.mem_range.mp hj
      refine le_trans (hCJ j T₀) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCJ_nn j)
      exact smoothCcToTensorHs_norm_mono_of_le (I := I) (M := M) g₀ T₀ (by omega)
    have hsum : ∑ j ∈ Finset.range (b + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ≤
        (∑ j ∈ Finset.range (b + 2), CJ j) * fT := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hjets
    have htop : ‖iteratedCovGrad (I := I) g₀ 0 2 (b + 2) T₀‖ ≤ CJ (b + 2) * fT := by
      refine le_trans (hCJ (b + 2) T₀) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCJ_nn (b + 2))
      exact smoothCcToTensorHs_norm_mono_of_le (I := I) (M := M) g₀ T₀ (by omega)
    have hCJsum_nn : 0 ≤ ∑ j ∈ Finset.range (b + 2), CJ j :=
      Finset.sum_nonneg (fun j _ => hCJ_nn j)
    nlinarith [Real.sqrt_nonneg (Kc b), hεa_nn, hCJ_nn (b + 2), hf_nn, hsum, htop,
      mul_nonneg (Real.sqrt_nonneg (Kc b)) hCJsum_nn,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Kc b)) hCJsum_nn) hf_nn]
  calc cit γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1),
      ‖iteratedCovGrad (I := I) g₀ 2 2 b C₀‖
      ≤ cit γ q * ∑ b ∈ Finset.range (γ + 2 * q + 1),
          (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2)) *
            (1 + fT) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (hcit_nn γ q)
    _ = cit γ q * (∑ b ∈ Finset.range (γ + 2 * q + 1),
          (Real.sqrt (Kc b) * (1 + ∑ j ∈ Finset.range (b + 2), CJ j) + εa * CJ (b + 2))) *
            (1 + fT) := by
        rw [← Finset.sum_mul]
        ring

lemma riemannianFiberNormSq_iteratedCovGrad_oneMinusConnLapSmoothIter_le_sq_tensorHs
    (g₀ : SmoothRiemannianMetric I M)
    (Kc : ℕ → ℝ) (hKc_nn : ∀ i, 0 ≤ Kc i) (εa : ℝ) (hεa_nn : 0 ≤ εa) :
    ∃ CCS : ℕ → ℕ → ℝ, (∀ γ q, 0 ≤ CCS γ q) ∧
      ∀ (C₀ : SmoothCcTensor g₀ 2 2) (T₀ : SmoothCcTensor g₀ 0 2),
        (∀ i : ℕ,
          ‖iteratedCovGrad (I := I) g₀ 2 2 i C₀‖ ^ 2 ≤
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖iteratedCovGrad (I := I) g₀ 0 2 j T₀‖ ^ 2) +
              εa ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T₀‖ ^ 2) →
        ∀ (γ q : ℕ) (x : M),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + γ) x
              ((iteratedCovGrad (I := I) g₀ 2 2 γ
                (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)).toSection x) ≤
            (CCS γ q * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g₀
              ((γ + (Module.finrank ℝ E / 2 + 2) + 2 * q + 1 : ℕ) : ℝ) T₀‖)) ^ 2 := by
  classical
  obtain ⟨CC, hCC_nn, hCC⟩ := exists_iteratedCovGrad_oneMinusConnLapSmoothIter_le_mul_tensorHs
    (I := I) (M := M) g₀ Kc hKc_nn εa hεa_nn
  have hfam := fun γ : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 2 (2 + γ)
  choose Csh hCsh_nn hCsh using hfam
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  refine ⟨fun γ q => Csh γ * ∑ t ∈ Finset.range w, CC (γ + t) q,
    fun γ q => mul_nonneg (hCsh_nn γ) (Finset.sum_nonneg (fun t _ => hCC_nn (γ + t) q)),
    ?_⟩
  intro C₀ T₀ henv γ q x
  dsimp only
  set fT : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀
    ((γ + w + 2 * q + 1 : ℕ) : ℝ) T₀‖ with hfT_def
  have hfT_nn : 0 ≤ fT := norm_nonneg _
  have h := hCsh γ (iteratedCovGrad (I := I) g₀ 2 2 γ
    (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)) x
  refine le_trans h ?_
  have hterm : ∀ t ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) g₀ 2 (2 + γ) t
          (iteratedCovGrad (I := I) g₀ 2 2 γ
            (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀))‖ ^ 2 ≤
        (CC (γ + t) q * (1 + fT)) ^ 2 := by
    intro t ht
    have htw := Finset.mem_range.mp ht
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 2 (2 + γ) t
        (iteratedCovGrad (I := I) g₀ 2 2 γ
          (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀))‖ =
        ‖iteratedCovGrad (I := I) g₀ 2 2 (γ + t)
          (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g₀ 2 2 γ t
        (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)
    rw [hcomp]
    have hb := hCC C₀ T₀ henv (γ + t) q
    have hmono : ‖smoothCcToTensorHs (I := I) (M := M) g₀
        ((γ + t + 2 * q + 2 : ℕ) : ℝ) T₀‖ ≤ fT := by
      rw [hfT_def]
      exact smoothCcToTensorHs_norm_mono_of_le (I := I) (M := M) g₀ T₀ (by omega)
    have hle : ‖iteratedCovGrad (I := I) g₀ 2 2 (γ + t)
        (oneMinusConnLapSmoothIter (I := I) g₀ 2 2 q C₀)‖ ≤
        CC (γ + t) q * (1 + fT) := by
      refine le_trans hb ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCC_nn (γ + t) q)
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (sq_nonneg (Csh γ))) ?_
  have hsq : ∑ t ∈ Finset.range w, (CC (γ + t) q * (1 + fT)) ^ 2 ≤
      ((∑ t ∈ Finset.range w, CC (γ + t) q) * (1 + fT)) ^ 2 := by
    have h1 : ∑ t ∈ Finset.range w, (CC (γ + t) q * (1 + fT)) ^ 2 ≤
        (∑ t ∈ Finset.range w, CC (γ + t) q * (1 + fT)) ^ 2 :=
      DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun t => mul_nonneg (hCC_nn (γ + t) q) (by linarith))
    rw [← Finset.sum_mul] at h1
    exact h1
  calc Csh γ ^ 2 * ∑ t ∈ Finset.range w, (CC (γ + t) q * (1 + fT)) ^ 2
      ≤ Csh γ ^ 2 * ((∑ t ∈ Finset.range w, CC (γ + t) q) * (1 + fT)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Csh γ * ∑ t ∈ Finset.range w, CC (γ + t) q) * (1 + fT)) ^ 2 := by ring

lemma exists_iteratedCovGrad_rawTensorConnLapSmooth_le_mul_tensorHs
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ CDL : ℕ → ℝ, (∀ l, 0 ≤ CDL l) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2) (l : ℕ),
        ‖iteratedCovGrad (I := I) g₀ 0 2 l
            (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ ≤
          CDL l * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) T₀‖ := by
  classical
  obtain ⟨cL, hcL_nn, hcL⟩ := exists_iteratedCovGrad_rawTensorConnLapSmooth_window_le (I := I)
    (M := M) g₀ 0 2
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_iteratedCovGrad_le_const_mul_tensorHs (I := I) (M := M) g₀
  refine ⟨fun l => cL l * ∑ b ∈ Finset.range (l + 3), CJ b,
    fun l => mul_nonneg (hcL_nn l) (Finset.sum_nonneg (fun b _ => hCJ_nn b)), ?_⟩
  intro T₀ l
  refine le_trans (hcL l T₀) ?_
  have hterm : ∀ b ∈ Finset.range (l + 3),
      ‖iteratedCovGrad (I := I) g₀ 0 2 b T₀‖ ≤
        CJ b * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) T₀‖ := by
    intro b hb
    have hbl := Finset.mem_range.mp hb
    refine le_trans (hCJ b T₀) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCJ_nn b)
    exact smoothCcToTensorHs_norm_mono_of_le (I := I) (M := M) g₀ T₀ (by omega)
  calc cL l * ∑ b ∈ Finset.range (l + 3), ‖iteratedCovGrad (I := I) g₀ 0 2 b T₀‖
      ≤ cL l * ∑ b ∈ Finset.range (l + 3),
          CJ b * ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) T₀‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (hcL_nn l)
    _ = cL l * (∑ b ∈ Finset.range (l + 3), CJ b) *
          ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + 2 : ℕ) : ℝ) T₀‖ := by
        rw [← Finset.sum_mul]
        ring

lemma riemannianFiberNormSq_iteratedCovGrad_rawTensorConnLapSmooth_le_sq_tensorHs
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ CDS : ℕ → ℝ, (∀ l, 0 ≤ CDS l) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2) (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 2 l
              (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)).toSection x) ≤
          (CDS l * ‖smoothCcToTensorHs (I := I) (M := M) g₀
            ((l + (Module.finrank ℝ E / 2 + 2) + 1 : ℕ) : ℝ) T₀‖) ^ 2 := by
  classical
  obtain ⟨CDL, hCDL_nn, hCDL⟩ := exists_iteratedCovGrad_rawTensorConnLapSmooth_le_mul_tensorHs
    (I := I) (M := M) g₀
  have hfam := fun l : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + l)
  choose Csh hCsh_nn hCsh using hfam
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  refine ⟨fun l => Csh l * ∑ t ∈ Finset.range w, CDL (l + t),
    fun l => mul_nonneg (hCsh_nn l) (Finset.sum_nonneg (fun t _ => hCDL_nn (l + t))), ?_⟩
  intro T₀ l x
  dsimp only
  set fT : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((l + w + 1 : ℕ) : ℝ) T₀‖
    with hfT_def
  have hfT_nn : 0 ≤ fT := norm_nonneg _
  have h := hCsh l (iteratedCovGrad (I := I) g₀ 0 2 l
    (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)) x
  refine le_trans h ?_
  have hterm : ∀ t ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + l) t
          (iteratedCovGrad (I := I) g₀ 0 2 l
            (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀))‖ ^ 2 ≤
        (CDL (l + t) * fT) ^ 2 := by
    intro t ht
    have htw := Finset.mem_range.mp ht
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 0 (2 + l) t
        (iteratedCovGrad (I := I) g₀ 0 2 l
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀))‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (l + t)
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g₀ 0 2 l t
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)
    rw [hcomp]
    have hb := hCDL T₀ (l + t)
    have hmono : ‖smoothCcToTensorHs (I := I) (M := M) g₀
        ((l + t + 2 : ℕ) : ℝ) T₀‖ ≤ fT := by
      rw [hfT_def]
      exact smoothCcToTensorHs_norm_mono_of_le (I := I) (M := M) g₀ T₀ (by omega)
    have hle : ‖iteratedCovGrad (I := I) g₀ 0 2 (l + t)
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T₀)‖ ≤ CDL (l + t) * fT := by
      refine le_trans hb ?_
      exact mul_le_mul_of_nonneg_left hmono (hCDL_nn (l + t))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (sq_nonneg (Csh l))) ?_
  have hsq : ∑ t ∈ Finset.range w, (CDL (l + t) * fT) ^ 2 ≤
      ((∑ t ∈ Finset.range w, CDL (l + t)) * fT) ^ 2 := by
    have h1 : ∑ t ∈ Finset.range w, (CDL (l + t) * fT) ^ 2 ≤
        (∑ t ∈ Finset.range w, CDL (l + t) * fT) ^ 2 :=
      DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun t => mul_nonneg (hCDL_nn (l + t)) hfT_nn)
    rw [← Finset.sum_mul] at h1
    exact h1
  calc Csh l ^ 2 * ∑ t ∈ Finset.range w, (CDL (l + t) * fT) ^ 2
      ≤ Csh l ^ 2 * ((∑ t ∈ Finset.range w, CDL (l + t)) * fT) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Csh l * ∑ t ∈ Finset.range w, CDL (l + t)) * fT) ^ 2 := by ring

lemma riemannianFiberNormSq_iteratedCovGrad_le_sq_tensorHs (g₀ : SmoothRiemannianMetric I M) :
    ∃ CDS0 : ℕ → ℝ, (∀ β, 0 ≤ CDS0 β) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2) (β : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + β) x
            ((iteratedCovGrad (I := I) g₀ 0 2 β T₀).toSection x) ≤
          (CDS0 β * ‖smoothCcToTensorHs (I := I) (M := M) g₀
            ((β + (Module.finrank ℝ E / 2 + 1) : ℕ) : ℝ) T₀‖) ^ 2 := by
  classical
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_iteratedCovGrad_le_const_mul_tensorHs (I := I) (M := M) g₀
  have hfam := fun β : ℕ =>
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + β)
  choose Csh hCsh_nn hCsh using hfam
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  refine ⟨fun β => Csh β * ∑ t ∈ Finset.range w, CJ (β + t),
    fun β => mul_nonneg (hCsh_nn β) (Finset.sum_nonneg (fun t _ => hCJ_nn (β + t))), ?_⟩
  intro T₀ β x
  dsimp only
  set fT : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g₀
    ((β + (Module.finrank ℝ E / 2 + 1) : ℕ) : ℝ) T₀‖ with hfT_def
  have hfT_nn : 0 ≤ fT := norm_nonneg _
  have h := hCsh β (iteratedCovGrad (I := I) g₀ 0 2 β T₀) x
  refine le_trans h ?_
  have hterm : ∀ t ∈ Finset.range w,
      ‖iteratedCovGrad (I := I) g₀ 0 (2 + β) t
          (iteratedCovGrad (I := I) g₀ 0 2 β T₀)‖ ^ 2 ≤ (CJ (β + t) * fT) ^ 2 := by
    intro t ht
    have htw := Finset.mem_range.mp ht
    have hcomp : ‖iteratedCovGrad (I := I) g₀ 0 (2 + β) t
        (iteratedCovGrad (I := I) g₀ 0 2 β T₀)‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 2 (β + t) T₀‖ :=
      norm_iteratedCovGrad_iteratedCovGrad_eq (I := I) (M := M) g₀ 0 2 β t T₀
    rw [hcomp]
    have hb := hCJ (β + t) T₀
    have hmono : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((β + t : ℕ) : ℝ) T₀‖ ≤ fT := by
      rw [hfT_def]
      exact smoothCcToTensorHs_norm_mono_of_le (I := I) (M := M) g₀ T₀ (by omega)
    have hle : ‖iteratedCovGrad (I := I) g₀ 0 2 (β + t) T₀‖ ≤ CJ (β + t) * fT :=
      le_trans hb (mul_le_mul_of_nonneg_left hmono (hCJ_nn (β + t)))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (sq_nonneg (Csh β))) ?_
  have hsq : ∑ t ∈ Finset.range w, (CJ (β + t) * fT) ^ 2 ≤
      ((∑ t ∈ Finset.range w, CJ (β + t)) * fT) ^ 2 := by
    have h1 : ∑ t ∈ Finset.range w, (CJ (β + t) * fT) ^ 2 ≤
        (∑ t ∈ Finset.range w, CJ (β + t) * fT) ^ 2 :=
      DifferentialGeometry.Analysis.sum_sq_le_sq_sum_of_nonneg _ (fun t => mul_nonneg (hCJ_nn (β + t)) hfT_nn)
    rw [← Finset.sum_mul] at h1
    exact h1
  calc Csh β ^ 2 * ∑ t ∈ Finset.range w, (CJ (β + t) * fT) ^ 2
      ≤ Csh β ^ 2 * ((∑ t ∈ Finset.range w, CJ (β + t)) * fT) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ((Csh β * ∑ t ∈ Finset.range w, CJ (β + t)) * fT) ^ 2 := by ring

end BalLadder

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Remainder/PrincipalTerm/CoefficientFieldSobolevEnvelope.lean ======
