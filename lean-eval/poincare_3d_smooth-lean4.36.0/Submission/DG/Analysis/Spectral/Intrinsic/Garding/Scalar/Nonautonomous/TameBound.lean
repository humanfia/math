-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Pairing/SlotTransport.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/SlotExtension/IteratedInsertion.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/MetricComparisonEndomorphism.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Metric/CometricTraceRetag.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/TameBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Pairing.Balanced
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import Submission.DG.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ApplicationJetBound
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import Submission.DG.Geometry.Connection.ParsevalFrameField
import Submission.DG.Analysis.Integration.L2.SmoothSections.Retag
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CometricSlotPairing
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ReindexingTermDecomposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Pairing/SlotTransport.lean ======
section



open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance slotPairTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance slotPairTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance slotPairTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance slotPairTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

theorem slot_pair_step (g : SmoothRiemannianMetric I M) (σ k : ℕ)
    (C : SmoothCcTensor g σ σ) (V : SmoothCcTensor g 0 σ) :
    tensorL2Inner (I := I) (M := M) g 0 σ
        (oneMinusConnLapSmoothIter (I := I) g 0 σ (k + 1) V).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 σ σ C V).toFun =
      tensorL2Inner (I := I) (M := M) g 0 σ
          (oneMinusConnLapSmoothIter (I := I) g 0 σ k V).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 σ σ C V).toFun +
        tensorL2Inner (I := I) (M := M) g 0 (σ + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 (σ + 1) k
              (covGrad (I := I) (M := M) g 0 σ V) +
            ∑ i ∈ Finset.range k,
              oneMinusConnLapSmoothIter (I := I) g 0 (σ + 1) i
                (pointwiseTensorCurv (I := I) (M := M) g σ
                  (oneMinusConnLapSmoothIter (I := I) g 0 σ (k - 1 - i) V))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 σ (σ + 1)
              (covGrad (I := I) (M := M) g σ σ C) V +
            ccOperatorFieldComp (I := I) (M := M) g 0 (σ + 1) (σ + 1)
              (slotExtend (I := I) (M := M) g σ σ C)
              (covGrad (I := I) (M := M) g 0 σ V)).toFun := by
  rw [oneMinusConnLapSmoothIter_succ]
  rw [oneMinusConnLapSmooth_l2Inner_eq_add_covGrad
    (I := I) (M := M) g 0 σ]
  rw [covGrad_iterL (I := I) (M := M) g σ k V]
  rw [covGrad_operatorFieldComposition_eq (I := I) (M := M) g 0 σ σ C V]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem l2_zero_left (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (Z : SmoothCcTensor g 0 σ) :
    tensorL2Inner (I := I) (M := M) g 0 σ
        (0 : SmoothCcTensor g 0 σ).toFun Z.toFun = 0 := by
  rw [SmoothCcTensor.toFun_zero]
  exact tensorL2Inner_zero_left (I := I) (M := M) g 0 σ Z.toFun

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem l2_add_left (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (A B Z : SmoothCcTensor g 0 σ) :
    tensorL2Inner (I := I) (M := M) g 0 σ (A + B).toFun Z.toFun =
      tensorL2Inner (I := I) (M := M) g 0 σ A.toFun Z.toFun +
        tensorL2Inner (I := I) (M := M) g 0 σ B.toFun Z.toFun := by
  rw [SmoothCcTensor.toFun_add]
  exact tensorL2Inner_add_left (I := I) (M := M) g 0 σ A.toFun B.toFun Z.toFun
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) A Z)
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) B Z)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem l2_add_right (g : SmoothRiemannianMetric I M) (σ : ℕ)
    (Z A B : SmoothCcTensor g 0 σ) :
    tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun (A + B).toFun =
      tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun A.toFun +
        tensorL2Inner (I := I) (M := M) g 0 σ Z.toFun B.toFun := by
  rw [SmoothCcTensor.toFun_add]
  exact tensorL2Inner_add_right (I := I) (M := M) g 0 σ Z.toFun A.toFun B.toFun
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) Z A)
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) Z B)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem l2_sum_left (g : SmoothRiemannianMetric I M) (σ c : ℕ)
    (f : ℕ → SmoothCcTensor g 0 σ) (Z : SmoothCcTensor g 0 σ) :
    tensorL2Inner (I := I) (M := M) g 0 σ
        (∑ i ∈ Finset.range c, f i).toFun Z.toFun =
      ∑ i ∈ Finset.range c,
        tensorL2Inner (I := I) (M := M) g 0 σ (f i).toFun Z.toFun := by
  induction c with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
      exact l2_zero_left (I := I) (M := M) g σ Z
  | succ d ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        l2_add_left (I := I) (M := M) g σ
          (∑ i ∈ Finset.range d, f i) (f d) Z, ih]

private def slotEnergy (g : SmoothRiemannianMetric I M) (σ k : ℕ)
    (C : SmoothCcTensor g σ σ) (V : SmoothCcTensor g 0 σ) : ℝ :=
  tensorL2Inner (I := I) (M := M) g 0 σ
    (oneMinusConnLapSmoothIter (I := I) g 0 σ k V).toFun
    (ccOperatorFieldComp (I := I) (M := M) g 0 σ σ C V).toFun

private def slotStage (g : SmoothRiemannianMetric I M) (σ m k : ℕ)
    (C : SmoothCcTensor g σ σ) (V : SmoothCcTensor g 0 σ) : ℝ :=
  slotEnergy (I := I) (M := M) g (σ + m) k
    (slotExtendIter (I := I) (M := M) g σ σ m C)
    (iteratedCovGrad (I := I) g 0 σ m V)

private theorem slot_step_exp (g : SmoothRiemannianMetric I M) (σ k : ℕ)
    (C : SmoothCcTensor g σ σ) (V : SmoothCcTensor g 0 σ) :
    slotEnergy (I := I) (M := M) g σ (k + 1) C V =
      slotEnergy (I := I) (M := M) g σ k C V +
      tensorL2Inner (I := I) (M := M) g 0 (σ + 1)
        (oneMinusConnLapSmoothIter (I := I) g 0 (σ + 1) k
          (covGrad (I := I) (M := M) g 0 σ V)).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 σ (σ + 1)
          (covGrad (I := I) (M := M) g σ σ C) V).toFun +
      slotEnergy (I := I) (M := M) g (σ + 1) k
        (slotExtend (I := I) (M := M) g σ σ C)
        (covGrad (I := I) (M := M) g 0 σ V) +
      ∑ i ∈ Finset.range k,
        tensorL2Inner (I := I) (M := M) g 0 (σ + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 (σ + 1) i
            (pointwiseTensorCurv (I := I) (M := M) g σ
              (oneMinusConnLapSmoothIter (I := I) g 0 σ (k - 1 - i) V))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 σ (σ + 1)
            (covGrad (I := I) (M := M) g σ σ C) V).toFun +
      ∑ i ∈ Finset.range k,
        tensorL2Inner (I := I) (M := M) g 0 (σ + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 (σ + 1) i
            (pointwiseTensorCurv (I := I) (M := M) g σ
              (oneMinusConnLapSmoothIter (I := I) g 0 σ (k - 1 - i) V))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + 1) (σ + 1)
            (slotExtend (I := I) (M := M) g σ σ C)
            (covGrad (I := I) (M := M) g 0 σ V)).toFun := by
  rw [slotEnergy, slot_pair_step (I := I) (M := M) g σ k C V]
  rw [l2_add_left (I := I) (M := M) g (σ + 1)]
  rw [l2_add_right (I := I) (M := M) g (σ + 1),
    l2_add_right (I := I) (M := M) g (σ + 1)]
  rw [l2_sum_left (I := I) (M := M) g (σ + 1),
    l2_sum_left (I := I) (M := M) g (σ + 1)]
  unfold slotEnergy
  ring

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem jet_comp_norm (g : SmoothRiemannianMetric I M) (σ m p : ℕ)
    (V : SmoothCcTensor g 0 σ) :
    ‖iteratedCovGrad (I := I) g 0 (σ + m) p
        (iteratedCovGrad (I := I) g 0 σ m V)‖ =
      ‖iteratedCovGrad (I := I) g 0 σ (m + p) V‖ := by
  have hleft : ‖iteratedCovGrad (I := I) g 0 (σ + m) p
      (iteratedCovGrad (I := I) g 0 σ m V)‖ =
      tensorL2Norm (I := I) (M := M) g 0 ((σ + m) + p)
        (iteratedCovGrad (I := I) g 0 (σ + m) p
          (iteratedCovGrad (I := I) g 0 σ m V)).toFun :=
    SmoothCcTensor.norm_def (I := I) (M := M) _
  have hright : ‖iteratedCovGrad (I := I) g 0 σ (m + p) V‖ =
      tensorL2Norm (I := I) (M := M) g 0 (σ + (m + p))
        (iteratedCovGrad (I := I) g 0 σ (m + p) V).toFun :=
    SmoothCcTensor.norm_def (I := I) (M := M) _
  have hsq : ‖iteratedCovGrad (I := I) g 0 (σ + m) p
        (iteratedCovGrad (I := I) g 0 σ m V)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g 0 σ (m + p) V‖ ^ 2 := by
    rw [hleft, hright,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
        (I := I) (M := M) g ((σ + m) + p)
        (iteratedCovGrad (I := I) g 0 (σ + m) p
          (iteratedCovGrad (I := I) g 0 σ m V)),
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
        (I := I) (M := M) g (σ + (m + p))
        (iteratedCovGrad (I := I) g 0 σ (m + p) V)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 σ m p V x
  have hleft_nn : 0 ≤ ‖iteratedCovGrad (I := I) g 0 (σ + m) p
      (iteratedCovGrad (I := I) g 0 σ m V)‖ := norm_nonneg _
  have hright_nn : 0 ≤ ‖iteratedCovGrad (I := I) g 0 σ (m + p) V‖ := norm_nonneg _
  rw [← Real.sqrt_sq hleft_nn, ← Real.sqrt_sq hright_nn, hsq]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem jet_shift_le (g : SmoothRiemannianMetric I M) (σ m c : ℕ)
    (V : SmoothCcTensor g 0 σ) :
    ∑ p ∈ Finset.range c,
        ‖iteratedCovGrad (I := I) g 0 (σ + m) p
          (iteratedCovGrad (I := I) g 0 σ m V)‖ ≤
      ∑ j ∈ Finset.range (c + m),
        ‖iteratedCovGrad (I := I) g 0 σ j V‖ := by
  have hterm : ∀ p ∈ Finset.range c,
      ‖iteratedCovGrad (I := I) g 0 (σ + m) p
          (iteratedCovGrad (I := I) g 0 σ m V)‖ =
        ‖iteratedCovGrad (I := I) g 0 σ (m + p) V‖ :=
    fun p _ => jet_comp_norm (I := I) (M := M) g σ m p V
  rw [Finset.sum_congr rfl hterm]
  have hIco : ∑ p ∈ Finset.range c,
      ‖iteratedCovGrad (I := I) g 0 σ (m + p) V‖ =
      ∑ j ∈ Finset.Ico m (m + c),
        ‖iteratedCovGrad (I := I) g 0 σ j V‖ := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr ?_ (fun p _ => rfl)
    congr 1
    omega
  rw [hIco]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => norm_nonneg _)
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [Finset.mem_range]
  omega

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem jet_one_win (g : SmoothRiemannianMetric I M) (σ m : ℕ)
    (V : SmoothCcTensor g 0 σ) (p : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 (σ + m) p
        (iteratedCovGrad (I := I) g 0 σ m V)‖ ≤
      (1 : ℝ) * ∑ j ∈ Finset.range (p + m + 1),
        ‖iteratedCovGrad (I := I) g 0 σ j V‖ := by
  rw [one_mul, jet_comp_norm (I := I) (M := M) g σ m p V]
  refine Finset.single_le_sum
    (f := fun j : ℕ => ‖iteratedCovGrad (I := I) g 0 σ j V‖)
    (fun j _ => norm_nonneg _) ?_
  rw [Finset.mem_range]
  omega

private def ShiftWin (g : SmoothRiemannianMetric I M)
    (sigma m c : ℕ) (Phi : SmoothCcTensor g (sigma + m) c)
    (cc : ℕ → ℝ) : Prop :=
  ∀ (V : SmoothCcTensor g 0 sigma) (p : ℕ),
    ‖iteratedCovGrad (I := I) g 0 c p
      (ccOperatorFieldComp (I := I) (M := M) g 0 (sigma + m) c Phi
        (iteratedCovGrad (I := I) g 0 sigma m V))‖ ≤
      cc p * ∑ j ∈ Finset.range (p + m + 1),
        ‖iteratedCovGrad (I := I) g 0 sigma j V‖

omit [NeZero (Module.finrank ℝ E)] in
private theorem app_shift_win (g : SmoothRiemannianMetric I M)
    (σ m c : ℕ) (Φ : SmoothCcTensor g (σ + m) c) :
    ∃ cc : ℕ → ℝ, (∀ p, 0 ≤ cc p) ∧
      ShiftWin (I := I) (M := M) g σ m c Φ cc := by
  obtain ⟨cc, hcc_nn, hcc⟩ :=
    exists_operatorFieldApplication_iteratedCovGrad_l2_window_bound
      (I := I) (M := M) g (σ + m) c Φ
  refine ⟨cc, hcc_nn, fun V p => ?_⟩
  rw [operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g (σ + m) c]
  refine le_trans (hcc (iteratedCovGrad (I := I) g 0 σ m V) p) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hcc_nn p)
  have hshift := jet_shift_le (I := I) (M := M) g σ m (p + 1) V
  rw [show p + 1 + m = p + m + 1 from by omega] at hshift
  exact hshift

private theorem shift_win_of_bdd (g : SmoothRiemannianMetric I M)
    (sigma m c : ℕ) {α : Type*} (Phi : α → SmoothCcTensor g (sigma + m) c)
    (A : Set α) (B : ℕ → ℝ) (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (sigma + m) (c + i) x
        ((iteratedCovGrad (I := I) g (sigma + m) c i (Phi t)).toSection x) ≤ B i) :
    ∃ cc : ℕ → ℝ, (∀ p, 0 ≤ cc p) ∧ ∀ t, t ∈ A →
      ShiftWin (I := I) (M := M) g sigma m c (Phi t) cc := by
  obtain ⟨cc, hcc_nn, hcc⟩ :=
    app_jet_of_bdd (I := I) (M := M) g (sigma + m) c Phi A B hB_nn hB
  refine ⟨cc, hcc_nn, fun t ht V p => ?_⟩
  rw [operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g (sigma + m) c]
  refine le_trans (hcc t ht (iteratedCovGrad (I := I) g 0 sigma m V) p) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hcc_nn p)
  have hshift := jet_shift_le (I := I) (M := M) g sigma m (p + 1) V
  rw [show p + 1 + m = p + m + 1 from by omega] at hshift
  exact hshift

omit [SigmaCompactSpace M] in
private theorem slot_iter_bdd (g : SmoothRiemannianMetric I M) (sigma : ℕ)
    {α : Type*} (C : α → SmoothCcTensor g sigma sigma) (A : Set α)
    (B : ℕ → ℝ)
    (hB : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g sigma (sigma + i) x
        ((iteratedCovGrad (I := I) g sigma sigma i (C t)).toSection x) ≤ B i) :
    ∀ m i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (sigma + m) ((sigma + m) + i) x
        ((iteratedCovGrad (I := I) g (sigma + m) (sigma + m) i
          (slotExtendIter (I := I) (M := M) g sigma sigma m (C t))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ m * B i := by
  intro m
  induction m with
  | zero =>
      intro i t ht x
      simpa only [slotExtendIter, Nat.add_zero, pow_zero, one_mul] using hB i t ht x
  | succ m ih =>
      intro i t ht x
      have hslot := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g
        (sigma + m) (sigma + m)
        (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)) i x
      have hprev := ih i t ht x
      calc
        riemannianFiberNormSq (I := I) (M := M) g
              (sigma + Nat.succ m) ((sigma + Nat.succ m) + i) x
              ((iteratedCovGrad (I := I) g (sigma + Nat.succ m)
                (sigma + Nat.succ m) i
                (slotExtendIter (I := I) (M := M) g sigma sigma
                  (Nat.succ m) (C t))).toSection x) ≤
            (Module.finrank ℝ E : ℝ) *
              riemannianFiberNormSq (I := I) (M := M) g
                (sigma + m) ((sigma + m) + i) x
                ((iteratedCovGrad (I := I) g (sigma + m) (sigma + m) i
                  (slotExtendIter (I := I) (M := M) g sigma sigma m
                    (C t))).toSection x) := by
              simpa only [slotExtendIter, Nat.add_succ] using hslot
        _ ≤ (Module.finrank ℝ E : ℝ) *
              ((Module.finrank ℝ E : ℝ) ^ m * B i) :=
            mul_le_mul_of_nonneg_left hprev (by positivity)
        _ = (Module.finrank ℝ E : ℝ) ^ Nat.succ m * B i := by
            rw [pow_succ]
            ring

private theorem abs_add4 (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by
      linarith [abs_add_le (a + b) c]
    _ ≤ |a| + |b| + |c| + |d| := by
      linarith [abs_add_le a b]

private theorem slot_stage_uniform (g : SmoothRiemannianMetric I M)
    (σ m k : ℕ) {α : Type*} (C : α → SmoothCcTensor g σ σ) (A : Set α)
    (cC cD cE : ℕ → ℝ) (hcC_nn : ∀ p, 0 ≤ cC p)
    (hcD_nn : ∀ p, 0 ≤ cD p) (hcE_nn : ∀ p, 0 ≤ cE p)
    (hcC : ∀ t, t ∈ A → ShiftWin (I := I) (M := M) g σ m (σ + m)
      (slotExtendIter (I := I) (M := M) g σ σ m (C t)) cC)
    (hcD : ∀ t, t ∈ A → ShiftWin (I := I) (M := M) g σ m ((σ + m) + 1)
      (covGrad (I := I) (M := M) g (σ + m) (σ + m)
        (slotExtendIter (I := I) (M := M) g σ σ m (C t))) cD)
    (hcE : ∀ t, t ∈ A → ShiftWin (I := I) (M := M) g σ (m + 1) ((σ + m) + 1)
      (slotExtend (I := I) (M := M) g (σ + m) (σ + m)
        (slotExtendIter (I := I) (M := M) g σ σ m (C t))) cE) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, t ∈ A → ∀ V : SmoothCcTensor g 0 σ,
      |slotStage (I := I) (M := M) g σ m (k + 1) (C t) V -
        slotStage (I := I) (M := M) g σ (m + 1) k (C t) V| ≤
      K * ((∑ j ∈ Finset.range (m + k + 1),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
        (∑ j ∈ Finset.range (m + k + 2),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
  classical
  let Cm : α → SmoothCcTensor g (σ + m) (σ + m) := fun t =>
    slotExtendIter (I := I) (M := M) g σ σ m (C t)
  let D : α → SmoothCcTensor g (σ + m) ((σ + m) + 1) := fun t =>
    covGrad (I := I) (M := M) g (σ + m) (σ + m) (Cm t)
  let E₁ : α → SmoothCcTensor g ((σ + m) + 1) ((σ + m) + 1) := fun t =>
    slotExtend (I := I) (M := M) g (σ + m) (σ + m) (Cm t)
  obtain ⟨CZ, hCZ_nn, hCZ⟩ :=
    iterL_window_pair (I := I) (M := M) g σ (σ + m) k (k / 2)
      m m (m + k + 1) (m + k) (by omega) (by omega) (by omega)
      (fun _ => 1) cC (fun _ => zero_le_one) hcC_nn
  have hADEx : ∃ CAD : ℝ, 0 ≤ CAD ∧ ∀ t, t ∈ A →
      ∀ V : SmoothCcTensor g 0 σ,
      |tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
        (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) k
          (iteratedCovGrad (I := I) g 0 σ (m + 1) V)).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t)
          (iteratedCovGrad (I := I) g 0 σ m V)).toFun| ≤
        CAD * ((∑ j ∈ Finset.range (m + k + 1),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
          (∑ j ∈ Finset.range (m + k + 2),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    by_cases hsmall : 2 * ((k + 1) / 2) ≤ k
    · obtain ⟨CAD, hCAD_nn, hCAD⟩ :=
        iterL_window_pair (I := I) (M := M) g σ ((σ + m) + 1) k
          ((k + 1) / 2) (m + 1) m (m + k + 1) (m + k)
          (by omega) (by omega) (by omega)
          (fun _ => 1) cD (fun _ => zero_le_one) hcD_nn
      refine ⟨CAD, hCAD_nn, fun t ht V => ?_⟩
      have h := hCAD V
        (iteratedCovGrad (I := I) g 0 σ (m + 1) V)
        (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t)
          (iteratedCovGrad (I := I) g 0 σ m V))
        (fun p => jet_one_win (I := I) (M := M) g σ (m + 1) V p)
        (hcD t ht V)
      rw [show m + k + 1 + 1 = m + k + 2 from by omega,
        show m + k + 1 = m + k + 1 from rfl] at h
      exact le_trans h (le_of_eq (by ring))
    · obtain ⟨CAD, hCAD_nn, hCAD⟩ :=
        iterL_window_pair (I := I) (M := M) g σ ((σ + m) + 1) k
          ((k + 1) / 2) (m + 1) m (m + k) (m + k + 1)
          (by omega) (by omega) (by omega)
          (fun _ => 1) cD (fun _ => zero_le_one) hcD_nn
      refine ⟨CAD, hCAD_nn, fun t ht V => ?_⟩
      have h := hCAD V
        (iteratedCovGrad (I := I) g 0 σ (m + 1) V)
        (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t)
          (iteratedCovGrad (I := I) g 0 σ m V))
        (fun p => jet_one_win (I := I) (M := M) g σ (m + 1) V p)
        (hcD t ht V)
      rw [show m + k + 1 + 1 = m + k + 2 from by omega] at h
      exact h
  obtain ⟨CAD, hCAD_nn, hCAD⟩ := hADEx
  have hCDEx : ∀ i : ℕ, ∃ Ki : ℝ, 0 ≤ Ki ∧
      ∀ t, t ∈ A → ∀ (V : SmoothCcTensor g 0 σ), i < k →
        |tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
            (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
              (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i)
                (iteratedCovGrad (I := I) g 0 σ m V)))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t)
            (iteratedCovGrad (I := I) g 0 σ m V)).toFun| ≤
          Ki * ((∑ j ∈ Finset.range (m + k + 1),
              ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
            (∑ j ∈ Finset.range (m + k + 2),
              ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨Ki, hKi_nn, hKi⟩ :=
        curv_iterL_pair_le (I := I) (M := M) g σ (σ + m) i (k - 1 - i)
          m m (m + k + 1) (m + k) (by omega) (by omega)
          (fun _ => 1) cD (fun _ => zero_le_one) hcD_nn
      refine ⟨Ki, hKi_nn, fun t ht V _ => ?_⟩
      have h := hKi V
        (iteratedCovGrad (I := I) g 0 σ m V)
        (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t)
          (iteratedCovGrad (I := I) g 0 σ m V))
        (fun p => jet_one_win (I := I) (M := M) g σ m V p)
        (hcD t ht V)
      rw [show m + k + 1 + 1 = m + k + 2 from by omega] at h
      exact le_trans h (le_of_eq (by ring))
    · exact ⟨0, le_rfl, fun _ _ _ hi' => absurd hi' hi⟩
  choose KD hKD_nn hKD using hCDEx
  have hCEEx : ∀ i : ℕ, ∃ Ki : ℝ, 0 ≤ Ki ∧
      ∀ t, t ∈ A → ∀ (V : SmoothCcTensor g 0 σ), i < k →
        |tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
            (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
              (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i)
                (iteratedCovGrad (I := I) g 0 σ m V)))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 ((σ + m) + 1) ((σ + m) + 1) (E₁ t)
            (iteratedCovGrad (I := I) g 0 σ (m + 1) V)).toFun| ≤
          Ki * ((∑ j ∈ Finset.range (m + k + 1),
              ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
            (∑ j ∈ Finset.range (m + k + 2),
              ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨Ki, hKi_nn, hKi⟩ :=
        curv_iterL_pair_le (I := I) (M := M) g σ (σ + m) i (k - 1 - i)
          m (m + 1) (m + k + 1) (m + k) (by omega) (by omega)
          (fun _ => 1) cE (fun _ => zero_le_one) hcE_nn
      refine ⟨Ki, hKi_nn, fun t ht V _ => ?_⟩
      have h := hKi V
        (iteratedCovGrad (I := I) g 0 σ m V)
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((σ + m) + 1) ((σ + m) + 1) (E₁ t)
          (iteratedCovGrad (I := I) g 0 σ (m + 1) V))
        (fun p => jet_one_win (I := I) (M := M) g σ m V p)
        (hcE t ht V)
      rw [show m + k + 1 + 1 = m + k + 2 from by omega] at h
      exact le_trans h (le_of_eq (by ring))
    · exact ⟨0, le_rfl, fun _ _ _ hi' => absurd hi' hi⟩
  choose KE hKE_nn hKE using hCEEx
  refine ⟨CZ + CAD + (∑ i ∈ Finset.range k, KD i) +
      (∑ i ∈ Finset.range k, KE i),
    add_nonneg (add_nonneg (add_nonneg hCZ_nn hCAD_nn)
      (Finset.sum_nonneg fun i _ => hKD_nn i))
      (Finset.sum_nonneg fun i _ => hKE_nn i), fun t ht V => ?_⟩
  let W : SmoothCcTensor g 0 (σ + m) :=
    iteratedCovGrad (I := I) g 0 σ m V
  let W₁ : SmoothCcTensor g 0 ((σ + m) + 1) :=
    iteratedCovGrad (I := I) g 0 σ (m + 1) V
  have hW₁ : covGrad (I := I) (M := M) g 0 (σ + m) W = W₁ := by
    exact (iteratedCovGrad_succ (I := I) (M := M) g 0 σ m V).symm
  have hnext : slotEnergy (I := I) (M := M) g ((σ + m) + 1) k (E₁ t) W₁ =
      slotStage (I := I) (M := M) g σ (m + 1) k (C t) V := by
    rfl
  have hstep := slot_step_exp (I := I) (M := M) g (σ + m) k (Cm t) W
  rw [hW₁, hnext] at hstep
  have hZ : |slotEnergy (I := I) (M := M) g (σ + m) k (Cm t) W| ≤
      CZ * ((∑ j ∈ Finset.range (m + k + 1),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
        (∑ j ∈ Finset.range (m + k + 2),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    have h := hCZ V W
      (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) (σ + m) (Cm t) W)
      (fun p => jet_one_win (I := I) (M := M) g σ m V p) (hcC t ht V)
    rw [show m + k + 1 + 1 = m + k + 2 from by omega] at h
    exact le_trans h (le_of_eq (by ring))
  have hAD := hCAD t ht V
  have hDsum : |∑ i ∈ Finset.range k,
      tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
        (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
          (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
            (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i) W))).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t) W).toFun| ≤
      (∑ i ∈ Finset.range k, KD i) *
        ((∑ j ∈ Finset.range (m + k + 1),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
          (∑ j ∈ Finset.range (m + k + 2),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (fun i hi => hKD i t ht V (Finset.mem_range.mp hi))) ?_
    rw [← Finset.sum_mul]
  have hEsum : |∑ i ∈ Finset.range k,
      tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
        (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
          (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
            (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i) W))).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((σ + m) + 1) ((σ + m) + 1) (E₁ t) W₁).toFun| ≤
      (∑ i ∈ Finset.range k, KE i) *
        ((∑ j ∈ Finset.range (m + k + 1),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
          (∑ j ∈ Finset.range (m + k + 2),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (fun i hi => hKE i t ht V (Finset.mem_range.mp hi))) ?_
    rw [← Finset.sum_mul]
  change |slotEnergy (I := I) (M := M) g (σ + m) (k + 1) (Cm t) W -
    slotStage (I := I) (M := M) g σ (m + 1) k (C t) V| ≤ _
  rw [hstep]
  have hcancel :
      slotEnergy (I := I) (M := M) g (σ + m) k (Cm t) W +
        tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) k W₁).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t) W).toFun +
        slotStage (I := I) (M := M) g σ (m + 1) k (C t) V +
        (∑ i ∈ Finset.range k,
          tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
            (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
              (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
                (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i) W))).toFun
            (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t) W).toFun) +
        (∑ i ∈ Finset.range k,
          tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
            (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
              (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
                (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i) W))).toFun
            (ccOperatorFieldComp (I := I) (M := M) g 0 ((σ + m) + 1) ((σ + m) + 1) (E₁ t) W₁).toFun)
              -
        slotStage (I := I) (M := M) g σ (m + 1) k (C t) V =
      slotEnergy (I := I) (M := M) g (σ + m) k (Cm t) W +
        tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) k W₁).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t) W).toFun +
        (∑ i ∈ Finset.range k,
          tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
            (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
              (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
                (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i) W))).toFun
            (ccOperatorFieldComp (I := I) (M := M) g 0 (σ + m) ((σ + m) + 1) (D t) W).toFun) +
        (∑ i ∈ Finset.range k,
          tensorL2Inner (I := I) (M := M) g 0 ((σ + m) + 1)
            (oneMinusConnLapSmoothIter (I := I) g 0 ((σ + m) + 1) i
              (pointwiseTensorCurv (I := I) (M := M) g (σ + m)
                (oneMinusConnLapSmoothIter (I := I) g 0 (σ + m) (k - 1 - i) W))).toFun
            (ccOperatorFieldComp (I := I) (M := M) g 0 ((σ + m) + 1) ((σ + m) + 1) (E₁ t)
              W₁).toFun) := by
    ring
  rw [hcancel]
  refine le_trans (abs_add4 _ _ _ _) ?_
  exact le_trans (add_le_add (add_le_add (add_le_add hZ hAD) hDsum) hEsum)
    (le_of_eq (by ring))

private theorem slot_stage_bound (g : SmoothRiemannianMetric I M)
    (σ m k : ℕ) (C : SmoothCcTensor g σ σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ V : SmoothCcTensor g 0 σ,
      |slotStage (I := I) (M := M) g σ m (k + 1) C V -
        slotStage (I := I) (M := M) g σ (m + 1) k C V| ≤
      K * ((∑ j ∈ Finset.range (m + k + 1),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
        (∑ j ∈ Finset.range (m + k + 2),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
  let Cm : SmoothCcTensor g (σ + m) (σ + m) :=
    slotExtendIter (I := I) (M := M) g σ σ m C
  let D : SmoothCcTensor g (σ + m) ((σ + m) + 1) :=
    covGrad (I := I) (M := M) g (σ + m) (σ + m) Cm
  let E₁ : SmoothCcTensor g ((σ + m) + 1) ((σ + m) + 1) :=
    slotExtend (I := I) (M := M) g (σ + m) (σ + m) Cm
  obtain ⟨cC, hcC_nn, hcC⟩ :=
    app_shift_win (I := I) (M := M) g σ m (σ + m) Cm
  obtain ⟨cD, hcD_nn, hcD⟩ :=
    app_shift_win (I := I) (M := M) g σ m ((σ + m) + 1) D
  obtain ⟨cE, hcE_nn, hcE⟩ :=
    app_shift_win (I := I) (M := M) g σ (m + 1) ((σ + m) + 1) E₁
  obtain ⟨K, hK_nn, hK⟩ := slot_stage_uniform (I := I) (M := M) g σ m k
    (fun _ : Unit => C) Set.univ cC cD cE hcC_nn hcD_nn hcE_nn
    (fun _ _ => by simpa only [Cm] using hcC)
    (fun _ _ => by simpa only [Cm, D] using hcD)
    (fun _ _ => by simpa only [Cm, E₁] using hcE)
  exact ⟨K, hK_nn, hK () (Set.mem_univ ())⟩

private theorem sum_telescope (H : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, (H m - H (m + 1)) = H 0 - H n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private theorem slot_main_uniform (g : SmoothRiemannianMetric I M)
    (sigma n : ℕ) {α : Type*} (C : α → SmoothCcTensor g sigma sigma)
    (A : Set α) (cC cD cE : ℕ → ℕ → ℝ)
    (hcC_nn : ∀ m p, 0 ≤ cC m p) (hcD_nn : ∀ m p, 0 ≤ cD m p)
    (hcE_nn : ∀ m p, 0 ≤ cE m p)
    (hcC : ∀ m t, t ∈ A → ShiftWin (I := I) (M := M) g sigma m
      (sigma + m) (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)) (cC m))
    (hcD : ∀ m t, t ∈ A → ShiftWin (I := I) (M := M) g sigma m
      ((sigma + m) + 1)
      (covGrad (I := I) (M := M) g (sigma + m) (sigma + m)
        (slotExtendIter (I := I) (M := M) g sigma sigma m (C t))) (cD m))
    (hcE : ∀ m t, t ∈ A → ShiftWin (I := I) (M := M) g sigma (m + 1)
      ((sigma + m) + 1)
      (slotExtend (I := I) (M := M) g (sigma + m) (sigma + m)
        (slotExtendIter (I := I) (M := M) g sigma sigma m (C t))) (cE m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, t ∈ A → ∀ V : SmoothCcTensor g 0 sigma,
      |slotStage (I := I) (M := M) g sigma 0 n (C t) V -
        slotStage (I := I) (M := M) g sigma n 0 (C t) V| ≤
      K * ((∑ j ∈ Finset.range n,
          ‖iteratedCovGrad (I := I) g 0 sigma j V‖) *
        (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g 0 sigma j V‖)) := by
  classical
  have hKEx : ∀ m : ℕ, ∃ Km : ℝ, 0 ≤ Km ∧
      ∀ t, t ∈ A → ∀ (V : SmoothCcTensor g 0 sigma), m < n →
        |slotStage (I := I) (M := M) g sigma m (n - m) (C t) V -
          slotStage (I := I) (M := M) g sigma (m + 1) (n - (m + 1)) (C t) V| ≤
        Km * ((∑ j ∈ Finset.range n,
            ‖iteratedCovGrad (I := I) g 0 sigma j V‖) *
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 sigma j V‖)) := by
    intro m
    by_cases hm : m < n
    · obtain ⟨Km, hKm_nn, hKm⟩ := slot_stage_uniform (I := I) (M := M) g
        sigma m (n - 1 - m) C A (cC m) (cD m) (cE m)
        (hcC_nn m) (hcD_nn m) (hcE_nn m) (hcC m) (hcD m) (hcE m)
      refine ⟨Km, hKm_nn, fun t ht V _ => ?_⟩
      have h := hKm t ht V
      simpa only [show n - m = n - 1 - m + 1 from by omega,
        show n - (m + 1) = n - 1 - m from by omega,
        show m + (n - 1 - m) + 1 = n from by omega,
        show m + (n - 1 - m) + 2 = n + 1 from by omega] using h
    · exact ⟨0, le_rfl, fun _ _ _ hm' => absurd hm' hm⟩
  choose K hK_nn hK using hKEx
  refine ⟨∑ m ∈ Finset.range n, K m,
    Finset.sum_nonneg (fun m _ => hK_nn m), fun t ht V => ?_⟩
  let F : ℕ → ℝ := fun m =>
    slotStage (I := I) (M := M) g sigma m (n - m) (C t) V
  have htele := sum_telescope F n
  have hF0 : F 0 = slotStage (I := I) (M := M) g sigma 0 n (C t) V := by
    simp only [F, Nat.sub_zero]
  have hFn : F n = slotStage (I := I) (M := M) g sigma n 0 (C t) V := by
    simp only [F, Nat.sub_self]
  have hstep : ∀ m ∈ Finset.range n,
      |F m - F (m + 1)| ≤
        K m * ((∑ j ∈ Finset.range n,
            ‖iteratedCovGrad (I := I) g 0 sigma j V‖) *
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 sigma j V‖)) := by
    intro m hm
    exact hK m t ht V (Finset.mem_range.mp hm)
  rw [← hF0, ← hFn, ← htele]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [← Finset.sum_mul]

private theorem slot_main_bdd (g : SmoothRiemannianMetric I M)
    (sigma n : ℕ) {α : Type*} (C : α → SmoothCcTensor g sigma sigma)
    (A : Set α) (B : ℕ → ℝ) (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g sigma (sigma + i) x
        ((iteratedCovGrad (I := I) g sigma sigma i (C t)).toSection x) ≤ B i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, t ∈ A → ∀ V : SmoothCcTensor g 0 sigma,
      |slotStage (I := I) (M := M) g sigma 0 n (C t) V -
        slotStage (I := I) (M := M) g sigma n 0 (C t) V| ≤
      K * ((∑ j ∈ Finset.range n,
          ‖iteratedCovGrad (I := I) g 0 sigma j V‖) *
        (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g 0 sigma j V‖)) := by
  classical
  have hwin : ∀ m : ℕ, ∃ cC cD cE : ℕ → ℝ,
      (∀ p, 0 ≤ cC p) ∧ (∀ p, 0 ≤ cD p) ∧ (∀ p, 0 ≤ cE p) ∧
      (∀ t, t ∈ A → ShiftWin (I := I) (M := M) g sigma m (sigma + m)
        (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)) cC) ∧
      (∀ t, t ∈ A → ShiftWin (I := I) (M := M) g sigma m
        ((sigma + m) + 1)
        (covGrad (I := I) (M := M) g (sigma + m) (sigma + m)
          (slotExtendIter (I := I) (M := M) g sigma sigma m (C t))) cD) ∧
      (∀ t, t ∈ A → ShiftWin (I := I) (M := M) g sigma (m + 1)
        ((sigma + m) + 1)
        (slotExtend (I := I) (M := M) g (sigma + m) (sigma + m)
          (slotExtendIter (I := I) (M := M) g sigma sigma m (C t))) cE) := by
    intro m
    let BC : ℕ → ℝ := fun i => (Module.finrank ℝ E : ℝ) ^ m * B i
    have hBC_nn : ∀ i, 0 ≤ BC i := fun i =>
      mul_nonneg (by positivity) (hB_nn i)
    have hBC : ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g (sigma + m)
          ((sigma + m) + i) x
          ((iteratedCovGrad (I := I) g (sigma + m) (sigma + m) i
            (slotExtendIter (I := I) (M := M) g sigma sigma m (C t))).toSection x) ≤
          BC i := by
      intro i t ht x
      exact slot_iter_bdd (I := I) (M := M) g sigma C A B hB m i t ht x
    obtain ⟨cC, hcC_nn, hcC⟩ := shift_win_of_bdd (I := I) (M := M) g
      sigma m (sigma + m)
      (fun t => slotExtendIter (I := I) (M := M) g sigma sigma m (C t))
      A BC hBC_nn hBC
    let BD : ℕ → ℝ := fun i => (Module.finrank ℝ E : ℝ) ^ m * B (i + 1)
    have hBD_nn : ∀ i, 0 ≤ BD i := fun i =>
      mul_nonneg (by positivity) (hB_nn (i + 1))
    have hBD : ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g (sigma + m)
          (((sigma + m) + 1) + i) x
          ((iteratedCovGrad (I := I) g (sigma + m) ((sigma + m) + 1) i
            (covGrad (I := I) (M := M) g (sigma + m) (sigma + m)
              (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)))).toSection x) ≤
          BD i := by
      intro i t ht x
      rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M)]
      exact slot_iter_bdd (I := I) (M := M) g sigma C A B hB m (i + 1) t ht x
    obtain ⟨cD, hcD_nn, hcD⟩ := shift_win_of_bdd (I := I) (M := M) g
      sigma m ((sigma + m) + 1)
      (fun t => covGrad (I := I) (M := M) g (sigma + m) (sigma + m)
        (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)))
      A BD hBD_nn hBD
    let BE : ℕ → ℝ := fun i =>
      (Module.finrank ℝ E : ℝ) ^ (m + 1) * B i
    have hBE_nn : ∀ i, 0 ≤ BE i := fun i =>
      mul_nonneg (by positivity) (hB_nn i)
    have hBE : ∀ i t, t ∈ A → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g ((sigma + m) + 1)
          (((sigma + m) + 1) + i) x
          ((iteratedCovGrad (I := I) g ((sigma + m) + 1) ((sigma + m) + 1) i
            (slotExtend (I := I) (M := M) g (sigma + m) (sigma + m)
              (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)))).toSection x) ≤
          BE i := by
      intro i t ht x
      change riemannianFiberNormSq (I := I) (M := M) g ((sigma + m) + 1)
          (((sigma + m) + 1) + i) x
          ((iteratedCovGrad (I := I) g ((sigma + m) + 1) ((sigma + m) + 1) i
            (slotExtend (I := I) (M := M) g (sigma + m) (sigma + m)
              (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ (m + 1) * B i
      have h := slot_iter_bdd (I := I) (M := M) g sigma C A B hB
        (m + 1) i t ht x
      simpa only [slotExtendIter, Nat.add_succ] using h
    obtain ⟨cE, hcE_nn, hcE⟩ := shift_win_of_bdd (I := I) (M := M) g
      sigma (m + 1) ((sigma + m) + 1)
      (fun t => slotExtend (I := I) (M := M) g (sigma + m) (sigma + m)
        (slotExtendIter (I := I) (M := M) g sigma sigma m (C t)))
      A BE hBE_nn hBE
    exact ⟨cC, cD, cE, hcC_nn, hcD_nn, hcE_nn, hcC, hcD, hcE⟩
  choose cC cD cE hcC_nn hcD_nn hcE_nn hcC hcD hcE using hwin
  exact slot_main_uniform (I := I) (M := M) g sigma n C A cC cD cE
    hcC_nn hcD_nn hcE_nn hcC hcD hcE

private theorem slot_main_bound (g : SmoothRiemannianMetric I M)
    (σ n : ℕ) (C : SmoothCcTensor g σ σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ V : SmoothCcTensor g 0 σ,
      |slotStage (I := I) (M := M) g σ 0 n C V -
        slotStage (I := I) (M := M) g σ n 0 C V| ≤
      K * ((∑ j ∈ Finset.range n,
          ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
        (∑ j ∈ Finset.range (n + 1),
          ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
  classical
  have hKEx : ∀ m : ℕ, ∃ Km : ℝ, 0 ≤ Km ∧
      ∀ (V : SmoothCcTensor g 0 σ), m < n →
        |slotStage (I := I) (M := M) g σ m (n - m) C V -
          slotStage (I := I) (M := M) g σ (m + 1) (n - (m + 1)) C V| ≤
        Km * ((∑ j ∈ Finset.range n,
            ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    intro m
    by_cases hm : m < n
    · obtain ⟨Km, hKm_nn, hKm⟩ :=
        slot_stage_bound (I := I) (M := M) g σ m (n - 1 - m) C
      refine ⟨Km, hKm_nn, fun V _ => ?_⟩
      have h := hKm V
      simpa only [show n - m = n - 1 - m + 1 from by omega,
        show n - (m + 1) = n - 1 - m from by omega,
        show m + (n - 1 - m) + 1 = n from by omega,
        show m + (n - 1 - m) + 2 = n + 1 from by omega] using h
    · exact ⟨0, le_rfl, fun _ hm' => absurd hm' hm⟩
  choose K hK_nn hK using hKEx
  refine ⟨∑ m ∈ Finset.range n, K m,
    Finset.sum_nonneg (fun m _ => hK_nn m), fun V => ?_⟩
  let H : ℕ → ℝ := fun m =>
    slotStage (I := I) (M := M) g σ m (n - m) C V
  have htele := sum_telescope H n
  have hH0 : H 0 = slotStage (I := I) (M := M) g σ 0 n C V := by
    simp only [H, Nat.sub_zero]
  have hHn : H n = slotStage (I := I) (M := M) g σ n 0 C V := by
    simp only [H, Nat.sub_self]
  have hstep : ∀ m ∈ Finset.range n,
      |H m - H (m + 1)| ≤
        K m * ((∑ j ∈ Finset.range n,
            ‖iteratedCovGrad (I := I) g 0 σ j V‖) *
          (∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 σ j V‖)) := by
    intro m hm
    exact hK m V (Finset.mem_range.mp hm)
  rw [← hH0, ← hHn, ← htele]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [← Finset.sum_mul]

theorem slot_iterL_pair (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (C₀ : SmoothCcTensor g (s + 1) (s + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : SmoothCcTensor g 0 s,
      |tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s
            (oneMinusConnLapSmoothIter (I := I) g 0 s n U)).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀
            (covGrad (I := I) (M := M) g 0 s U)).toFun -
        tensorL2Inner (I := I) (M := M) g 0 ((s + 1) + n)
          (iteratedCovGrad (I := I) g 0 (s + 1) n
            (covGrad (I := I) (M := M) g 0 s U)).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 ((s + 1) + n) ((s + 1) + n)
            (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) n C₀)
            (iteratedCovGrad (I := I) g 0 (s + 1) n
              (covGrad (I := I) (M := M) g 0 s U))).toFun| ≤
        K * ((∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 s j U‖) *
          (∑ j ∈ Finset.range (n + 2),
            ‖iteratedCovGrad (I := I) g 0 s j U‖)) := by
  classical
  obtain ⟨Km, hKm_nn, hKm⟩ :=
    slot_main_bound (I := I) (M := M) g (s + 1) n C₀
  obtain ⟨cZ, hcZ_nn, hcZ⟩ :=
    app_shift_win (I := I) (M := M) g s 1 (s + 1) C₀
  have hKEx : ∀ i : ℕ, ∃ Ki : ℝ, 0 ≤ Ki ∧
      ∀ (U : SmoothCcTensor g 0 s), i < n →
        |tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
            (pointwiseTensorCurv (I := I) (M := M) g s
              (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀
            (covGrad (I := I) (M := M) g 0 s U)).toFun| ≤
          Ki * ((∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) g 0 s j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖iteratedCovGrad (I := I) g 0 s j U‖)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨Ki, hKi_nn, hKi⟩ :=
        curv_iterL_pair_le (I := I) (M := M) g s s i (n - 1 - i)
          0 1 (n + 1) n (by omega) (by omega)
          (fun _ => 1) cZ (fun _ => zero_le_one) hcZ_nn
      refine ⟨Ki, hKi_nn, fun U _ => ?_⟩
      have hZwin : ∀ p,
          ‖iteratedCovGrad (I := I) g 0 (s + 1) p
            (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀
              (covGrad (I := I) (M := M) g 0 s U))‖ ≤
            cZ p * ∑ j ∈ Finset.range (p + 1 + 1),
              ‖iteratedCovGrad (I := I) g 0 s j U‖ := by
        intro p
        simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero] using hcZ U p
      have h := hKi U U
        (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀
          (covGrad (I := I) (M := M) g 0 s U))
        (fun p => jet_one_win (I := I) (M := M) g s 0 U p)
        hZwin
      rw [show n + 1 + 1 = n + 2 from by omega] at h
      exact le_trans h (le_of_eq (by ring))
    · exact ⟨0, le_rfl, fun _ hi' => absurd hi' hi⟩
  choose Ki hKi_nn hKi using hKEx
  refine ⟨Km + ∑ i ∈ Finset.range n, Ki i,
    add_nonneg hKm_nn (Finset.sum_nonneg fun i _ => hKi_nn i), fun U => ?_⟩
  let W : SmoothCcTensor g 0 (s + 1) :=
    covGrad (I := I) (M := M) g 0 s U
  let P : ℝ :=
    (∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g 0 s j U‖) *
      (∑ j ∈ Finset.range (n + 2),
        ‖iteratedCovGrad (I := I) g 0 s j U‖)
  have hsmall : ∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j W‖ ≤
      ∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g 0 s j U‖ := by
    change ∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j
        (iteratedCovGrad (I := I) g 0 s 1 U)‖ ≤ _
    simpa only [show n + 1 = n + 1 from rfl] using
      jet_shift_le (I := I) (M := M) g s 1 n U
  have hlarge : ∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j W‖ ≤
      ∑ j ∈ Finset.range (n + 2),
        ‖iteratedCovGrad (I := I) g 0 s j U‖ := by
    change ∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j
        (iteratedCovGrad (I := I) g 0 s 1 U)‖ ≤ _
    simpa only [show n + 1 + 1 = n + 2 by omega] using
      jet_shift_le (I := I) (M := M) g s 1 (n + 1) U
  have hmain : |slotStage (I := I) (M := M) g (s + 1) 0 n C₀ W -
      slotStage (I := I) (M := M) g (s + 1) n 0 C₀ W| ≤ Km * P := by
    refine le_trans (hKm W) ?_
    refine mul_le_mul_of_nonneg_left ?_ hKm_nn
    exact mul_le_mul hsmall hlarge
      (Finset.sum_nonneg fun j _ => norm_nonneg _)
      (Finset.sum_nonneg fun j _ => norm_nonneg _)
  have hcurv : |∑ i ∈ Finset.range n,
      tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
          (pointwiseTensorCurv (I := I) (M := M) g s
            (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀ W).toFun| ≤
      (∑ i ∈ Finset.range n, Ki i) * P := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun i hi => hKi i U (Finset.mem_range.mp hi))) ?_
    rw [← Finset.sum_mul]
  have hbase : tensorL2Inner (I := I) (M := M) g 0 (s + 1)
      (covGrad (I := I) (M := M) g 0 s
        (oneMinusConnLapSmoothIter (I := I) g 0 s n U)).toFun
      (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀ W).toFun =
      slotStage (I := I) (M := M) g (s + 1) 0 n C₀ W +
        ∑ i ∈ Finset.range n,
          tensorL2Inner (I := I) (M := M) g 0 (s + 1)
            (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
              (pointwiseTensorCurv (I := I) (M := M) g s
                (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
            (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀ W).toFun := by
    rw [covGrad_iterL (I := I) (M := M) g s n U,
      l2_add_left (I := I) (M := M) g (s + 1),
      l2_sum_left (I := I) (M := M) g (s + 1)]
    rfl
  have htop : slotStage (I := I) (M := M) g (s + 1) n 0 C₀ W =
      tensorL2Inner (I := I) (M := M) g 0 ((s + 1) + n)
        (iteratedCovGrad (I := I) g 0 (s + 1) n W).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((s + 1) + n) ((s + 1) + n)
          (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) n C₀)
          (iteratedCovGrad (I := I) g 0 (s + 1) n W)).toFun := by
    simp only [slotStage, slotEnergy, oneMinusConnLapSmoothIter_zero]
  rw [show covGrad (I := I) (M := M) g 0 s U = W from rfl, hbase, ← htop]
  have hsplit :
      slotStage (I := I) (M := M) g (s + 1) 0 n C₀ W +
          (∑ i ∈ Finset.range n,
            tensorL2Inner (I := I) (M := M) g 0 (s + 1)
              (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
                (pointwiseTensorCurv (I := I) (M := M) g s
                  (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
              (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀ W).toFun) -
          slotStage (I := I) (M := M) g (s + 1) n 0 C₀ W =
        (slotStage (I := I) (M := M) g (s + 1) 0 n C₀ W -
          slotStage (I := I) (M := M) g (s + 1) n 0 C₀ W) +
          ∑ i ∈ Finset.range n,
            tensorL2Inner (I := I) (M := M) g 0 (s + 1)
              (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
                (pointwiseTensorCurv (I := I) (M := M) g s
                  (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
              (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) C₀ W).toFun := by
    ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  exact le_trans (add_le_add hmain hcurv) (le_of_eq (by ring))

theorem slot_iterL_uniform (g : SmoothRiemannianMetric I M) (s n : ℕ)
    {α : Type*} (C : α → SmoothCcTensor g (s + 1) (s + 1)) (A : Set α)
    (B : ℕ → ℝ) (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (s + 1) ((s + 1) + i) x
        ((iteratedCovGrad (I := I) g (s + 1) (s + 1) i (C t)).toSection x) ≤ B i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, t ∈ A → ∀ U : SmoothCcTensor g 0 s,
      |tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s
            (oneMinusConnLapSmoothIter (I := I) g 0 s n U)).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t)
            (covGrad (I := I) (M := M) g 0 s U)).toFun -
        tensorL2Inner (I := I) (M := M) g 0 ((s + 1) + n)
          (iteratedCovGrad (I := I) g 0 (s + 1) n
            (covGrad (I := I) (M := M) g 0 s U)).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 ((s + 1) + n) ((s + 1) + n)
            (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) n (C t))
            (iteratedCovGrad (I := I) g 0 (s + 1) n
              (covGrad (I := I) (M := M) g 0 s U))).toFun| ≤
        K * ((∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) g 0 s j U‖) *
          (∑ j ∈ Finset.range (n + 2),
            ‖iteratedCovGrad (I := I) g 0 s j U‖)) := by
  classical
  obtain ⟨Km, hKm_nn, hKm⟩ :=
    slot_main_bdd (I := I) (M := M) g (s + 1) n C A B hB_nn hB
  obtain ⟨cZ, hcZ_nn, hcZ⟩ :=
    shift_win_of_bdd (I := I) (M := M) g s 1 (s + 1) C A B hB_nn hB
  have hKEx : ∀ i : ℕ, ∃ Ki : ℝ, 0 ≤ Ki ∧
      ∀ t, t ∈ A → ∀ (U : SmoothCcTensor g 0 s), i < n →
        |tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
            (pointwiseTensorCurv (I := I) (M := M) g s
              (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
          (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t)
            (covGrad (I := I) (M := M) g 0 s U)).toFun| ≤
          Ki * ((∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) g 0 s j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖iteratedCovGrad (I := I) g 0 s j U‖)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨Ki, hKi_nn, hKi⟩ :=
        curv_iterL_pair_le (I := I) (M := M) g s s i (n - 1 - i)
          0 1 (n + 1) n (by omega) (by omega)
          (fun _ => 1) cZ (fun _ => zero_le_one) hcZ_nn
      refine ⟨Ki, hKi_nn, fun t ht U _ => ?_⟩
      have hZwin : ∀ p,
          ‖iteratedCovGrad (I := I) g 0 (s + 1) p
            (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t)
              (covGrad (I := I) (M := M) g 0 s U))‖ ≤
            cZ p * ∑ j ∈ Finset.range (p + 1 + 1),
              ‖iteratedCovGrad (I := I) g 0 s j U‖ := by
        intro p
        simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero] using hcZ t ht U p
      have h := hKi U U
        (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t)
          (covGrad (I := I) (M := M) g 0 s U))
        (fun p => jet_one_win (I := I) (M := M) g s 0 U p) hZwin
      rw [show n + 1 + 1 = n + 2 from by omega] at h
      exact le_trans h (le_of_eq (by ring))
    · exact ⟨0, le_rfl, fun _ _ _ hi' => absurd hi' hi⟩
  choose Ki hKi_nn hKi using hKEx
  refine ⟨Km + ∑ i ∈ Finset.range n, Ki i,
    add_nonneg hKm_nn (Finset.sum_nonneg fun i _ => hKi_nn i),
    fun t ht U => ?_⟩
  let W : SmoothCcTensor g 0 (s + 1) :=
    covGrad (I := I) (M := M) g 0 s U
  let P : ℝ :=
    (∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g 0 s j U‖) *
      (∑ j ∈ Finset.range (n + 2),
        ‖iteratedCovGrad (I := I) g 0 s j U‖)
  have hsmall : ∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j W‖ ≤
      ∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g 0 s j U‖ := by
    change ∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j
        (iteratedCovGrad (I := I) g 0 s 1 U)‖ ≤ _
    simpa only [show n + 1 = n + 1 from rfl] using
      jet_shift_le (I := I) (M := M) g s 1 n U
  have hlarge : ∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j W‖ ≤
      ∑ j ∈ Finset.range (n + 2),
        ‖iteratedCovGrad (I := I) g 0 s j U‖ := by
    change ∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j
        (iteratedCovGrad (I := I) g 0 s 1 U)‖ ≤ _
    simpa only [show n + 1 + 1 = n + 2 by omega] using
      jet_shift_le (I := I) (M := M) g s 1 (n + 1) U
  have hmain : |slotStage (I := I) (M := M) g (s + 1) 0 n (C t) W -
      slotStage (I := I) (M := M) g (s + 1) n 0 (C t) W| ≤ Km * P := by
    refine le_trans (hKm t ht W) ?_
    refine mul_le_mul_of_nonneg_left ?_ hKm_nn
    exact mul_le_mul hsmall hlarge
      (Finset.sum_nonneg fun j _ => norm_nonneg _)
      (Finset.sum_nonneg fun j _ => norm_nonneg _)
  have hcurv : |∑ i ∈ Finset.range n,
      tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
          (pointwiseTensorCurv (I := I) (M := M) g s
            (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t) W).toFun| ≤
      (∑ i ∈ Finset.range n, Ki i) * P := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (fun i hi => hKi i t ht U (Finset.mem_range.mp hi))) ?_
    rw [← Finset.sum_mul]
  have hbase : tensorL2Inner (I := I) (M := M) g 0 (s + 1)
      (covGrad (I := I) (M := M) g 0 s
        (oneMinusConnLapSmoothIter (I := I) g 0 s n U)).toFun
      (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t) W).toFun =
      slotStage (I := I) (M := M) g (s + 1) 0 n (C t) W +
        ∑ i ∈ Finset.range n,
          tensorL2Inner (I := I) (M := M) g 0 (s + 1)
            (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
              (pointwiseTensorCurv (I := I) (M := M) g s
                (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
            (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t) W).toFun := by
    rw [covGrad_iterL (I := I) (M := M) g s n U,
      l2_add_left (I := I) (M := M) g (s + 1),
      l2_sum_left (I := I) (M := M) g (s + 1)]
    rfl
  have htop : slotStage (I := I) (M := M) g (s + 1) n 0 (C t) W =
      tensorL2Inner (I := I) (M := M) g 0 ((s + 1) + n)
        (iteratedCovGrad (I := I) g 0 (s + 1) n W).toFun
        (ccOperatorFieldComp (I := I) (M := M) g 0 ((s + 1) + n) ((s + 1) + n)
          (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) n (C t))
          (iteratedCovGrad (I := I) g 0 (s + 1) n W)).toFun := by
    simp only [slotStage, slotEnergy, oneMinusConnLapSmoothIter_zero]
  rw [show covGrad (I := I) (M := M) g 0 s U = W from rfl, hbase, ← htop]
  have hsplit :
      slotStage (I := I) (M := M) g (s + 1) 0 n (C t) W +
          (∑ i ∈ Finset.range n,
            tensorL2Inner (I := I) (M := M) g 0 (s + 1)
              (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
                (pointwiseTensorCurv (I := I) (M := M) g s
                  (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
              (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t) W).toFun) -
          slotStage (I := I) (M := M) g (s + 1) n 0 (C t) W =
        (slotStage (I := I) (M := M) g (s + 1) 0 n (C t) W -
          slotStage (I := I) (M := M) g (s + 1) n 0 (C t) W) +
          ∑ i ∈ Finset.range n,
            tensorL2Inner (I := I) (M := M) g 0 (s + 1)
              (oneMinusConnLapSmoothIter (I := I) g 0 (s + 1) i
                (pointwiseTensorCurv (I := I) (M := M) g s
                  (oneMinusConnLapSmoothIter (I := I) g 0 s (n - 1 - i) U))).toFun
              (ccOperatorFieldComp (I := I) (M := M) g 0 (s + 1) (s + 1) (C t) W).toFun := by
    ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  exact le_trans (add_le_add hmain hcurv) (le_of_eq (by ring))

end Spectral
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Pairing/SlotTransport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/SlotExtension/IteratedInsertion.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

private local instance slotIterTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance slotIterTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance slotIterTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance slotIterTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem slotExtIter_apply (g : SmoothRiemannianMetric I M) (s w : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (A : Tensor0SSpace ((s + 1) + w) I x) :
    (show Tensor0SSpace ((s + 1) + w) I x →L[ℝ]
        Tensor0SSpace ((s + 1) + w) I x from
      (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) w
        (endoSlotZeroCcTensor (I := I) (M := M) g s Λ)).toSection x) A =
      slotInsertEndoFib (I := I) (M := M) ((s + 1) + w) ⟨w, by omega⟩ x (Λ x) A := by
  induction w with
  | zero =>
      rfl
  | succ w ih =>
      change slotExtendPointwise (I := I) (M := M) ((s + 1) + w) ((s + 1) + w) x
          (show Tensor0SSpace ((s + 1) + w) I x →L[ℝ]
              Tensor0SSpace ((s + 1) + w) I x from
            (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) w
              (endoSlotZeroCcTensor (I := I) (M := M) g s Λ)).toSection x) A = _
      change _ =
        (slotInsertEndoFib (I := I) (M := M) (((s + 1) + w) + 1)
          (⟨w, by omega⟩ : Fin ((s + 1) + w)).succ x (Λ x)) A
      rw [slotInsertEndoFib_succ (I := I) (M := M) ((s + 1) + w)
        ⟨w, by omega⟩ x (Λ x)]
      apply Tensor0SSpace.toModel_injective
      refine ContinuousMultilinearMap.ext (fun m => ?_)
      rw [show m = Fin.cons (m 0) (Matrix.vecTail m) from (Fin.cons_self_tail m).symm]
      rw [slotExtendFib_apply_eval (I := I) (M := M) ((s + 1) + w) ((s + 1) + w),
        slotExtendFib_apply_eval (I := I) (M := M) ((s + 1) + w) ((s + 1) + w)]
      rw [ih]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem app_slotExt_apply (g : SmoothRiemannianMetric I M) (s w : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (W : SmoothCcTensor g 0 ((s + 1) + w)) (x : M) (d : Tensor0SSpace 0 I x) :
    (ccOperatorFieldComp (I := I) (M := M) g 0 ((s + 1) + w) ((s + 1) + w)
      (slotExtendIter (I := I) (M := M) g (s + 1) (s + 1) w
        (endoSlotZeroCcTensor (I := I) (M := M) g s Λ)) W).toSection x d =
      slotInsertEndoFib (I := I) (M := M) ((s + 1) + w) ⟨w, by omega⟩ x (Λ x)
        (W.toSection x d) := by
  rw [operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
  exact slotExtIter_apply (I := I) (M := M) g s w Λ x (W.toSection x d)

end Spectral
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/SlotExtension/IteratedInsertion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/MetricComparisonEndomorphism.lean ======
section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.TensorMultilinear (contMDiffAt_section_apply contMDiff_section_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance sharpFlatTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance sharpFlatTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance sharpFlatTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance sharpFlatTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem sharpFlatEndo_eval (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) g₀ g₁).toSection x) om) w =
      cotangentToDual (I := I) om (metricComparisonEndomorphism (I := I) g₀ g₁ x w) := by
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om) from rfl]
  rw [cotangentToDual_g0FlatCLM]
  have h₁ : ∀ v : TangentSpace I x,
      g₁.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x w) v =
        g₀.inner x w v := by
    intro v
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner,
      cotangentToDualLinear_apply, cotangentToDual_g0FlatCLM]
  rw [show cotangentToDual (I := I) (x := x) om
        (metricComparisonEndomorphism (I := I) g₀ g₁ x w) =
      g₁.inner x (inverseMetricSharpFib (I := I) g₁ x om)
        (metricComparisonEndomorphism (I := I) g₀ g₁ x w) by
      rw [inverseMetricSharpFib_inner]
      rfl]
  rw [g₁.symm, h₁]
  exact g₀.symm x _ _

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/MetricComparisonEndomorphism.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Metric/CometricTraceRetag.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurck

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance traceRetagTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance traceRetagTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance traceRetagTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance traceRetagTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem trace_slot_flat (q h : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    cometricDoubleTraceFib (I := I) h 0 x D =
      cometricDoubleTraceFib (I := I) q 0 x
        (slotExtendPointwise (I := I) (M := M) 1 1 x
          ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D) := by
  classical
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  beta_reduce
  rw [cometricDoubleTraceFib_toModel (I := I) h 0 x D]
  rw [modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) h x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) h x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel D) mm]
  rw [cometricDoubleTraceFib_toModel (I := I) q 0 x]
  rw [modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) q x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) q x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel
      (slotExtendPointwise (I := I) (M := M) 1 1 x
        ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D)) mm]
  have hslot : ∀ a : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel
          (slotExtendPointwise (I := I) (M := M) 1 1 x
            ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x)) mm)) =
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) h x
                (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))) mm)) := by
    intro a
    rw [slotExtendFib_apply_eval]
    rw [ContinuousLinearMap.comp_apply, g0FlatCLM_apply]
    change q.inner x
        (inverseMetricSharpFib (I := I) h x
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D
            (smoothOrthoFrame (I := I) q x a x)))
        (smoothOrthoFrame (I := I) q x a x) = _
    rw [q.symm x]
    rw [← cotangentToDual_g0FlatCLM (I := I) q x
      (smoothOrthoFrame (I := I) q x a x)]
    rw [← cotangentToDualLinear_apply]
    rw [← inverseMetricSharpFib_inner (I := I) h x
      (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))]
    rw [h.symm x]
    rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_apply]
    change Tensor0SSpace.eval
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D
          (smoothOrthoFrame (I := I) q x a x))
        (fun _ => inverseMetricSharpFib (I := I) h x
          (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) = _
    rw [TensorMultilinear.tensor0S_curry_apply_eval]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [Finset.sum_congr rfl (fun a _ => hslot a)]
  have horthH : ∀ i j : Fin (Module.finrank ℝ E),
      h.inner x (smoothOrthoFrame (I := I) h x i x)
        (smoothOrthoFrame (I := I) h x j x) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) h x i j
  have hF : ∀ a : Fin (Module.finrank ℝ E),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) h x
            (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) =
        ∑ c : Fin (Module.finrank ℝ E),
          q.inner x (smoothOrthoFrame (I := I) q x a x)
              (smoothOrthoFrame (I := I) h x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x) := by
    intro a
    have hexp := orthonormal_tangent_expansion (I := I) (M := M) h x
      (fun c => smoothOrthoFrame (I := I) h x c x) horthH
      (inverseMetricSharpFib (I := I) h x
        (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))
    calc
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) h x
            (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) =
          ∑ c : Fin (Module.finrank ℝ E),
            h.inner x (smoothOrthoFrame (I := I) h x c x)
                (inverseMetricSharpFib (I := I) h x
                  (g0FlatCLM (I := I) q x
                    (smoothOrthoFrame (I := I) q x a x))) •
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x) := by
        simpa only [map_sum, map_smul] using congrArg
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) hexp.symm
      _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        rw [h.symm x, inverseMetricSharpFib_inner, cotangentToDualLinear_apply,
          cotangentToDual_g0FlatCLM]
  have horthQ : ∀ i j : Fin (Module.finrank ℝ E),
      q.inner x (smoothOrthoFrame (I := I) q x i x)
        (smoothOrthoFrame (I := I) q x j x) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) q x i j
  have hQexp : ∀ c : Fin (Module.finrank ℝ E),
      (∑ a : Fin (Module.finrank ℝ E),
          q.inner x (smoothOrthoFrame (I := I) q x a x)
              (smoothOrthoFrame (I := I) h x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x)) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) h x c x) := by
    intro c
    simpa only [map_sum, map_smul] using congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (orthonormal_tangent_expansion (I := I) (M := M) q x
          (fun a => smoothOrthoFrame (I := I) q x a x) horthQ
          (smoothOrthoFrame (I := I) h x c x))
  symm
  calc
    (∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) h x
                (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))) mm))) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        q.inner x (smoothOrthoFrame (I := I) q x a x)
            (smoothOrthoFrame (I := I) h x c x) *
          Tensor0SSpace.toModel D
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) q x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hF a]
        change (((Tensor0SSpace.toModel D).curryLeft
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))).curryLeft
              (∑ c : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) •
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) h x c x))) mm = _
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        rfl
    _ = ∑ c : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        q.inner x (smoothOrthoFrame (I := I) q x a x)
            (smoothOrthoFrame (I := I) h x c x) *
          Tensor0SSpace.toModel D
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) q x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm)) :=
      Finset.sum_comm
    _ = ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x)) mm)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlin :
            Tensor0SSpace.toModel D
                (Fin.cons
                  (∑ a : Fin (Module.finrank ℝ E),
                    q.inner x (smoothOrthoFrame (I := I) q x a x)
                        (smoothOrthoFrame (I := I) h x c x) •
                      tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) q x a x))
                  (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) h x c x)) mm)) =
              ∑ a : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) *
                  Tensor0SSpace.toModel D
                    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) q x a x))
                      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) h x c x)) mm)) := by
          change ((Tensor0SSpace.toModel D).curryLeft
              (∑ a : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) •
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) q x a x)))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm) = _
          rw [map_sum, sum_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, smul_apply, smul_eq_mul]
          rfl
        rw [← hlin, hQexp c]

end DeTurck
end Spectral
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/Metric/CometricTraceRetag.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/TameBound.lean ======
section

open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance scalarTameTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance scalarTameTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance scalarTameTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance scalarTameTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

noncomputable def traceCast
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 2 0 :=
  SmoothCcTensor.retagEquiv h q 2 0
    (cometricDoubleTraceField (I := I) h 0)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem trace_retag_eq
    (q h : SmoothRiemannianMetric I M) :
    traceCast (I := I) q h =
      ccOperatorFieldComp (I := I) (M := M) q 2 2 0
        (cometricDoubleTraceField (I := I) q 0)
        (slotExtend (I := I) (M := M) q 1 1
          (sharpFlatEndoCc (I := I) q h)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [traceCast, SmoothCcTensor.retag_toSection,
    operatorFieldComposition_toSection, cometricDoubleTraceField_toSection,
    slotExtend_toSection, sharpFlatEndoCc_toSection,
    ContinuousLinearMap.comp_apply]
  exact trace_slot_flat (I := I) q h x D

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceCast_self (q : SmoothRiemannianMetric I M) :
    traceCast (I := I) q q = cometricDoubleTraceField (I := I) q 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceCast, SmoothCcTensor.retag_toSection]

noncomputable def scalarFluxCoeff
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 1 1 :=
  sharpFlatEndoCc (I := I) q h - sharpFlatEndoCc (I := I) q q

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem scalarFlux_eval (q h : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (scalarFluxCoeff (I := I) q h).toSection x) om) w =
      cotangentToDual (I := I) om
        (metricComparisonDifferenceEndomorphism (I := I) q h x w) := by
  rw [scalarFluxCoeff, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply]
  rw [show cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) q h).toSection x om) -
          (show Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) q q).toSection x om)) w =
      cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) q h).toSection x om)) w -
        cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x from
            (sharpFlatEndoCc (I := I) q q).toSection x om)) w from by
    rw [← cotangentToDualLinear_apply, map_sub, LinearMap.sub_apply,
      cotangentToDualLinear_apply, cotangentToDualLinear_apply]]
  rw [sharpFlatEndo_eval (I := I) (M := M),
    sharpFlatEndo_eval (I := I) (M := M)]
  rw [metricComparisonEndomorphism_eq_diff_add_id (I := I) q h x w]
  have hself : metricComparisonEndomorphism (I := I) q q x w = w := by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]
  rw [hself, map_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cc_flux_slot (q h : SmoothRiemannianMetric I M)
    (A : SmoothCcTensor q 0 1) :
    operatorFieldApply (I := I) (M := M) q 1 1 (scalarFluxCoeff (I := I) q h) A =
      operatorFieldApply (I := I) (M := M) q 1 1
        (endoSlotZeroCcTensor (I := I) (M := M) q 0
          (metricComparisonDifferenceEndomorphismField (I := I) q h)) A := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 0 1 x
  intro z
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [operatorFieldApplication_toSection, operatorFieldApplication_toSection, slotInsertEndoCc_toSection]
  change cotangentToDual (I := I)
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (scalarFluxCoeff (I := I) q h).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          A.toSection x) z)) w =
    cotangentToDual (I := I)
      (slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonDifferenceEndomorphism (I := I) q h x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
          A.toSection x) z)) w
  rw [scalarFlux_eval (I := I) (M := M),
    cotangent_slot_apply (I := I) (M := M)]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem cc_top_pair
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ)
    (n : ℕ) (U : SmoothCcTensor q 0 0) :
    -tensorL2Inner (I := I) (M := M) q 0 (0 + n + 1)
        (iteratedCovGrad (I := I) q 0 0 (n + 1) U).toFun
        (operatorFieldApply (I := I) (M := M) q (0 + n + 1) (0 + n + 1)
          (endoSlotZeroCcTensor (I := I) (M := M) q (0 + n)
            (metricComparisonDifferenceEndomorphismField (I := I) q h))
          (iteratedCovGrad (I := I) q 0 0 (n + 1) U)).toFun ≤
      (δ / (1 - δ)) *
        ‖SmoothCcTensor.toL2
          (iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 := by
  let A : SmoothCcTensor q 0 (0 + n + 1) :=
    iteratedCovGrad (I := I) q 0 0 (n + 1) U
  let B : SmoothCcTensor q 0 (0 + n + 1) :=
    operatorFieldApply (I := I) (M := M) q (0 + n + 1) (0 + n + 1)
      (endoSlotZeroCcTensor (I := I) (M := M) q (0 + n)
        (metricComparisonDifferenceEndomorphismField (I := I) q h)) A
  have hBfun (x : M) :
      B.toFun x = TensorRSSpace.toModel
        (gInvDiffSlotApplied (I := I) q h (0 + n) x (A.toSection x)) := by
    rfl
  have hWS_int : MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) q 0 (0 + n + 1) x
        (TensorRSSpace.toModel (A.toSection x))
        (-TensorRSSpace.toModel
          (gInvDiffSlotApplied (I := I) q h (0 + n) x (A.toSection x))))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) q) := by
    have hcross := SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) A B
    have heq :
        (fun x => tensorInnerPointwise (I := I) (M := M) q 0 (0 + n + 1) x
          (TensorRSSpace.toModel (A.toSection x))
          (-TensorRSSpace.toModel
            (gInvDiffSlotApplied (I := I) q h (0 + n) x (A.toSection x)))) =
          (fun x => -tensorInnerPointwise (I := I) (M := M) q 0 (0 + n + 1) x
            (A.toFun x) (B.toFun x)) := by
      funext x
      rw [← SmoothCcTensor.toFun_apply A x, ← hBfun x]
      rw [show -B.toFun x = (-1 : ℝ) • B.toFun x from
        (neg_one_smul ℝ (B.toFun x)).symm,
        tensorInnerPointwise_smul_right]
      ring
    rw [heq]
    exact hcross.neg
  have hWW_int : MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) q 0 (0 + n + 1) x
        (TensorRSSpace.toModel (A.toSection x))
        (TensorRSSpace.toModel (A.toSection x)))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) q) := by
    simpa only [SmoothCcTensor.toFun_apply] using
      (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) A A)
  have hneg := neg_gInvDiffSlot_le (I := I) (M := M)
    q h k htie hδ_lt hδ_nn hδ (0 + n) (fun x => A.toSection x) hWS_int hWW_int
  have hAfun :
      (fun x => TensorRSSpace.toModel (A.toSection x)) = A.toFun := rfl
  have hnegfun :
      (fun x => -TensorRSSpace.toModel
        (gInvDiffSlotApplied (I := I) q h (0 + n) x (A.toSection x))) = -B.toFun := by
    funext x
    rw [Pi.neg_apply, hBfun]
  rw [hAfun, hnegfun] at hneg
  have hminus :
      tensorL2Inner (I := I) (M := M) q 0 (0 + n + 1) A.toFun (-B.toFun) =
        -tensorL2Inner (I := I) (M := M) q 0 (0 + n + 1) A.toFun B.toFun := by
    rw [show -B.toFun = (-1 : ℝ) • B.toFun from
      (neg_one_smul ℝ B.toFun).symm,
      tensorL2Inner_smul_right]
    ring
  have hnorm :
      tensorL2Inner (I := I) (M := M) q 0 (0 + n + 1) A.toFun A.toFun =
        ‖SmoothCcTensor.toL2 A‖ ^ 2 := by
    have hAA : tensorL2Inner (I := I) (M := M) q 0 (0 + n + 1) A.toFun A.toFun =
        (⟪A, A⟫_ℝ : ℝ) :=
      (SmoothCcTensor.inner_def (I := I) (M := M) A A).symm
    rw [hAA, real_inner_self_eq_norm_sq, SmoothCcTensor.norm_toL2]
  rw [hminus, hnorm] at hneg
  change -tensorL2Inner (I := I) (M := M) q 0 (0 + n + 1) A.toFun B.toFun ≤
    (δ / (1 - δ)) * ‖SmoothCcTensor.toL2 A‖ ^ 2
  exact hneg

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem cc_last_pair
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ)
    (n : ℕ) (U : SmoothCcTensor q 0 0) :
    -tensorL2Inner (I := I) (M := M) q 0 (1 + n)
        (castCcTensorRank (I := I) (M := M) q 0
          (by omega : 0 + (n + 1) = 1 + n)
          (iteratedCovGrad (I := I) q 0 0 (n + 1) U)).toFun
        (ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
          (slotExtendIter (I := I) (M := M) q 1 1 n
            (endoSlotZeroCcTensor (I := I) (M := M) q 0
              (metricComparisonDifferenceEndomorphismField (I := I) q h)))
          (castCcTensorRank (I := I) (M := M) q 0
            (by omega : 0 + (n + 1) = 1 + n)
            (iteratedCovGrad (I := I) q 0 0 (n + 1) U))).toFun ≤
      (δ / (1 - δ)) *
        ‖SmoothCcTensor.toL2
          (castCcTensorRank (I := I) (M := M) q 0
            (by omega : 0 + (n + 1) = 1 + n)
            (iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ ^ 2 := by
  let A : SmoothCcTensor q 0 (1 + n) :=
    castCcTensorRank (I := I) (M := M) q 0
      (by omega : 0 + (n + 1) = 1 + n)
      (iteratedCovGrad (I := I) q 0 0 (n + 1) U)
  let B : SmoothCcTensor q 0 (1 + n) :=
    ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
      (slotExtendIter (I := I) (M := M) q 1 1 n
        (endoSlotZeroCcTensor (I := I) (M := M) q 0
          (metricComparisonDifferenceEndomorphismField (I := I) q h))) A
  have hBsec (x : M) :
      B.toSection x = gInvDiffSlotAt (I := I) q h (1 + n) ⟨n, by omega⟩ x
        (A.toSection x) := by
    apply tensorRSSpace_ext 0 (1 + n) x
    intro d
    dsimp only [B]
    rw [app_slotExt_apply (I := I) (M := M)]
    rfl
  have hBfun (x : M) :
      B.toFun x = TensorRSSpace.toModel
        (gInvDiffSlotAt (I := I) q h (1 + n) ⟨n, by omega⟩ x
          (A.toSection x)) := by
    rw [SmoothCcTensor.toFun_apply, hBsec]
  have hWS_int : MeasureTheory.Integrable
      (fun x ↦ tensorInnerPointwise (I := I) (M := M) q 0 (1 + n) x
        (TensorRSSpace.toModel (A.toSection x))
        (-TensorRSSpace.toModel
          (gInvDiffSlotAt (I := I) q h (1 + n) ⟨n, by omega⟩ x
            (A.toSection x))))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) q) := by
    have hcross := SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) A B
    have heq :
        (fun x ↦ tensorInnerPointwise (I := I) (M := M) q 0 (1 + n) x
          (TensorRSSpace.toModel (A.toSection x))
          (-TensorRSSpace.toModel
            (gInvDiffSlotAt (I := I) q h (1 + n) ⟨n, by omega⟩ x
              (A.toSection x)))) =
          (fun x ↦ -tensorInnerPointwise (I := I) (M := M) q 0 (1 + n) x
            (A.toFun x) (B.toFun x)) := by
      funext x
      rw [← SmoothCcTensor.toFun_apply A x, ← hBfun x]
      rw [show -B.toFun x = (-1 : ℝ) • B.toFun x from
        (neg_one_smul ℝ (B.toFun x)).symm,
        tensorInnerPointwise_smul_right]
      ring
    rw [heq]
    exact hcross.neg
  have hWW_int : MeasureTheory.Integrable
      (fun x ↦ tensorInnerPointwise (I := I) (M := M) q 0 (1 + n) x
        (TensorRSSpace.toModel (A.toSection x))
        (TensorRSSpace.toModel (A.toSection x)))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) q) := by
    simpa only [SmoothCcTensor.toFun_apply] using
      (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) A A)
  have hneg := negSlotAtL2_le (I := I) (M := M)
    q h k htie hδ_lt hδ_nn hδ (1 + n) ⟨n, by omega⟩
      (fun x ↦ A.toSection x) hWS_int hWW_int
  have hAfun :
      (fun x ↦ TensorRSSpace.toModel (A.toSection x)) = A.toFun := rfl
  have hnegfun :
      (fun x ↦ -TensorRSSpace.toModel
        (gInvDiffSlotAt (I := I) q h (1 + n) ⟨n, by omega⟩ x
          (A.toSection x))) = -B.toFun := by
    funext x
    rw [Pi.neg_apply, hBfun]
  rw [hAfun, hnegfun] at hneg
  have hminus :
      tensorL2Inner (I := I) (M := M) q 0 (1 + n) A.toFun (-B.toFun) =
        -tensorL2Inner (I := I) (M := M) q 0 (1 + n) A.toFun B.toFun := by
    rw [show -B.toFun = (-1 : ℝ) • B.toFun from
      (neg_one_smul ℝ B.toFun).symm,
      tensorL2Inner_smul_right]
    ring
  have hnorm :
      tensorL2Inner (I := I) (M := M) q 0 (1 + n) A.toFun A.toFun =
        ‖SmoothCcTensor.toL2 A‖ ^ 2 := by
    have hAA : tensorL2Inner (I := I) (M := M) q 0 (1 + n) A.toFun A.toFun =
        (⟪A, A⟫_ℝ : ℝ) :=
      (SmoothCcTensor.inner_def (I := I) (M := M) A A).symm
    rw [hAA, real_inner_self_eq_norm_sq, SmoothCcTensor.norm_toL2]
  rw [hminus, hnorm] at hneg
  simpa only [A, B] using hneg

noncomputable def scalarTraceCoeff
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 2 0 :=
  traceCast (I := I) q h - cometricDoubleTraceField (I := I) q 0

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem scalar_trace_factor
    (q h : SmoothRiemannianMetric I M) :
    scalarTraceCoeff (I := I) q h =
      ccOperatorFieldComp (I := I) (M := M) q 2 2 0
        (cometricDoubleTraceField (I := I) q 0)
        (slotExtend (I := I) (M := M) q 1 1
          (scalarFluxCoeff (I := I) q h)) := by
  rw [scalarTraceCoeff, scalarFluxCoeff, slotExtend_sub, ccOperatorFieldComp_sub_right]
  rw [← trace_retag_eq (I := I) (M := M) q h,
    ← trace_retag_eq (I := I) (M := M) q q, traceCast_self]

omit [SigmaCompactSpace M] in
theorem scalar_flux_split
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) :
    operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
        (iteratedCovGrad (I := I) q 0 0 2 U) =
      covDivergence (I := I) (M := M) q 0
          (operatorFieldApply (I := I) (M := M) q 1 1
            (scalarFluxCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)) -
        operatorFieldApply (I := I) (M := M) q 1 0
          (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
            (cometricDoubleTraceField (I := I) q 0)
            (covGrad (I := I) (M := M) q 1 1
              (scalarFluxCoeff (I := I) q h)))
          (iteratedCovGrad (I := I) q 0 0 1 U) := by
  have htwo :
      covGrad (I := I) (M := M) q 0 1
          (iteratedCovGrad (I := I) q 0 0 1 U) =
        iteratedCovGrad (I := I) q 0 0 2 U := by
    exact (iteratedCovGrad_succ (I := I) q 0 0 1 U).symm
  have hdiv := covDiv_operatorFieldApply (I := I) (M := M) q
    (scalarFluxCoeff (I := I) q h)
    (iteratedCovGrad (I := I) q 0 0 1 U)
  rw [htwo] at hdiv
  rw [scalar_trace_factor, hdiv]
  abel

theorem cc_pair_split
    (q h : SmoothRiemannianMetric I M) (X U : SmoothCcTensor q 0 0) :
    tensorL2Inner (I := I) (M := M) q 0 0
        X.toFun
        (operatorFieldApply (I := I) (M := M) q 2 0
          (scalarTraceCoeff (I := I) q h)
          (iteratedCovGrad (I := I) q 0 0 2 U)).toFun =
      -tensorL2Inner (I := I) (M := M) q 0 1
          (covGrad (I := I) (M := M) q 0 0
            X).toFun
          (operatorFieldApply (I := I) (M := M) q 1 1
            (endoSlotZeroCcTensor (I := I) (M := M) q 0
              (metricComparisonDifferenceEndomorphismField (I := I) q h))
            (iteratedCovGrad (I := I) q 0 0 1 U)).toFun -
        tensorL2Inner (I := I) (M := M) q 0 0
          X.toFun
          (operatorFieldApply (I := I) (M := M) q 1 0
            (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
              (cometricDoubleTraceField (I := I) q 0)
              (covGrad (I := I) (M := M) q 1 1
                (scalarFluxCoeff (I := I) q h)))
            (iteratedCovGrad (I := I) q 0 0 1 U)).toFun := by
  let B₀ : SmoothCcTensor q 0 1 :=
    operatorFieldApply (I := I) (M := M) q 1 1
      (scalarFluxCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 1 U)
  let B : SmoothCcTensor q 0 1 :=
    operatorFieldApply (I := I) (M := M) q 1 1
      (endoSlotZeroCcTensor (I := I) (M := M) q 0
        (metricComparisonDifferenceEndomorphismField (I := I) q h))
      (iteratedCovGrad (I := I) q 0 0 1 U)
  let D : SmoothCcTensor q 0 0 :=
    operatorFieldApply (I := I) (M := M) q 1 0
      (ccOperatorFieldComp (I := I) (M := M) q 1 2 0
        (cometricDoubleTraceField (I := I) q 0)
        (covGrad (I := I) (M := M) q 1 1
          (scalarFluxCoeff (I := I) q h)))
      (iteratedCovGrad (I := I) q 0 0 1 U)
  have hB : B₀ = B := by
    exact cc_flux_slot (I := I) (M := M) q h
      (iteratedCovGrad (I := I) q 0 0 1 U)
  have hgreen :
      tensorL2Inner (I := I) (M := M) q 0 1
          (covGrad (I := I) (M := M) q 0 0 X).toFun B₀.toFun =
        -tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (covDivergence (I := I) (M := M) q 0 B₀).toFun := by
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) q 0 X B₀
  have hsub :
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (covDivergence (I := I) (M := M) q 0 B₀ - D).toFun =
        tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
            (covDivergence (I := I) (M := M) q 0 B₀).toFun -
          tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun := by
    calc
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (covDivergence (I := I) (M := M) q 0 B₀ - D).toFun =
          (⟪X, covDivergence (I := I) (M := M) q 0 B₀ - D⟫_ℝ : ℝ) :=
        (SmoothCcTensor.inner_def (I := I) (M := M) X
          (covDivergence (I := I) (M := M) q 0 B₀ - D)).symm
      _ = (⟪X, covDivergence (I := I) (M := M) q 0 B₀⟫_ℝ : ℝ) -
          (⟪X, D⟫_ℝ : ℝ) := by rw [inner_sub_right]
      _ = tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
            (covDivergence (I := I) (M := M) q 0 B₀).toFun -
          tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun := by
        rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rw [scalar_flux_split (I := I) (M := M) q h U]
  change tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
      (covDivergence (I := I) (M := M) q 0 B₀ - D).toFun = _
  rw [hsub]
  change tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
        (covDivergence (I := I) (M := M) q 0 B₀).toFun -
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun =
    -tensorL2Inner (I := I) (M := M) q 0 1
        (covGrad (I := I) (M := M) q 0 0 X).toFun B.toFun -
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun D.toFun
  rw [← hB]
  linarith

theorem cc_principal_pair
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ)
    (U : SmoothCcTensor q 0 0) :
    tensorL2Inner (I := I) (M := M) q 0 0 U.toFun
        (covDivergence (I := I) (M := M) q 0
          (operatorFieldApply (I := I) (M := M) q 1 1
            (scalarFluxCoeff (I := I) q h)
            (covGrad (I := I) (M := M) q 0 0 U))).toFun ≤
      (δ / (1 - δ)) *
        ‖SmoothCcTensor.toL2
          (covGrad (I := I) (M := M) q 0 0 U)‖ ^ 2 := by
  let A : SmoothCcTensor q 0 1 :=
    covGrad (I := I) (M := M) q 0 0 U
  let B : SmoothCcTensor q 0 1 :=
    operatorFieldApply (I := I) (M := M) q 1 1 (scalarFluxCoeff (I := I) q h) A
  have hBsec (x : M) :
      B.toSection x =
        gInvDiffSlotApplied (I := I) q h 0 x (A.toSection x) := by
    apply tensorRSSpace_ext 0 1 x
    intro z
    apply cotangentToDualLinear_injective (I := I) (x := x)
    apply LinearMap.ext
    intro w
    rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
    change cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (scalarFluxCoeff (I := I) q h).toSection x)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
            A.toSection x) z)) w =
      cotangentToDual (I := I)
        (slotInsertEndoFib (I := I) (M := M) 1 0 x
          (metricComparisonDifferenceEndomorphism (I := I) q h x)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
            A.toSection x) z)) w
    rw [scalarFlux_eval (I := I) (M := M),
      cotangent_slot_apply (I := I) (M := M)]
  have hBfun (x : M) :
      B.toFun x = TensorRSSpace.toModel
        (gInvDiffSlotApplied (I := I) q h 0 x (A.toSection x)) := by
    rw [SmoothCcTensor.toFun_apply, hBsec]
  have hWS_int : MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) q 0 1 x
        (TensorRSSpace.toModel (A.toSection x))
        (-TensorRSSpace.toModel
          (gInvDiffSlotApplied (I := I) q h 0 x (A.toSection x))))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) q) := by
    have hcross := SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) A B
    have heq :
        (fun x => tensorInnerPointwise (I := I) (M := M) q 0 1 x
          (TensorRSSpace.toModel (A.toSection x))
          (-TensorRSSpace.toModel
            (gInvDiffSlotApplied (I := I) q h 0 x (A.toSection x)))) =
          (fun x => -tensorInnerPointwise (I := I) (M := M) q 0 1 x
            (A.toFun x) (B.toFun x)) := by
      funext x
      rw [← SmoothCcTensor.toFun_apply A x, ← hBfun x]
      rw [show -B.toFun x = (-1 : ℝ) • B.toFun x from
        (neg_one_smul ℝ (B.toFun x)).symm,
        tensorInnerPointwise_smul_right]
      ring
    rw [heq]
    exact hcross.neg
  have hWW_int : MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) q 0 1 x
        (TensorRSSpace.toModel (A.toSection x))
        (TensorRSSpace.toModel (A.toSection x)))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := I) (M := M) q) := by
    simpa only [SmoothCcTensor.toFun_apply] using
      (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) A A)
  have hneg := neg_gInvDiffSlot_le (I := I) (M := M)
    q h k htie hδ_lt hδ_nn hδ 0 (fun x => A.toSection x) hWS_int hWW_int
  have hAfun :
      (fun x => TensorRSSpace.toModel (A.toSection x)) = A.toFun := rfl
  have hnegfun :
      (fun x => -TensorRSSpace.toModel
        (gInvDiffSlotApplied (I := I) q h 0 x (A.toSection x))) = -B.toFun := by
    funext x
    rw [Pi.neg_apply, hBfun]
  rw [hAfun, hnegfun] at hneg
  have hminus :
      tensorL2Inner (I := I) (M := M) q 0 1 A.toFun (-B.toFun) =
        -tensorL2Inner (I := I) (M := M) q 0 1 A.toFun B.toFun := by
    rw [show -B.toFun = (-1 : ℝ) • B.toFun from
      (neg_one_smul ℝ B.toFun).symm,
      tensorL2Inner_smul_right]
    ring
  have hnorm :
      tensorL2Inner (I := I) (M := M) q 0 1 A.toFun A.toFun =
        ‖SmoothCcTensor.toL2 A‖ ^ 2 := by
    have hAA : tensorL2Inner (I := I) (M := M) q 0 1 A.toFun A.toFun =
        (⟪A, A⟫_ℝ : ℝ) :=
      (SmoothCcTensor.inner_def (I := I) (M := M) A A).symm
    rw [hAA, real_inner_self_eq_norm_sq, SmoothCcTensor.norm_toL2]
  rw [hminus, hnorm] at hneg
  have hgreen :
      tensorL2Inner (I := I) (M := M) q 0 1 A.toFun B.toFun =
        -tensorL2Inner (I := I) (M := M) q 0 0 U.toFun
          (covDivergence (I := I) (M := M) q 0 B).toFun := by
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) q 0 U B
  rw [hgreen, neg_neg] at hneg
  simpa only [A, B] using hneg

theorem cc_comm_pair (q h : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 0,
      |tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (operatorFieldApply (I := I) (M := M) q 2 0
            (scalarTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 2 U)).toFun +
        tensorL2Inner (I := I) (M := M) q 0 (1 + n)
          (iteratedCovGrad (I := I) q 0 1 n
            (covGrad (I := I) (M := M) q 0 0 U)).toFun
          (ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
            (slotExtendIter (I := I) (M := M) q 1 1 n
              (endoSlotZeroCcTensor (I := I) (M := M) q 0
                (metricComparisonDifferenceEndomorphismField (I := I) q h)))
            (iteratedCovGrad (I := I) q 0 1 n
              (covGrad (I := I) (M := M) q 0 0 U))).toFun| ≤
        C * ((∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
          (∑ j ∈ Finset.range (n + 2),
            ‖iteratedCovGrad (I := I) q 0 0 j U‖)) := by
  let C₀ : SmoothCcTensor q 1 1 :=
    endoSlotZeroCcTensor (I := I) (M := M) q 0
      (metricComparisonDifferenceEndomorphismField (I := I) q h)
  let Φ : SmoothCcTensor q 1 0 :=
    ccOperatorFieldComp (I := I) (M := M) q 1 2 0
      (cometricDoubleTraceField (I := I) q 0)
      (covGrad (I := I) (M := M) q 1 1
        (scalarFluxCoeff (I := I) q h))
  obtain ⟨Ct, hCt_nn, hCt⟩ :=
    slot_iterL_pair (I := I) (M := M) q 0 n C₀
  obtain ⟨Cd, hCd_nn, hCd⟩ :=
    iterL_pair_jet_le (I := I) (M := M) q 0 n Φ
  refine ⟨Ct + Cd, add_nonneg hCt_nn hCd_nn, fun U => ?_⟩
  let P : ℝ := tensorL2Inner (I := I) (M := M) q 0 0
    (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
    (operatorFieldApply (I := I) (M := M) q 2 0
      (scalarTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 2 U)).toFun
  let G : ℝ := tensorL2Inner (I := I) (M := M) q 0 1
    (covGrad (I := I) (M := M) q 0 0
      (oneMinusConnLapSmoothIter (I := I) q 0 0 n U)).toFun
    (operatorFieldApply (I := I) (M := M) q 1 1 C₀
      (covGrad (I := I) (M := M) q 0 0 U)).toFun
  let Htop : ℝ := tensorL2Inner (I := I) (M := M) q 0 (1 + n)
    (iteratedCovGrad (I := I) q 0 1 n
      (covGrad (I := I) (M := M) q 0 0 U)).toFun
    (ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
      (slotExtendIter (I := I) (M := M) q 1 1 n C₀)
      (iteratedCovGrad (I := I) q 0 1 n
        (covGrad (I := I) (M := M) q 0 0 U))).toFun
  let D : ℝ := tensorL2Inner (I := I) (M := M) q 0 0
    (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
    (operatorFieldApply (I := I) (M := M) q 1 0 Φ
      (covGrad (I := I) (M := M) q 0 0 U)).toFun
  let J : ℝ := (∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
    (∑ j ∈ Finset.range (n + 2),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖)
  have htrans : |G - Htop| ≤ Ct * J := by
    simpa only [G, Htop, J, C₀, Nat.zero_add, operatorFieldComposition_zero_eq_operatorFieldApply] using hCt U
  have hder : |D| ≤ Cd * J := by
    simpa only [D, J, Φ, Nat.zero_add] using hCd U
  have hgrad : iteratedCovGrad (I := I) q 0 0 1 U =
      covGrad (I := I) (M := M) q 0 0 U := rfl
  have hsplit : P = -G - D := by
    simpa only [P, G, D, C₀, Φ, hgrad] using
      cc_pair_split (I := I) (M := M) q h
        (oneMinusConnLapSmoothIter (I := I) q 0 0 n U) U
  have hid : P + Htop = -(G - Htop) - D := by
    linarith
  change |P + Htop| ≤ (Ct + Cd) * J
  rw [hid]
  calc
    |-(G - Htop) - D| = |-(G - Htop) + -D| := by rw [sub_eq_add_neg]
    _ ≤ |-(G - Htop)| + |-D| := abs_add_le _ _
    _ = |G - Htop| + |D| := by rw [abs_neg, abs_neg]
    _ ≤ Ct * J + Cd * J := add_le_add htrans hder
    _ = (Ct + Cd) * J := by ring

theorem cc_energy_diss
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 0,
      tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (operatorFieldApply (I := I) (M := M) q 2 0
            (scalarTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 2 U)).toFun ≤
        (δ / (1 - δ)) *
            ‖SmoothCcTensor.toL2
              (castCcTensorRank (I := I) (M := M) q 0
                (by omega : 0 + (n + 1) = 1 + n)
                (iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ ^ 2 +
          C * ((∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖)) := by
  obtain ⟨C, hC_nn, hC⟩ := cc_comm_pair (I := I) (M := M) q h n
  refine ⟨C, hC_nn, fun U => ?_⟩
  let A : SmoothCcTensor q 0 (1 + n) :=
    castCcTensorRank (I := I) (M := M) q 0
      (by omega : 0 + (n + 1) = 1 + n)
      (iteratedCovGrad (I := I) q 0 0 (n + 1) U)
  let P : ℝ := tensorL2Inner (I := I) (M := M) q 0 0
    (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
    (operatorFieldApply (I := I) (M := M) q 2 0
      (scalarTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 2 U)).toFun
  let Htop : ℝ := tensorL2Inner (I := I) (M := M) q 0 (1 + n) A.toFun
    (ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
      (slotExtendIter (I := I) (M := M) q 1 1 n
        (endoSlotZeroCcTensor (I := I) (M := M) q 0
          (metricComparisonDifferenceEndomorphismField (I := I) q h))) A).toFun
  let J : ℝ := (∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
    (∑ j ∈ Finset.range (n + 2),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖)
  have hfront :
      iteratedCovGrad (I := I) q 0 1 n
          (covGrad (I := I) (M := M) q 0 0 U) = A := by
    dsimp only [A]
    apply eq_of_heq
    exact HEq.trans
      (iteratedCovGrad_covGrad_comm_heq (I := I) (M := M) q 0 0 n U)
      (castCcTensorRank_heq (I := I) (M := M) q 0
        (by omega : 0 + (n + 1) = 1 + n)
        (iteratedCovGrad (I := I) q 0 0 (n + 1) U)).symm
  have hcomm : |P + Htop| ≤ C * J := by
    have h := hC U
    rw [hfront] at h
    simpa only [P, Htop, J] using h
  have hlast : -Htop ≤ (δ / (1 - δ)) * ‖SmoothCcTensor.toL2 A‖ ^ 2 := by
    simpa only [Htop, A] using
      cc_last_pair (I := I) (M := M) q h k htie hδ_lt hδ_nn hδ n U
  have hsum : P + Htop ≤ C * J :=
    le_trans (le_abs_self (P + Htop)) hcomm
  change P ≤ (δ / (1 - δ)) * ‖SmoothCcTensor.toL2 A‖ ^ 2 + C * J
  linarith

noncomputable def connTraceCoeff
    (q h : SmoothRiemannianMetric I M) : SmoothCcTensor q 1 0 :=
  ccOperatorFieldComp (I := I) (M := M) q 1 2 0 (traceCast (I := I) q h)
    (connectionDifferenceSection (I := I) h q)

noncomputable def scalarLapDiffCc
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) :
    SmoothCcTensor q 0 0 :=
  operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 2 U) -
    operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 1 U)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarLapDiff_add
    (q h : SmoothRiemannianMetric I M) (U V : SmoothCcTensor q 0 0) :
    scalarLapDiffCc (I := I) q h (U + V) =
      scalarLapDiffCc (I := I) q h U + scalarLapDiffCc (I := I) q h V := by
  simp only [scalarLapDiffCc, iteratedCovGrad_add, operatorFieldApplication_add_right]
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarLapDiff_smul
    (q h : SmoothRiemannianMetric I M) (c : ℝ) (U : SmoothCcTensor q 0 0) :
    scalarLapDiffCc (I := I) q h (c • U) = c • scalarLapDiffCc (I := I) q h U := by
  simp only [scalarLapDiffCc, iteratedCovGrad_smul, operatorFieldApplication_smul_right]
  module

theorem cc_conn_pair (q h : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 0,
      |tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (operatorFieldApply (I := I) (M := M) q 1 0
            (connTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)).toFun| ≤
        C * ((∑ j ∈ Finset.range (n + 1),
            ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
          (∑ j ∈ Finset.range (n + 2),
            ‖iteratedCovGrad (I := I) q 0 0 j U‖)) := by
  simpa only [Nat.zero_add, iteratedCovGrad_succ, iteratedCovGrad_zero] using
    (iterL_pair_jet_le (I := I) (M := M) q 0 n
      (connTraceCoeff (I := I) q h))

theorem cc_lap_pair
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 0,
      tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (scalarLapDiffCc (I := I) q h U).toFun ≤
        (δ / (1 - δ)) *
            ‖SmoothCcTensor.toL2
              (castCcTensorRank (I := I) (M := M) q 0
                (by omega : 0 + (n + 1) = 1 + n)
                (iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ ^ 2 +
          C * ((∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖)) := by
  obtain ⟨Cp, hCp_nn, hCp⟩ :=
    cc_energy_diss (I := I) (M := M) q h k htie hδ_lt hδ_nn hδ n
  obtain ⟨Cc, hCc_nn, hCc⟩ := cc_conn_pair (I := I) (M := M) q h n
  refine ⟨Cp + Cc, add_nonneg hCp_nn hCc_nn, fun U => ?_⟩
  let X : SmoothCcTensor q 0 0 :=
    oneMinusConnLapSmoothIter (I := I) q 0 0 n U
  let A : SmoothCcTensor q 0 0 :=
    operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 2 U)
  let B : SmoothCcTensor q 0 0 :=
    operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
      (iteratedCovGrad (I := I) q 0 0 1 U)
  let P : ℝ := tensorL2Inner (I := I) (M := M) q 0 0 X.toFun A.toFun
  let Q : ℝ := tensorL2Inner (I := I) (M := M) q 0 0 X.toFun B.toFun
  let D : ℝ := (δ / (1 - δ)) *
    ‖SmoothCcTensor.toL2
      (castCcTensorRank (I := I) (M := M) q 0
        (by omega : 0 + (n + 1) = 1 + n)
        (iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ ^ 2
  let J : ℝ :=
    (∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
    (∑ j ∈ Finset.range (n + 2),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖)
  have hsplit :
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (scalarLapDiffCc (I := I) q h U).toFun = P - Q := by
    rw [scalarLapDiffCc]
    calc
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun (A - B).toFun =
          (⟪X, A - B⟫_ℝ : ℝ) :=
        (SmoothCcTensor.inner_def (I := I) (M := M) X (A - B)).symm
      _ = (⟪X, A⟫_ℝ : ℝ) - (⟪X, B⟫_ℝ : ℝ) := by rw [inner_sub_right]
      _ = P - Q := by
        rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  have hp : P ≤ D + Cp * J := by
    simpa only [P, X, A, D, J] using hCp U
  have hq : -Q ≤ Cc * J := by
    exact le_trans (neg_le_abs Q) (by simpa only [Q, X, B, J] using hCc U)
  rw [show
    tensorL2Inner (I := I) (M := M) q 0 0
        (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
        (scalarLapDiffCc (I := I) q h U).toFun = P - Q by
      simpa only [X] using hsplit]
  change P - Q ≤ D + (Cp + Cc) * J
  rw [sub_eq_add_neg]
  calc
    P + -Q ≤ (D + Cp * J) + Cc * J := add_le_add hp hq
    _ = D + (Cp + Cc) * J := by ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceCast_apply
    (q h : SmoothRiemannianMetric I M) (W : SmoothCcTensor q 0 2) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (operatorFieldApply (I := I) (M := M) q 2 0
              (traceCast (I := I) q h) W).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                W.toSection x)
              (unitZeroSec (I := I) (M := M) x)))
        (fun i => Fin.elim0 i) := by
  rw [operatorFieldApplication_toSection, traceCast,
    SmoothCcTensor.retag_toSection, cometricDoubleTraceField_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem scalarTrace_apply
    (q h : SmoothRiemannianMetric I M) (W : SmoothCcTensor q 0 2) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (operatorFieldApply (I := I) (M := M) q 2 0
              (scalarTraceCoeff (I := I) q h) W).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                W.toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i) -
        Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) q 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                W.toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i) := by
  rw [scalarTraceCoeff, operatorFieldApplication_sub_left]
  have h_sec :
      (operatorFieldApply (I := I) (M := M) q 2 0 (traceCast (I := I) q h) W -
          operatorFieldApply (I := I) (M := M) q 2 0
            (cometricDoubleTraceField (I := I) q 0) W).toSection x =
        (operatorFieldApply (I := I) (M := M) q 2 0 (traceCast (I := I) q h) W).toSection x -
          (operatorFieldApply (I := I) (M := M) q 2 0
            (cometricDoubleTraceField (I := I) q 0) W).toSection x := rfl
  rw [h_sec]
  rw [sub_apply, Tensor0SSpace.toModel_sub,
    sub_apply]
  rw [traceCast_apply (I := I) (M := M) q h W x]
  rw [operatorFieldApplication_toSection, cometricDoubleTraceField_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem connTrace_apply
    (q h : SmoothRiemannianMetric I M) (W : SmoothCcTensor q 0 1) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (operatorFieldApply (I := I) (M := M) q 1 0
              (connTraceCoeff (I := I) q h) W).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
                connectionDifferenceFib (I := I) h q x)
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
                  W.toSection x)
                (unitZeroSec (I := I) (M := M) x))))
        (fun i => Fin.elim0 i) := by
  rw [connTraceCoeff, operatorFieldApplication_toSection, operatorFieldComposition_toSection, traceCast,
    SmoothCcTensor.retag_toSection, cometricDoubleTraceField_toSection,
    connectionDifferenceSection_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarLapDiff_apply
    (q h : SmoothRiemannianMetric I M) (U : SmoothCcTensor q 0 0) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 0 I x from
            (scalarLapDiffCc (I := I) q h U).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun i => Fin.elim0 i) =
      (Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                (iteratedCovGrad (I := I) q 0 0 2 U).toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i) -
        Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) q 0 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
                (iteratedCovGrad (I := I) q 0 0 2 U).toSection x)
              (unitZeroSec (I := I) (M := M) x)))
          (fun i => Fin.elim0 i)) -
        Tensor0SSpace.toModel
          (cometricDoubleTraceFib (I := I) h 0 x
            ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
                connectionDifferenceFib (I := I) h q x)
              ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
                  (iteratedCovGrad (I := I) q 0 0 1 U).toSection x)
                (unitZeroSec (I := I) (M := M) x))))
          (fun i => Fin.elim0 i) := by
  rw [scalarLapDiffCc]
  have h_sec :
      (operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 2 U) -
          operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)).toSection x =
        (operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 2 U)).toSection x -
          (operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q h)
            (iteratedCovGrad (I := I) q 0 0 1 U)).toSection x := rfl
  rw [h_sec, sub_apply, Tensor0SSpace.toModel_sub,
    sub_apply]
  rw [scalarTrace_apply (I := I) (M := M) q h
      (iteratedCovGrad (I := I) q 0 0 2 U) x,
    connTrace_apply (I := I) (M := M) q h
      (iteratedCovGrad (I := I) q 0 0 1 U) x]

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/TameBound.lean ======
