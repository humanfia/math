-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/MixedDerivativeH5Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/CurvatureCommutatorH5Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/CenteredTopOrderH5Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderH5Bounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.MixedDerivativeH4Bounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorFirstSecondOrderBounds
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import Submission.DG.Analysis.Spectral.Tensor.Estimates.SecondDerivativePairing.FirstOrderCoefficient
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.CenteredTopOrderCommutator
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopKernelBounds
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Order.First
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScaleSobolevExtensions
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.LowOrderJetBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.Morrey
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.TopOrderH3Bounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.ConvexJets

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/MixedDerivativeH5Bounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
  (integrable_riemannianFiberNormSq_toSection)
open DifferentialGeometry.Analysis.Sobolev
  (iteratedCovGrad iteratedCovGrad_succ iteratedCovGrad_zero
   normSq_le_integral_of_pointwise_fiberNormSq_le_rs
   riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq rsDomDomCongrSection
   rsDomDomCongrSection_toSection tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldComposition_zero_eq_operatorFieldApply ccTensorToHs ccTensorToHs_smul cc_h1_jet_sq deTurckMetricPrincipalDefectTotal smooth_cc_tensor_h1_norm_sq_eq_covariant_jet
   hsJet_le norm_ccHs_eq_smoothHs oneMinusConnLapSmooth one_minus_connection_laplacian_squared_pairing_h3_h1_bound pureTrace pureTrace_toSection
   riemannianFiberNormSq_iteratedCovGrad_slotExtend_le riemannianFiberNormSq_iteratedCovGrad_comp
   slotExtend smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap)
open DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower
  (covGrad_slotExtend_toSection_rsDomDomCongr_b)
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem iterated_covgrad_comp_l2_sq_h5
    (g : SmoothRiemannianMetric I M) (r s l m : ℕ)
    (S : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r (s + l) m
        (iteratedCovGrad (I := I) g r s l S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s (l + m) S‖ ^ 2 := by
  simp only [SmoothCcTensor.norm_def]
  rw [tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r ((s + l) + m),
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r (s + (l + m))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simpa only [Nat.add_assoc] using
    riemannianFiberNormSq_iteratedCovGrad_comp
      (I := I) (M := M) g r s l m S x

omit [BoundarylessManifold I M] in
private theorem slot_extend_sq_h5
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A : SmoothCcTensor g r s) (j : ℕ) :
    ‖iteratedCovGrad (I := I) g (r + 1) (s + 1) j
        (slotExtend (I := I) (M := M) g r s A)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ‖iteratedCovGrad (I := I) g r s j A‖ ^ 2 := by
  classical
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) *
    riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
      ((iteratedCovGrad (I := I) g r s j A).toSection x)
  have hFint : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + j)
        (iteratedCovGrad (I := I) g r s j A)).const_mul _
  have hsq := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (r + 1) ((s + 1) + j)
      (iteratedCovGrad (I := I) g (r + 1) (s + 1) j
        (slotExtend (I := I) (M := M) g r s A)) F hFint
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
        (I := I) (M := M) g r s A j)
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((iteratedCovGrad (I := I) g r s j A).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖iteratedCovGrad (I := I) g r s j A‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r (s + j)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem iter_two_jet_two_le_four_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r (s + 2) j
        (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2) ≤
      ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  rw [show ‖iteratedCovGrad (I := I) g r (s + 2) 1
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact iterated_covgrad_comp_l2_sq_h5
          (I := I) (M := M) g r s 2 1 S]
  nlinarith [sq_nonneg ‖S‖,
    sq_nonneg ‖iteratedCovGrad (I := I) g r s 1 S‖]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem iter_two_jet_three_le_five_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g r (s + 2) j
        (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2) ≤
      (∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g r s j S‖) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  rw [show ‖iteratedCovGrad (I := I) g r (s + 2) 1
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact iterated_covgrad_comp_l2_sq_h5
          (I := I) (M := M) g r s 2 1 S,
    show ‖iteratedCovGrad (I := I) g r (s + 2) 2
      (iteratedCovGrad (I := I) g r s 2 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 4 S‖ ^ 2 by
        exact iterated_covgrad_comp_l2_sq_h5
          (I := I) (M := M) g r s 2 2 S]
  nlinarith [norm_nonneg S,
    norm_nonneg (iteratedCovGrad (I := I) g r s 1 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 2 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 3 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 4 S)]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem iter_three_jet_two_le_five_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g r (s + 3) j
        (iteratedCovGrad (I := I) g r s 3 S)‖ ^ 2) ≤
      (∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g r s j S‖) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  rw [show ‖iteratedCovGrad (I := I) g r (s + 3) 1
      (iteratedCovGrad (I := I) g r s 3 S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 4 S‖ ^ 2 by
        exact iterated_covgrad_comp_l2_sq_h5
          (I := I) (M := M) g r s 3 1 S]
  nlinarith [norm_nonneg S,
    norm_nonneg (iteratedCovGrad (I := I) g r s 1 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 2 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 3 S),
    norm_nonneg (iteratedCovGrad (I := I) g r s 4 S)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covgrad_slot_extend_eq_reindex_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g (r + 1) (s + 1)
        (slotExtend (I := I) (M := M) g r s S) =
      rsDomDomCongrSection (I := I) (M := M) g (r + 1) (s + 1 + 1)
        (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
        (slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [covGrad_slotExtend_toSection_rsDomDomCongr_b
      (I := I) (M := M) g r s S x,
    rsDomDomCongrSection_toSection]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private theorem reindexCoefficientInputSlots_refl_h5 (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (R : SmoothCcTensor g r s) :
    reindexCoefficientInputSlots (I := I) (M := M) g r s R (Equiv.refl _) = R := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply]
  congr 1

omit [BoundarylessManifold I M] in
private theorem rs_dom_iterated_norm_sq_h5
    (g : SmoothRiemannianMetric I M) (r s i : ℕ)
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r s i
        (rsDomDomCongrSection (I := I) (M := M) g r s σ S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s i S‖ ^ 2 := by
  simp only [SmoothCcTensor.norm_def]
  rw [tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r (s + i),
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g r (s + i)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have h := riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g r s (Equiv.refl (Fin r)) σ S i x
  rw [reindexCoefficientInputSlots_refl_h5 (I := I) (M := M)] at h
  exact h

omit [BoundarylessManifold I M] in
private theorem slot_covgrad_jet_three_le_four_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g (r + 1) (s + 2) j
        (slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S))‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  let DS : SmoothCcTensor g r (s + 1) :=
    covGrad (I := I) (M := M) g r s S
  have h0 := slot_extend_sq_h5 (I := I) (M := M) g DS 0
  have h1 := slot_extend_sq_h5 (I := I) (M := M) g DS 1
  have h2 := slot_extend_sq_h5 (I := I) (M := M) g DS 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero]
  dsimp only [DS] at h0 h1 h2 ⊢
  rw [show ‖iteratedCovGrad (I := I) g r (s + 1) 1
      (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 2 S‖ ^ 2 by
        exact iterated_covgrad_comp_l2_sq_h5
          (I := I) (M := M) g r s 1 1 S] at h1
  rw [show ‖iteratedCovGrad (I := I) g r (s + 1) 2
      (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s 3 S‖ ^ 2 by
        exact iterated_covgrad_comp_l2_sq_h5
          (I := I) (M := M) g r s 1 2 S] at h2
  simp only [iteratedCovGrad_zero] at h0
  have h0' :
      ‖slotExtend (I := I) (M := M) g r (s + 1)
          (covGrad (I := I) (M := M) g r s S)‖ ^ 2 ≤
        (Module.finrank ℝ E : ℝ) *
          ‖iteratedCovGrad (I := I) g r s 1 S‖ ^ 2 := by
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.zero_add,
      Nat.add_zero] using h0
  nlinarith [h0', sq_nonneg ‖S‖,
    (Nat.cast_nonneg (Module.finrank ℝ E) :
      0 ≤ (Module.finrank ℝ E : ℝ))]

omit [BoundarylessManifold I M] in
private theorem covgrad_slot_jet_three_le_four_h5
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g (r + 1) (s + 2) j
        (covGrad (I := I) (M := M) g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s S))‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g r s j S‖ ^ 2 := by
  rw [covgrad_slot_extend_eq_reindex_h5
    (I := I) (M := M) g r s S]
  simpa only [rs_dom_iterated_norm_sq_h5 (I := I) (M := M)] using
    slot_covgrad_jet_three_le_four_h5
      (I := I) (M := M) g r s S

set_option backward.isDefEq.respectTransparency false in
private theorem edge_corner_inner_h1_of_jets_h5
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ b : ℕ, b ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ)
    (CB : ℝ) (hCB : 0 ≤ CB) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g 0 2) (B : SmoothCcTensor g 4 2),
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2) ≤
            (CB * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 →
        let HT : SmoothCcTensor g 0 4 :=
          iteratedCovGrad (I := I) g 0 2 2 T
        let D3T : SmoothCcTensor g 0 5 :=
          covGrad (I := I) (M := M) g 0 4 HT
        let A20 : SmoothCcTensor g 4 4 :=
          covGrad (I := I) (M := M) g 4 3
            (covGrad (I := I) (M := M) g 4 2 B)
        let A11L : SmoothCcTensor g 5 4 :=
          slotExtend (I := I) (M := M) g 4 3
            (covGrad (I := I) (M := M) g 4 2 B)
        let A11R : SmoothCcTensor g 5 4 :=
          covGrad (I := I) (M := M) g 5 3
            (slotExtend (I := I) (M := M) g 4 2 B)
        let Q20 : SmoothCcTensor g 0 4 :=
          operatorFieldApply (I := I) (M := M) g 4 4 A20 HT
        let Q11L : SmoothCcTensor g 0 4 :=
          operatorFieldApply (I := I) (M := M) g 5 4 A11L D3T
        let Q11R : SmoothCcTensor g 0 4 :=
          operatorFieldApply (I := I) (M := M) g 5 4 A11R D3T
        ‖(⟨Q20⟩ : SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11L⟩ : SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11R⟩ : SmoothCcTensorH1 g 0 4)‖ ≤
          K * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ := by
  classical
  obtain ⟨C20, hC20, happ20⟩ :=
    operatorFieldComposition_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 4 4
  obtain ⟨C11, hC11, happ11⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 5 4
  obtain ⟨CJ, hCJ, hjet4⟩ := hsJet_le (I := I) (M := M) g 2 4
  let n : ℝ := Module.finrank ℝ E
  let Kn : ℝ := Real.sqrt n
  let K : ℝ := C20 * CB * CJ + 2 * (C11 * Kn * CB * CJ)
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hKn : 0 ≤ Kn := by dsimp only [Kn]; positivity
  have hKnSq : Kn ^ 2 = n := by
    dsimp only [Kn]
    exact Real.sq_sqrt hn
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro T B hBjet
  let HT : SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 T
  let D3T : SmoothCcTensor g 0 5 :=
    covGrad (I := I) (M := M) g 0 4 HT
  let A20 : SmoothCcTensor g 4 4 :=
    covGrad (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11L : SmoothCcTensor g 5 4 :=
    slotExtend (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11R : SmoothCcTensor g 5 4 :=
    covGrad (I := I) (M := M) g 5 3
      (slotExtend (I := I) (M := M) g 4 2 B)
  let Q20 : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 4 4 A20 HT
  let Q11L : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11L D3T
  let Q11R : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11R D3T
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ :=
    hjet 1 (by norm_num)
  have hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ :=
    hjet 2 (by norm_num)
  have hTjetSum :
      ∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ ≤ CJ * q := by
    have h := hjet4 T
    have hfour : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [hfour] at h
    simpa only [q] using h
  have hHTjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 4 j HT‖ ^ 2) ≤
          (CJ * q) ^ 2 := by
    have hshift := iter_two_jet_three_le_five_h5
      (I := I) (M := M) g 0 2 T
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    simpa only [HT] using hshift.trans
      (pow_le_pow_left₀ hsum0 hTjetSum 2)
  have hD3jet :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 0 5 j D3T‖ ^ 2) ≤
          (CJ * q) ^ 2 := by
    have hshift := iter_three_jet_two_le_five_h5
      (I := I) (M := M) g 0 2 T
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range 5,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    simpa only [D3T, HT, iteratedCovGrad_succ, Nat.zero_add] using
      hshift.trans (pow_le_pow_left₀ hsum0 hTjetSum 2)
  have hA20jet :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 4 4 j A20‖ ^ 2) ≤
          (CB * y) ^ 2 := by
    have hshift := iter_two_jet_two_le_four_h5
      (I := I) (M := M) g 4 2 B
    simpa only [A20, y, iteratedCovGrad_succ, iteratedCovGrad_zero,
      Nat.zero_add] using hshift.trans hBjet
  have hA11Ljet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 5 4 j A11L‖ ^ 2) ≤
          (Kn * CB * y) ^ 2 := by
    have hshift := slot_covgrad_jet_three_le_four_h5
      (I := I) (M := M) g 4 2 B
    calc
      _ ≤ n * ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2 := by
        simpa only [A11L, n, Nat.reduceAdd] using hshift
      _ ≤ n * (CB * y) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hn
        simpa only [y] using hBjet
      _ = (Kn * CB * y) ^ 2 := by rw [← hKnSq]; ring
  have hA11Rjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 5 4 j A11R‖ ^ 2) ≤
          (Kn * CB * y) ^ 2 := by
    have hshift := covgrad_slot_jet_three_le_four_h5
      (I := I) (M := M) g 4 2 B
    calc
      _ ≤ n * ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2 := by
        simpa only [A11R, n, Nat.reduceAdd] using hshift
      _ ≤ n * (CB * y) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hn
        simpa only [y] using hBjet
      _ = (Kn * CB * y) ^ 2 := by rw [← hKnSq]; ring
  have hQ20 :
      ‖(⟨Q20⟩ : SmoothCcTensorH1 g 0 4)‖ ≤
        C20 * (CB * y) * (CJ * q) := by
    simpa only [Q20, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ20 g hEq hjet1 hjet2 A20 HT (CB * y) (CJ * q)
        (mul_nonneg hCB hy) (mul_nonneg hCJ hq) hA20jet hHTjet
  have hQ11L :
      ‖(⟨Q11L⟩ : SmoothCcTensorH1 g 0 4)‖ ≤
        C11 * (Kn * CB * y) * (CJ * q) := by
    simpa only [Q11L, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ11 g hEq hjet1 hjet2 A11L D3T (Kn * CB * y) (CJ * q)
        (mul_nonneg (mul_nonneg hKn hCB) hy) (mul_nonneg hCJ hq)
        hA11Ljet hD3jet
  have hQ11R :
      ‖(⟨Q11R⟩ : SmoothCcTensorH1 g 0 4)‖ ≤
        C11 * (Kn * CB * y) * (CJ * q) := by
    simpa only [Q11R, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ11 g hEq hjet1 hjet2 A11R D3T (Kn * CB * y) (CJ * q)
        (mul_nonneg (mul_nonneg hKn hCB) hy) (mul_nonneg hCJ hq)
        hA11Rjet hD3jet
  dsimp only [Q20, Q11L, Q11R, A20, A11L, A11R, D3T, HT,
    K, y, q] at hQ20 hQ11L hQ11R ⊢
  nlinarith

private theorem trace_three_app_h1_h5
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Cj : ℝ), 0 ≤ Cj →
      ∀ (Tr : SmoothCcTensor g 4 2),
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 j Tr‖ ^ 2) ≤ Cj ^ 2 →
      ∀ Q20 Q11L Q11R : SmoothCcTensor g 0 4,
        let P20 : SmoothCcTensor g 0 2 :=
          operatorFieldApply (I := I) (M := M) g 4 2 Tr Q20
        let P11L : SmoothCcTensor g 0 2 :=
          operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11L
        let P11R : SmoothCcTensor g 0 2 :=
          operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11R
        ‖(⟨P20⟩ : SmoothCcTensorH1 g 0 2)‖ +
            ‖(⟨P11L⟩ : SmoothCcTensorH1 g 0 2)‖ +
            ‖(⟨P11R⟩ : SmoothCcTensorH1 g 0 2)‖ ≤
          C * Cj * (‖(⟨Q20⟩ : SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11L⟩ : SmoothCcTensorH1 g 0 4)‖ +
            ‖(⟨Q11R⟩ : SmoothCcTensorH1 g 0 4)‖) := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 4 2
  refine ⟨C, hC, ?_⟩
  intro Cj hCj Tr hTrjet Q20 Q11L Q11R
  have outer (Q : SmoothCcTensor g 0 4) :
      ‖(⟨operatorFieldApply (I := I) (M := M) g 4 2 Tr Q⟩ :
          SmoothCcTensorH1 g 0 2)‖ ≤
        C * Cj * ‖(⟨Q⟩ : SmoothCcTensorH1 g 0 4)‖ := by
    have hQjet :
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 0 4 j Q‖ ^ 2) ≤
            ‖(⟨Q⟩ : SmoothCcTensorH1 g 0 4)‖ ^ 2 := by
      calc
        _ = ‖(⟨Q⟩ : SmoothCcTensorH1 g 0 4)‖ ^ 2 := by
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero,
            zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ,
            Nat.zero_add, Nat.add_zero] using
              (smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 4 Q).symm
        _ ≤ _ := le_rfl
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ g hEq hjet1 hjet2 Tr Q Cj
        ‖(⟨Q⟩ : SmoothCcTensorH1 g 0 4)‖ hCj
        (norm_nonneg _) hTrjet hQjet
  have h20 := outer Q20
  have h11L := outer Q11L
  have h11R := outer Q11R
  nlinarith

private theorem three_corner_pair_h5_le
    (g : SmoothRiemannianMetric I M)
    (T P20 P11L P11R : SmoothCcTensor g 0 2) :
    let W := oneMinusConnLapSmooth (I := I) g 0 2 T
    let V := oneMinusConnLapSmooth (I := I) g 0 2
      (oneMinusConnLapSmooth (I := I) g 0 2 W)
    |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun| ≤
      ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ *
        (‖(⟨P20⟩ : SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11L⟩ : SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11R⟩ : SmoothCcTensorH1 g 0 2)‖) := by
  let W := oneMinusConnLapSmooth (I := I) g 0 2 T
  let V := oneMinusConnLapSmooth (I := I) g 0 2
    (oneMinusConnLapSmooth (I := I) g 0 2 W)
  let z := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  have hspec (P : SmoothCcTensor g 0 2) :
      ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) P‖ =
        ‖(⟨P⟩ : SmoothCcTensorH1 g 0 2)‖ := by
    have hspectral := cc_h1_jet_sq (I := I) (M := M) g P
    have hintrinsic := smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 2 P
    nlinarith [norm_nonneg
      (ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) P),
      norm_nonneg (⟨P⟩ : SmoothCcTensorH1 g 0 2)]
  have hshift :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ = z := by
    dsimp only [z]
    rw [norm_ccHs_eq_smoothHs, norm_ccHs_eq_smoothHs]
    have h := (smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 3 T).symm
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hfive : (((3 + 2 : ℕ) : ℝ)) = (5 : ℝ) := by norm_num
    rw [hthree, hfive] at h
    simpa only [W] using h
  have h20 := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W P20
  have h11L := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W P11L
  have h11R := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W P11R
  change |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| ≤ _ at h20
  change |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| ≤ _ at h11L
  change |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun| ≤ _ at h11R
  rw [hshift, hspec P20] at h20
  rw [hshift, hspec P11L] at h11L
  rw [hshift, hspec P11R] at h11R
  dsimp only [V, W, z]
  nlinarith

set_option backward.isDefEq.respectTransparency false in
theorem mixed_derivative_action_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ b : ℕ, b ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
        ∃ G : ℝ, 0 ≤ G ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
            ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
            ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
            let gm := DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
              (I := I) g T 0 hdelta hdeltaZ a
            let B : SmoothCcTensor g 4 2 :=
              lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                (-2 * a : ℝ) •
                  RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
            let HT : SmoothCcTensor g 0 4 :=
              iteratedCovGrad (I := I) g 0 2 2 T
            let Tr : SmoothCcTensor g 4 2 :=
              DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField (I := I) g 2
            let P20 : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 4 4
                  (covGrad (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B)) HT)
            let P11L : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (slotExtend (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            let P11R : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (covGrad (I := I) (M := M) g 5 3
                    (slotExtend (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            ‖(⟨P20⟩ : SmoothCcTensorH1 g 0 2)‖ +
                ‖(⟨P11L⟩ : SmoothCcTensorH1 g 0 2)‖ +
                ‖(⟨P11R⟩ : SmoothCcTensorH1 g 0 2)‖ ≤
              G * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ := by
  classical
  obtain ⟨rhoB, CB, hrhoB, hCB, hedge⟩ :=
    ricciDeTurckTopOrderCoefficient_h3_uniform_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨rhoTr, _, Cj, hrhoTr, _, hCj, hpure⟩ :=
    pureTrace_h3_uniform (I := I) (M := M) hDim gBase hΛ
  refine ⟨min rhoB rhoTr, lt_min hrhoB hrhoTr, ?_⟩
  intro g hEq hjet
  obtain ⟨K, hK, hinner⟩ := edge_corner_inner_h1_of_jets_h5
    (I := I) (M := M) hDim gBase hΛ g hEq hjet CB hCB
  have hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ :=
    hjet 1 (by norm_num)
  have hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ :=
    hjet 2 (by norm_num)
  obtain ⟨C, hC, houter⟩ := trace_three_app_h1_h5
    (I := I) (M := M) hDim gBase hΛ g hEq hjet1 hjet2
  let G : ℝ := C * Cj * K
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  let B : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
      (-2 * a : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gm T
  let HT : SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 T
  let D3T : SmoothCcTensor g 0 5 :=
    covGrad (I := I) (M := M) g 0 4 HT
  let A20 : SmoothCcTensor g 4 4 :=
    covGrad (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11L : SmoothCcTensor g 5 4 :=
    slotExtend (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 B)
  let A11R : SmoothCcTensor g 5 4 :=
    covGrad (I := I) (M := M) g 5 3
      (slotExtend (I := I) (M := M) g 4 2 B)
  let Tr : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField (I := I) g 2
  let Q20 : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 4 4 A20 HT
  let Q11L : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11L D3T
  let Q11R : SmoothCcTensor g 0 4 :=
    operatorFieldApply (I := I) (M := M) g 5 4 A11R D3T
  let P20 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr Q20
  let P11L : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11L
  let P11R : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr Q11R
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hT2B :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rhoB :=
    hT2.trans (min_le_left _ _)
  have hBjet :
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2) ≤
          (CB * y) ^ 2 := by
    simpa only [B, gm, y] using
      hedge g hEq hjet T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hT2B ha
  have hzero2 :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2)‖ ≤ rhoTr := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact le_of_lt hrhoTr
  have hzeroTie : ∀ (p : M) (u v : TangentSpace I p),
      g.inner p u v = g.inner p u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) p u v := by
    intro p u v
    rw [ccTensorBilinSymm_apply, ccTensorBilin_zero,
      ccTensorBilin_zero]
    ring
  have hTrpure : Tr = pureTrace (I := I) (M := M) g g 2 := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rw [pureTrace_toSection,
      DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField_toSection]
  have hTrjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 j Tr‖ ^ 2) ≤ Cj ^ 2 := by
    have hp := hpure g hEq hjet (0 : SmoothCcTensor g 0 2) g
      hdelta_le hdelta0 hdeltaZ hzero2 hzeroTie
    have hj := hp.2.1
    have hzero3 :
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ)
          (0 : SmoothCcTensor g 0 2)‖ = 0 := by
      rw [show (0 : SmoothCcTensor g 0 2) =
          (0 : ℝ) • (0 : SmoothCcTensor g 0 2) by simp,
        ccTensorToHs_smul, zero_smul, norm_zero]
    have hj' :
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 4 2 j Tr‖ ^ 2) ≤ Cj ^ 2 := by
      rw [hTrpure]
      simpa only [hzero3, add_zero, mul_one] using hj
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero] at hj' ⊢
    nlinarith [hj', sq_nonneg
      ‖iteratedCovGrad (I := I) g 4 2 3 Tr‖]
  have hIn := hinner T B hBjet
  have hOut := houter Cj hCj Tr hTrjet Q20 Q11L Q11R
  have hscale : 0 ≤ C * Cj := mul_nonneg hC hCj
  calc
    ‖(⟨P20⟩ : SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11L⟩ : SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11R⟩ : SmoothCcTensorH1 g 0 2)‖
        ≤ C * Cj * (‖(⟨Q20⟩ : SmoothCcTensorH1 g 0 4)‖ +
          ‖(⟨Q11L⟩ : SmoothCcTensorH1 g 0 4)‖ +
          ‖(⟨Q11R⟩ : SmoothCcTensorH1 g 0 4)‖) := hOut
    _ ≤ C * Cj * (K * y * q) :=
      mul_le_mul_of_nonneg_left (by simpa only [Q20, Q11L, Q11R,
        A20, A11L, A11R, D3T, HT, y, q] using hIn) hscale
    _ = G * y * q := by dsimp only [G]; ring

set_option backward.isDefEq.respectTransparency false in
theorem mixed_derivative_action_pairing_h5_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ b : ℕ, b ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
            ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
            ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
            let gm := DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
              (I := I) g T 0 hdelta hdeltaZ a
            let B : SmoothCcTensor g 4 2 :=
              lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                (-2 * a : ℝ) •
                  RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
            let HT : SmoothCcTensor g 0 4 :=
              iteratedCovGrad (I := I) g 0 2 2 T
            let Tr : SmoothCcTensor g 4 2 :=
              DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField (I := I) g 2
            let P20 : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 4 4
                  (covGrad (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B)) HT)
            let P11L : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (slotExtend (I := I) (M := M) g 4 3
                    (covGrad (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            let P11R : SmoothCcTensor g 0 2 :=
              operatorFieldApply (I := I) (M := M) g 4 2 Tr
                (operatorFieldApply (I := I) (M := M) g 5 4
                  (covGrad (I := I) (M := M) g 5 3
                    (slotExtend (I := I) (M := M) g 4 2 B))
                  (covGrad (I := I) (M := M) g 0 4 HT))
            let V : SmoothCcTensor g 0 2 :=
              oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2 T))
            2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
                |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
                |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
              C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ *
                ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ := by
  classical
  obtain ⟨rho, hrho, hcorner⟩ :=
    mixed_derivative_action_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ
  refine ⟨rho, hrho, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hH1⟩ := hcorner g hEq hjet
  refine ⟨2 * G, mul_nonneg (by norm_num) hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let gm : SmoothRiemannianMetric I M :=
    DifferentialGeometry.PDE.DeTurck.RicciLinearization.metricPerturbationPath
      (I := I) g T 0 hdelta hdeltaZ a
  let B : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
      (-2 * a : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gm T
  let HT : SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 T
  let Tr : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField (I := I) g 2
  let P20 : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 4 4
        (covGrad (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B)) HT)
  let P11L : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (slotExtend (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let P11R : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (covGrad (I := I) (M := M) g 5 3
          (slotExtend (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  have hz : 0 ≤ z := norm_nonneg _
  have hp := three_corner_pair_h5_le
    (I := I) (M := M) g T P20 P11L P11R
  have hh1 := hH1 T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hT2 ha
  have hscaled :
      z * (‖(⟨P20⟩ : SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11L⟩ : SmoothCcTensorH1 g 0 2)‖ +
          ‖(⟨P11R⟩ : SmoothCcTensorH1 g 0 2)‖) ≤
        z * (G * y * q) := by
    apply mul_le_mul_of_nonneg_left _ hz
    simpa only [P20, P11L, P11R, Tr, HT, B, gm, y, q] using hh1
  dsimp only [P20, P11L, P11R, Tr, HT, B, gm, y, q, z] at hp hscaled ⊢
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/MixedDerivativeH5Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/CurvatureCommutatorH5Bounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev
  (iteratedCovGrad iteratedCovGrad_succ iteratedCovGrad_zero)
open DifferentialGeometry.Analysis.Elliptic
  (exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply operatorFieldComposition_zero_eq_operatorFieldApply ccTensorToHs cc_h1_jet_sq deTurckMetricPrincipalDefectTotal smooth_cc_tensor_h1_norm_sq_eq_covariant_jet hsJet_le
    iteratedCovGrad_comp_norm norm_ccHs_eq_smoothHs oneMinusConnLapSmooth one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap)
open DifferentialGeometry.Geometry.Curvature (pointwiseTensorCurv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem defect_arg_h1_fixed
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g 0 2,
        let GT : SmoothCcTensor g 0 4 :=
          covGrad (I := I) (M := M) g 0 3
              (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
            pointwiseTensorCurv (I := I) (M := M) g 3
              (covGrad (I := I) (M := M) g 0 2 T)
        ‖(⟨GT⟩ : SmoothCcTensorH1 g 0 4)‖ ≤
          C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
  classical
  obtain ⟨K2, hK2, hcurv2⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le
      (I := I) (M := M) g 2
  obtain ⟨K3, hK3, hcurv3⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le
      (I := I) (M := M) g 3
  obtain ⟨CJ, hCJ, hjet3⟩ := hsJet_le (I := I) (M := M) g 2 3
  let K : ℝ := K2 1 + K2 2 + K3 0 + K3 1
  let C : ℝ := K * CJ
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg (add_nonneg (add_nonneg (hK2 1) (hK2 2)) (hK3 0))
      (hK3 1)
  have hC : 0 ≤ C := mul_nonneg hK hCJ
  refine ⟨C, hC, ?_⟩
  intro T
  let R2 : SmoothCcTensor g 0 3 :=
    pointwiseTensorCurv (I := I) (M := M) g 2 T
  let DT : SmoothCcTensor g 0 3 :=
    covGrad (I := I) (M := M) g 0 2 T
  let A : SmoothCcTensor g 0 4 :=
    covGrad (I := I) (M := M) g 0 3 R2
  let B : SmoothCcTensor g 0 4 :=
    pointwiseTensorCurv (I := I) (M := M) g 3 DT
  let GT : SmoothCcTensor g 0 4 := A + B
  let S : ℝ := ∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 0 2 j T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  have hS : S ≤ CJ * y := by
    have h := hjet3 T
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [hthree] at h
    simpa only [S, y] using h
  have hS3 :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 2 j T‖) ≤ S := by
    dsimp only [S]
    simp only [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hDT_eq : DT = iteratedCovGrad (I := I) g 0 2 1 T := by
    simp only [DT, iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
  have hDT0 :
      ‖iteratedCovGrad (I := I) g 0 3 0 DT‖ =
        ‖iteratedCovGrad (I := I) g 0 2 1 T‖ := by
    rw [hDT_eq]
    simpa only [Nat.reduceAdd] using
      (iteratedCovGrad_comp_norm (I := I) (M := M) g 2 1 0 T)
  have hDT1 :
      ‖iteratedCovGrad (I := I) g 0 3 1 DT‖ =
        ‖iteratedCovGrad (I := I) g 0 2 2 T‖ := by
    rw [hDT_eq]
    simpa only [Nat.reduceAdd] using
      (iteratedCovGrad_comp_norm (I := I) (M := M) g 2 1 1 T)
  have hDT0' : ‖DT‖ =
      ‖iteratedCovGrad (I := I) g 0 2 1 T‖ := by
    simpa only [iteratedCovGrad_zero] using hDT0
  have hDT2' :
      ‖iteratedCovGrad (I := I) g 0 3 2 DT‖ =
        ‖iteratedCovGrad (I := I) g 0 2 3 T‖ := by
    rw [hDT_eq]
    simpa only [Nat.reduceAdd] using
      (iteratedCovGrad_comp_norm (I := I) (M := M) g 2 1 2 T)
  have hDT2 :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 0 3 j DT‖) ≤ S := by
    dsimp only [S]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero]
    rw [hDT0', hDT1]
    nlinarith [norm_nonneg T,
      norm_nonneg (iteratedCovGrad (I := I) g 0 2 3 T)]
  have hDT3 :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 3 j DT‖) ≤ S := by
    dsimp only [S]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero]
    rw [hDT0', hDT1, hDT2']
    nlinarith [norm_nonneg T]
  have hA0 : ‖A‖ ≤ K2 1 * S := by
    have hAeq : A = iteratedCovGrad (I := I) g 0 3 1 R2 := by
      simp only [A, iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
    calc
      _ ≤ K2 1 * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ := by
        rw [hAeq]
        simpa only [R2, Nat.reduceAdd] using hcurv2 1 T
      _ ≤ K2 1 * S := mul_le_mul_of_nonneg_left hS3 (hK2 1)
  have hA1 :
      ‖covGrad (I := I) (M := M) g 0 4 A‖ ≤ K2 2 * S := by
    have hAeq : A = iteratedCovGrad (I := I) g 0 3 1 R2 := by
      simp only [A, iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
    have houter : covGrad (I := I) (M := M) g 0 4 A =
        iteratedCovGrad (I := I) g 0 4 1 A := by
      simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
    calc
      _ = ‖iteratedCovGrad (I := I) g 0 3 2 R2‖ := by
        rw [houter, hAeq]
        simpa only [Nat.reduceAdd] using iteratedCovGrad_comp_norm
          (I := I) (M := M) g 3 1 1 R2
      _ ≤ K2 2 * S := by simpa only [R2] using hcurv2 2 T
  have hB0 : ‖B‖ ≤ K3 0 * S := by
    calc
      _ ≤ K3 0 * ∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 0 3 j DT‖ := by
        simpa only [B, iteratedCovGrad_zero, Nat.reduceAdd] using hcurv3 0 DT
      _ ≤ K3 0 * S := mul_le_mul_of_nonneg_left hDT2 (hK3 0)
  have hB1 :
      ‖covGrad (I := I) (M := M) g 0 4 B‖ ≤ K3 1 * S := by
    have houter : covGrad (I := I) (M := M) g 0 4 B =
        iteratedCovGrad (I := I) g 0 4 1 B := by
      simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
    calc
      _ ≤ K3 1 * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 3 j DT‖ := by
        rw [houter]
        simpa only [B, Nat.reduceAdd] using hcurv3 1 DT
      _ ≤ K3 1 * S := mul_le_mul_of_nonneg_left hDT3 (hK3 1)
  have hGT0 : ‖GT‖ ≤ (K2 1 + K3 0) * S := by
    calc
      _ ≤ ‖A‖ + ‖B‖ := by simpa only [GT] using norm_add_le A B
      _ ≤ K2 1 * S + K3 0 * S := add_le_add hA0 hB0
      _ = _ := by ring
  have hGT1 :
      ‖covGrad (I := I) (M := M) g 0 4 GT‖ ≤
        (K2 2 + K3 1) * S := by
    calc
      _ = ‖covGrad (I := I) (M := M) g 0 4 A +
          covGrad (I := I) (M := M) g 0 4 B‖ := by
        dsimp only [GT]
        rw [covGrad_add]
      _ ≤ ‖covGrad (I := I) (M := M) g 0 4 A‖ +
          ‖covGrad (I := I) (M := M) g 0 4 B‖ := norm_add_le _ _
      _ ≤ K2 2 * S + K3 1 * S := add_le_add hA1 hB1
      _ = _ := by ring
  have hroot : ‖(⟨GT⟩ : SmoothCcTensorH1 g 0 4)‖ ≤
      ‖GT‖ + ‖covGrad (I := I) (M := M) g 0 4 GT‖ := by
    have hsq := smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 4 GT
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hsq]
    nlinarith [mul_nonneg (norm_nonneg GT)
      (norm_nonneg (covGrad (I := I) (M := M) g 0 4 GT))]
  calc
    _ ≤ ‖GT‖ + ‖covGrad (I := I) (M := M) g 0 4 GT‖ := hroot
    _ ≤ (K2 1 + K3 0) * S + (K2 2 + K3 1) * S :=
      add_le_add hGT0 hGT1
    _ = K * S := by dsimp only [K]; ring
    _ ≤ K * (CJ * y) := mul_le_mul_of_nonneg_left hS hK
    _ = C * y := by dsimp only [C]; ring

theorem curvature_commutator_pairing_h5_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ b : ℕ, b ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (T : SmoothCcTensor g 0 2)
            (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
              ccTensorBilin (I := I) g T x u v =
                ccTensorBilin (I := I) g T x v u)
            {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
            ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) delta)
              (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g
                  (0 : SmoothCcTensor g 0 2)) delta),
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
            ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
            let gm := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ a
            let B : SmoothCcTensor g 4 2 :=
              lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                (-2 * a : ℝ) •
                  RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
            let GT : SmoothCcTensor g 0 4 :=
              covGrad (I := I) (M := M) g 0 3
                  (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
                pointwiseTensorCurv (I := I) (M := M) g 3
                  (covGrad (I := I) (M := M) g 0 2 T)
            let V : SmoothCcTensor g 0 2 :=
              oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2 T))
            2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                (operatorFieldApply (I := I) (M := M) g 4 2 B GT).toFun| ≤
              C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ := by
  classical
  obtain ⟨rho, CB, hrho, hCB, hedge⟩ :=
    ricciDeTurckTopOrderCoefficient_h3_uniform_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 4 2
  refine ⟨rho, hrho, ?_⟩
  intro g hEq hjet
  obtain ⟨Cg, hCg, hGT⟩ := defect_arg_h1_fixed (I := I) (M := M) g
  let C : ℝ := 2 * Capp * CB * Cg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ a
  let B : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
      (-2 * a : ℝ) •
        RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
  let GT : SmoothCcTensor g 0 4 :=
    covGrad (I := I) (M := M) g 0 3
        (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
      pointwiseTensorCurv (I := I) (M := M) g 3
        (covGrad (I := I) (M := M) g 0 2 T)
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 4 2 B GT
  let W : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  have hB4 :
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2) ≤ (CB * y) ^ 2 := by
    simpa only [B, gm, y] using
      hedge g hEq hjet T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hT2 ha
  have hB3 :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 j B‖ ^ 2) ≤ (CB * y) ^ 2 := by
    simp only [Finset.sum_range_succ] at hB4 ⊢
    nlinarith [hB4, sq_nonneg
      ‖iteratedCovGrad (I := I) g 4 2 3 B‖]
  have hGTh1 : ‖(⟨GT⟩ : SmoothCcTensorH1 g 0 4)‖ ≤ Cg * y := by
    simpa only [GT, y] using hGT T
  have hGTjet :
      (∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 0 4 j GT‖ ^ 2) ≤ (Cg * y) ^ 2 := by
    calc
      _ = ‖(⟨GT⟩ : SmoothCcTensorH1 g 0 4)‖ ^ 2 := by
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add,
          Nat.add_zero] using
            (smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 4 GT).symm
      _ ≤ (Cg * y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGTh1 2
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hY : ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 2)‖ ≤
      Capp * (CB * y) * (Cg * y) := by
    simpa only [Y, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ g hEq hjet1 hjet2 B GT (CB * y) (Cg * y)
        (mul_nonneg hCB (norm_nonneg _))
        (mul_nonneg hCg (norm_nonneg _)) hB3 hGTjet
  have hspec :
      ‖ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) Y‖ =
        ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 2)‖ := by
    have hspectral := cc_h1_jet_sq (I := I) (M := M) g Y
    have hintrinsic := smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g 0 2 Y
    nlinarith [norm_nonneg
      (ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) Y),
      norm_nonneg (⟨Y⟩ : SmoothCcTensorH1 g 0 2)]
  have hshift :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ = z := by
    dsimp only [z]
    rw [norm_ccHs_eq_smoothHs, norm_ccHs_eq_smoothHs]
    have h := (smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 3 T).symm
    have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hfive : (((3 + 2 : ℕ) : ℝ)) = (5 : ℝ) := by norm_num
    rw [hthree, hfive] at h
    simpa only [W] using h
  have hpair := one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (I := I) (M := M) g W Y
  change
    |tensorL2Inner (I := I) (M := M) g 0 2
      (oneMinusConnLapSmooth (I := I) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2 W)).toFun Y.toFun| ≤ _ at hpair
  rw [hshift, hspec] at hpair
  have hz : 0 ≤ z := norm_nonneg _
  have hscaled : z * ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 2)‖ ≤
      z * (Capp * (CB * y) * (Cg * y)) :=
    mul_le_mul_of_nonneg_left hY hz
  dsimp only [C, B, gm, GT, Y, W, y, z] at hpair hscaled ⊢
  nlinarith

theorem curvature_commutator_pairing_h5_young_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ rho : ℝ, 0 < rho ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ b : ℕ, b ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ b g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
              ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta),
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ rho →
              ∀ {a : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 →
              let gm := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ a
              let B : SmoothCcTensor g 4 2 :=
                lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ a +
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g) +
                  (-2 * a : ℝ) •
                    RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T
              let GT : SmoothCcTensor g 0 4 :=
                covGrad (I := I) (M := M) g 0 3
                    (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
                  pointwiseTensorCurv (I := I) (M := M) g 3
                    (covGrad (I := I) (M := M) g 0 2 T)
              let V : SmoothCcTensor g 0 2 :=
                oneMinusConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmooth (I := I) g 0 2
                    (oneMinusConnLapSmooth (I := I) g 0 2 T))
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                  (operatorFieldApply (I := I) (M := M) g 4 2 B GT).toFun| ≤
                eta *
                    ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G *
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4 := by
  intro eta heta
  obtain ⟨rho, hrho, hraw⟩ :=
    curvature_commutator_pairing_h5_uniform_bound (I := I) (M := M) hDim gBase hΛ
  refine ⟨rho, hrho, ?_⟩
  intro g hEq hjet
  obtain ⟨C, hC, hpair⟩ := hraw g hEq hjet
  let G : ℝ := eta⁻¹ * C ^ 2
  have hG : 0 ≤ G := mul_nonneg (inv_nonneg.mpr heta.le) (sq_nonneg C)
  have hetaG : eta * G = C ^ 2 := by
    dsimp only [G]
    field_simp
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ hT2 a ha
  have hp := hpair T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hT2 ha
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  have hyoung : C * y ^ 2 * z ≤ eta * z ^ 2 + G * y ^ 4 := by
    apply (mul_le_mul_iff_of_pos_left heta).mp
    have hrhs :
        eta * (eta * z ^ 2 + G * y ^ 4) =
          (eta * z) ^ 2 + (C * y ^ 2) ^ 2 := by
      calc
        _ = eta ^ 2 * z ^ 2 + (eta * G) * y ^ 4 := by ring
        _ = eta ^ 2 * z ^ 2 + C ^ 2 * y ^ 4 := by rw [hetaG]
        _ = _ := by ring
    rw [hrhs]
    nlinarith [two_mul_le_add_sq (eta * z) (C * y ^ 2)]
  dsimp only [y, z] at hyoung
  exact hp.trans hyoung

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/CurvatureCommutatorH5Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/CenteredTopOrderH5Bounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply ccTensorToHs deTurckMetricPrincipalDefectTotal metricPerturbationPathFromZero metricComparisonEndomorphism_pairing_balance oneMinusConnLapSmooth
    metricPrincipalDefectCurvCoeff slotExtend)
open DifferentialGeometry.Geometry.Curvature (pointwiseTensorCurv)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem abs_add_sub_sub_sub_sub_le
    (a b c d e f : ℝ) :
    |a + b - c - d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  calc
    |a + b - c - d - e - f| ≤ |a + b - c - d - e| + |f| := abs_sub _ _
    _ ≤ (|a + b - c - d| + |e|) + |f| := by
      gcongr
      exact abs_sub _ _
    _ ≤ ((|a + b - c| + |d|) + |e|) + |f| := by
      gcongr
      exact abs_sub _ _
    _ ≤ (((|a + b| + |c|) + |d|) + |e|) + |f| := by
      gcongr
      exact abs_sub _ _
    _ ≤ (((|a| + |b| + |c|) + |d|) + |e|) + |f| := by
      gcongr
      exact abs_add_le a b

private theorem two_mul_le_eps {eta x y : ℝ} (heta : 0 < eta) :
    2 * x * y ≤ eta * x ^ 2 + eta⁻¹ * y ^ 2 := by
  have hinv : 0 ≤ eta⁻¹ := inv_nonneg.mpr heta.le
  have hs := mul_nonneg hinv (sq_nonneg (eta * x - y))
  have hexpand :
      eta⁻¹ * (eta * x - y) ^ 2 =
        eta * x ^ 2 - 2 * x * y + eta⁻¹ * y ^ 2 := by
    field_simp [ne_of_gt heta]
    ring
  rw [hexpand] at hs
  linarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem center_sum_h5
    (g : SmoothRiemannianMetric I M)
    (V J Cross Yc Yp Yd P20 P11L P11R : SmoothCcTensor g 0 2)
    (eta e Lc C4 Gmix Gd Gcorner G y q z : ℝ)
    (he : e = eta / 5)
    (hG : G = C4 + Gmix + Gcorner + Gd)
    (hC4 : 0 ≤ C4) (hGmix : 0 ≤ Gmix) (hGd : 0 ≤ Gd)
    (hGcorner : 0 ≤ Gcorner)
    (hnf : J + Cross = Yc + Yp - Yd - P20 - P11L - P11R)
    (hc : 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| ≤
      e * z ^ 2 + Lc)
    (hp : 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| ≤
      C4 * q ^ 2 + 2 * e * z ^ 2 + Gmix * y ^ 2 * q ^ 2)
    (hd : 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| ≤
      e * z ^ 2 + Gd * y ^ 4)
    (hk : 2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
      e * z ^ 2 + Gcorner * y ^ 2 * q ^ 2) :
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
        (J + Cross).toFun| ≤
      eta * z ^ 2 + Lc + G * (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
  have hinner :
      tensorL2Inner (I := I) (M := M) g 0 2 V.toFun (J + Cross).toFun =
        tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun +
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun -
          tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) V (J + Cross), hnf]
    simp only [inner_add_right, inner_sub_right, SmoothCcTensor.inner_def]
  have habs :
      |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun (J + Cross).toFun| ≤
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun| := by
    rw [hinner]
    exact abs_add_sub_sub_sub_sub_le _ _ _ _ _ _
  calc
    2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
        (J + Cross).toFun| ≤
        2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) :=
      mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = 2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| +
        2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| +
        2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| +
        2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) := by ring
    _ ≤ (e * z ^ 2 + Lc) +
        (C4 * q ^ 2 + 2 * e * z ^ 2 + Gmix * y ^ 2 * q ^ 2) +
        (e * z ^ 2 + Gd * y ^ 4) +
        (e * z ^ 2 + Gcorner * y ^ 2 * q ^ 2) := by
      gcongr
    _ ≤ eta * z ^ 2 + Lc + G * (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
      have hlower :
          C4 * q ^ 2 + Gmix * y ^ 2 * q ^ 2 + Gd * y ^ 4 +
              Gcorner * y ^ 2 * q ^ 2 ≤
            (C4 + Gmix + Gcorner + Gd) *
              (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
        nlinarith [mul_nonneg hC4 (mul_nonneg (sq_nonneg y) (sq_nonneg q)),
          mul_nonneg hC4 (sq_nonneg (y ^ 2)),
          mul_nonneg hGmix (sq_nonneg q),
          mul_nonneg hGmix (sq_nonneg (y ^ 2)),
          mul_nonneg hGcorner (sq_nonneg q),
          mul_nonneg hGcorner (sq_nonneg (y ^ 2)),
          mul_nonneg hGd (sq_nonneg q),
          mul_nonneg hGd (mul_nonneg (sq_nonneg y) (sq_nonneg q))]
      rw [he, hG]
      calc
        _ = eta * z ^ 2 + Lc +
            (C4 * q ^ 2 + Gmix * y ^ 2 * q ^ 2 + Gd * y ^ 4 +
              Gcorner * y ^ 2 * q ^ 2) := by ring
        _ ≤ eta * z ^ 2 + Lc + (C4 + Gmix + Gcorner + Gd) *
            (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) :=
          add_le_add le_rfl hlower

theorem ricciDeTurck_remainder_pairing_h5_bound_of_low_order_action_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Lambda : ℝ} (hLambda : 1 ≤ Lambda) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Lambda →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Lambda) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
              ∀ {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              ∀ {Lc : ℝ},
              let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
              let R0 := rhsDecomposition0 (I := I) (M := M) g gBase T
                hdelta hdeltaZ s
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
                ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                  ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
              let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
              let Cross :=
                operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
              let PairComm :=
                oneMinusConnLapSmooth (I := I) g 0 2 Z -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
              let C : SmoothCcTensor g 4 2 :=
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
              let J :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
                  PairComm +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
              let A := RicciDeTurckLowOrder.pathIntegrand
                  (I := I) (M := M) g gBase T hdelta hdeltaZ s + K0
              let V := oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2 LT)
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 2 2 A T)).toFun| ≤
                  (eta / 5) *
                      ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                    Lc →
                2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (J + Cross).toFun| ≤
                  eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                    Lc + G *
                      (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                          ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  let e : ℝ := eta / 5
  have he : 0 < e := by
    dsimp only [e]
    positivity
  obtain ⟨rhoP, C4, Cmix, C5, hrhoP, hC4, hCmix, hC5, hprincipal⟩ :=
    bcD2_pair_h5_uniform (I := I) (M := M) hDim gBase hLambda
  obtain ⟨rhoD, hrhoD, hdefect⟩ :=
    curvature_commutator_pairing_h5_young_bound (I := I) (M := M)
      hDim gBase hLambda he
  obtain ⟨rhoK, hrhoK, hcorner⟩ :=
    mixed_derivative_action_pairing_h5_uniform_bound (I := I) (M := M) hDim gBase hLambda
  let delta2 : ℝ := min (1 / 4 : ℝ) (e / (4 * (C5 + 1)))
  have hC5p : 0 < C5 + 1 := by linarith
  have hdelta2 : 0 < delta2 := lt_min (by norm_num)
    (div_pos he (mul_pos (by norm_num) hC5p))
  have hdelta2third : delta2 ≤ 1 / 3 :=
    (min_le_left _ _).trans (by norm_num)
  let R2 : ℝ := min 1 (min rhoP (min rhoD rhoK))
  have hR2 : 0 < R2 := by
    dsimp only [R2]
    exact lt_min zero_lt_one (lt_min hrhoP (lt_min hrhoD hrhoK))
  have hR2one : R2 ≤ 1 := min_le_left _ _
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨Gd, hGd, hdefectG⟩ := hdefect g hEq hjet
  obtain ⟨Gk, hGk, hcornerG⟩ := hcorner g hEq hjet
  let Gmix : ℝ := e⁻¹ * Cmix ^ 2
  let Gcorner : ℝ := e⁻¹ * Gk ^ 2
  let G : ℝ := C4 + Gmix + Gcorner + Gd
  have hGmix : 0 ≤ Gmix :=
    mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg Cmix)
  have hGcorner : 0 ≤ Gcorner :=
    mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg Gk)
  have hG : 0 ≤ G := by
    dsimp only [G]
    positivity
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ s hs
    R hR hRle hT2 Lc
  dsimp only
  let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  let R0 := rhsDecomposition0 (I := I) (M := M) g gBase T hdelta hdeltaZ s
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
  let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
  let Cross := operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
    operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
  let PairComm := oneMinusConnLapSmooth (I := I) g 0 2 Z -
    operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
    operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
  let C : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let J := oneMinusConnLapSmooth (I := I) g 0 2
      (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
    PairComm +
    (oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
      operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
  let A := RicciDeTurckLowOrder.pathIntegrand
      (I := I) (M := M) g gBase T hdelta hdeltaZ s + K0
  let B : SmoothCcTensor g 4 2 :=
    lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s + C +
      (-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
        (I := I) (M := M) g gs T
  let Gcurv := covGrad (I := I) (M := M) g 0 3
      (pointwiseTensorCurv (I := I) (M := M) g 2 T) +
    pointwiseTensorCurv (I := I) (M := M) g 3
      (covGrad (I := I) (M := M) g 0 2 T)
  let V := oneMinusConnLapSmooth (I := I) g 0 2
    (oneMinusConnLapSmooth (I := I) g 0 2 LT)
  let Tr := DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceField
    (I := I) g 2
  let P20 := operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 4 4
        (covGrad (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B)) HT)
  let P11L := operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (slotExtend (I := I) (M := M) g 4 3
          (covGrad (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let P11R := operatorFieldApply (I := I) (M := M) g 4 2 Tr
      (operatorFieldApply (I := I) (M := M) g 5 4
        (covGrad (I := I) (M := M) g 5 3
          (slotExtend (I := I) (M := M) g 4 2 B))
        (covGrad (I := I) (M := M) g 0 4 HT))
  let Yc := oneMinusConnLapSmooth (I := I) g 0 2
    (operatorFieldApply (I := I) (M := M) g 2 2 A T)
  let Yp := operatorFieldApply (I := I) (M := M) g 4 2 (B - C) HLT
  let Yd := operatorFieldApply (I := I) (M := M) g 4 2 B Gcurv
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  intro hcarrier
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hdelta_quarter : delta ≤ 1 / 4 :=
    hdelta_le.trans (min_le_left _ _)
  have hdelta_third : delta ≤ 1 / 3 := hdelta_le.trans hdelta2third
  have hbase : 0 < 1 - delta := by linarith
  have hsquare : (1 / 2 : ℝ) ≤ (1 - delta) ^ 2 := by
    nlinarith [sq_nonneg delta]
  let rate : ℝ := delta / (1 - delta) ^ 2
  have hrate : rate ≤ 2 * delta := by
    dsimp only [rate]
    rw [div_le_iff₀ (sq_pos_of_pos hbase)]
    nlinarith [mul_le_mul_of_nonneg_left hsquare hdelta0]
  have hdelta_frac : delta ≤ e / (4 * (C5 + 1)) :=
    hdelta_le.trans (min_le_right _ _)
  have hdelta_scaled : delta * (4 * (C5 + 1)) ≤ e :=
    (le_div_iff₀ (mul_pos (by norm_num) hC5p)).mp hdelta_frac
  have hC5rate : 2 * C5 * rate ≤ e := by
    have h1 : 2 * C5 * rate ≤ 4 * C5 * delta := by
      calc
        2 * C5 * rate ≤ 2 * C5 * (2 * delta) :=
          mul_le_mul_of_nonneg_left hrate (mul_nonneg (by norm_num) hC5)
        _ = 4 * C5 * delta := by ring
    have h2 : 4 * C5 * delta ≤ e := by
      calc
        4 * C5 * delta ≤ 4 * (C5 + 1) * delta := by
          apply mul_le_mul_of_nonneg_right _ hdelta0
          nlinarith
        _ ≤ e := by nlinarith
    exact h1.trans h2
  have hRrhoP : R ≤ rhoP :=
    hRle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRrhoD : R ≤ rhoD :=
    hRle.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hRrhoK : R ≤ rhoK :=
    hRle.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hp := hprincipal g hEq hjet T hTsymm hdelta_third hdelta0
    hdelta hdeltaZ (hT2.trans hRrhoP) hs T
  have hd := hdefectG T hTsymm hdelta_third hdelta0 hdelta hdeltaZ
    (hT2.trans hRrhoD) hs
  have hk := hcornerG T hTsymm hdelta_third hdelta0 hdelta hdeltaZ
    (hT2.trans hRrhoK) hs
  have hprincipal' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| ≤
        C4 * q ^ 2 + 2 * e * z ^ 2 + Gmix * y ^ 2 * q ^ 2 := by
    have hlow : 2 * C4 * rate * q ^ 2 ≤ C4 * q ^ 2 := by
      have hratehalf : 2 * rate ≤ 1 := by
        calc
          2 * rate ≤ 2 * (2 * delta) :=
            mul_le_mul_of_nonneg_left hrate (by norm_num)
          _ = 4 * delta := by ring
          _ ≤ 4 * (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hdelta_quarter (by norm_num)
          _ = 1 := by norm_num
      calc
        2 * C4 * rate * q ^ 2 = (C4 * (2 * rate)) * q ^ 2 := by ring
        _ ≤ (C4 * 1) * q ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratehalf hC4) (sq_nonneg q)
        _ = C4 * q ^ 2 := by ring
    have hmix : 2 * Cmix * y * z * q ≤
        e * z ^ 2 + Gmix * y ^ 2 * q ^ 2 := by
      calc
        2 * Cmix * y * z * q = 2 * z * (Cmix * y * q) := by ring
        _ ≤ e * z ^ 2 + e⁻¹ * (Cmix * y * q) ^ 2 := two_mul_le_eps he
        _ = e * z ^ 2 + Gmix * y ^ 2 * q ^ 2 := by
          dsimp only [Gmix]
          ring
    have htop : 2 * C5 * rate * z ^ 2 ≤ e * z ^ 2 :=
      mul_le_mul_of_nonneg_right hC5rate (sq_nonneg z)
    have hp' :
        |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| ≤
          C4 * rate * q ^ 2 + Cmix * y * z * q + C5 * rate * z ^ 2 := by
      have hYp : Yp = operatorFieldApply (I := I) (M := M) g 4 2
          (lieDecomposition2 (I := I) (M := M) g T hdelta hdeltaZ s +
            (-2 * s : ℝ) • RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
              (I := I) (M := M) g gs T) HLT := by
        dsimp only [Yp, B]
        congr 1
        module
      rw [hYp]
      simpa only [V, LT, HLT, gs, rate, y, q, z] using hp
    calc
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yp.toFun| ≤
          2 * (C4 * rate * q ^ 2 + Cmix * y * z * q +
            C5 * rate * z ^ 2) :=
        mul_le_mul_of_nonneg_left hp' (by norm_num)
      _ = 2 * C4 * rate * q ^ 2 + 2 * Cmix * y * z * q +
          2 * C5 * rate * z ^ 2 := by ring
      _ ≤ C4 * q ^ 2 + (e * z ^ 2 + Gmix * y ^ 2 * q ^ 2) +
          e * z ^ 2 := add_le_add (add_le_add hlow hmix) htop
      _ = C4 * q ^ 2 + 2 * e * z ^ 2 + Gmix * y ^ 2 * q ^ 2 := by ring
  have hdefect' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yd.toFun| ≤
        e * z ^ 2 + Gd * y ^ 4 := by
    simpa only [Yd, B, C, Gcurv, V, LT, gs, y, z] using hd
  have hcorner' :
      2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
          |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
        e * z ^ 2 + Gcorner * y ^ 2 * q ^ 2 := by
    have hk' :
        2 * (|tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P20.toFun| +
            |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11L.toFun| +
            |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun P11R.toFun|) ≤
          Gk * y * q * z := by
      simpa only [P20, P11L, P11R, Tr, HT, B, gs, V, LT, y, q, z] using hk
    calc
      _ ≤ Gk * y * q * z := hk'
      _ = 2 * z * ((Gk * y * q) / 2) := by ring
      _ ≤ e * z ^ 2 + e⁻¹ * ((Gk * y * q) / 2) ^ 2 := two_mul_le_eps he
      _ ≤ e * z ^ 2 + Gcorner * y ^ 2 * q ^ 2 := by
        refine add_le_add le_rfl ?_
        calc
          e⁻¹ * ((Gk * y * q) / 2) ^ 2 =
              (1 / 4 : ℝ) * (Gcorner * y ^ 2 * q ^ 2) := by
            dsimp only [Gcorner]
            ring
          _ ≤ 1 * (Gcorner * y ^ 2 * q ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = Gcorner * y ^ 2 * q ^ 2 := one_mul _
  have hpeel := ricciDeTurck_remainder_centered_commutator_decomposition (I := I) (M := M) g gBase T hTsymm
    (lt_of_le_of_lt hdelta_third (by norm_num)) hdelta hdeltaZ s hs
  have hgs : metricPerturbationPathFromZero (I := I) (M := M) g T hdelta s = gs :=
    metricComparisonEndomorphism_pairing_balance (I := I) (M := M) g T
      (lt_of_le_of_lt hdelta_third (by norm_num)) hdelta hdeltaZ hs
  dsimp only at hpeel
  rw [hgs] at hpeel
  have hpeel' : J = Yc + Yp - Yd - P20 - P11L - P11R - Cross := by
    simpa only [J, Cross, Yc, Yp, Yd, A, B, C, Gcurv, P20, P11L, P11R,
      Tr, PairComm, Z, Q, HLT, HT, LT, K0, R0, gs] using hpeel
  have hnf : J + Cross = Yc + Yp - Yd - P20 - P11L - P11R := by
    rw [hpeel']
    module
  have hcarrier' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun Yc.toFun| ≤
        e * z ^ 2 + Lc := by
    simpa only [Yc, V, A, LT, e, z] using hcarrier
  have hfinal := center_sum_h5 (I := I) (M := M) g V J Cross Yc Yp Yd
    P20 P11L P11R eta e Lc C4 Gmix Gd Gcorner G y q z rfl rfl
    hC4 hGmix hGd hGcorner hnf hcarrier' hprincipal' hdefect' hcorner'
  generalize hleft :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun (J + Cross).toFun| = lhs
      at hfinal ⊢
  generalize hright :
      eta * z ^ 2 + Lc + G * (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) = rhs
      at hfinal ⊢
  exact hfinal

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/CenteredTopOrderH5Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderH5Bounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
  (ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four covariantJetNormSq
    covariantJetNormSq_add_le)
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Sobolev (iteratedCovGrad)
open DifferentialGeometry.Analysis.Spectral
  (operatorFieldApply ccTensorToHs ccToHs_norm_mono covsum_hs_three
    deTurckMetricPrincipalDefectTotal h3CovsumC h3CovsumC_nonneg hs2_fiber_sq_action
    hs2FibreActionC hs2FibreAct_nonneg hsJet_le hs_le_jet norm_ccHs_eq_smoothHs oneMinusConnLapSmooth
    oneMinusConnLapSmoothIter metricPrincipalDefectCurvCoeff smoothCcToTensorHs
    smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap smoothCcToTensorHs_coeff
    tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
    tensorL2Inner_eq_tsum_l2Coeff_cross tensorResolventL2_isCompactOperator)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem oneMinusConnLapSmooth_pair_h5_h3
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2) :
    |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ *
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ := by
  classical
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T := oneMinusConnLapSmooth (I := I) g 0 2 LT
  let L3T := oneMinusConnLapSmooth (I := I) g 0 2 L2T
  let LY := oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hL2iter : L2T = oneMinusConnLapSmoothIter (I := I) g 0 2 2 T := by
    simp only [L2T, LT, oneMinusConnLapSmoothIter]
  have hL3iter : L3T = oneMinusConnLapSmoothIter (I := I) g 0 2 3 T := by
    simp only [L3T, L2T, LT, oneMinusConnLapSmoothIter]
  have hLYiter : LY = oneMinusConnLapSmoothIter (I := I) g 0 2 1 Y := by
    simp only [LY, oneMinusConnLapSmoothIter]
  have hinner :
      tensorL2Inner (I := I) (M := M) g 0 2 L3T.toFun LY.toFun =
        (inner ℝ
          (smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) L2T)
          (smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) LY) : ℝ) := by
    rw [tensorL2Inner_eq_tsum_l2Coeff_cross
      (I := I) (M := M) g 2 L3T LY,
      TensorHs.inner_def]
    refine tsum_congr (fun i => ?_)
    rw [smoothCcToTensorHs_coeff, smoothCcToTensorHs_coeff,
      hL2iter, hLYiter, hL3iter,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
        (I := I) (M := M) g
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) T i 2,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
        (I := I) (M := M) g
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) Y i 1,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
        (I := I) (M := M) g
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) T i 3]
    unfold tensorSobolevWeight
    rw [Real.rpow_natCast]
    ring
  have hTnorm :
      ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) L2T‖ =
        ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ := by
    rw [norm_ccHs_eq_smoothHs]
    have h5 := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 3 T
    have h3 := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 1 LT
    have h5' :
        ‖smoothCcToTensorHs (I := I) (M := M) g (5 : ℝ) T‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) LT‖ := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using h5
    have h3' :
        ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) LT‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) L2T‖ := by
      simpa only [L2T, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using h3
    exact (h5'.trans h3').symm
  have hYnorm :
      ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) LY‖ =
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ := by
    rw [norm_ccHs_eq_smoothHs]
    have h3 := smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
      (I := I) (M := M) g 1 Y
    have h3' :
        ‖smoothCcToTensorHs (I := I) (M := M) g (3 : ℝ) Y‖ =
          ‖smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) LY‖ := by
      simpa only [LY, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] using h3
    exact h3'.symm
  change |tensorL2Inner (I := I) (M := M) g 0 2 L3T.toFun LY.toFun| ≤ _
  rw [hinner, ← hTnorm, ← hYnorm]
  exact abs_real_inner_le_norm _ _

theorem ricciDeTurck_low_order_path_action_h3_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Lambda : ℝ}
    (hLambda : 1 ≤ Lambda) :
    ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Lambda →
      (∀ a : ℕ, a ≤ 3 →
        MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Lambda) →
      ∃ D : ℝ, 0 ≤ D ∧
        ∀ (T : SmoothCcTensor g 0 2)
          (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
            ccTensorBilin (I := I) g T x u v =
              ccTensorBilin (I := I) g T x v u)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) delta)
            (hdeltaZ : gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) delta)
            {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
          ∀ {R : ℝ}, R ≤ 1 →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          let A := RicciDeTurckLowOrder.pathIntegrand
              (I := I) (M := M) g gBase T hdelta hdeltaZ s +
            metricPrincipalDefectCurvCoeff (I := I) g g
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ)
              (operatorFieldApply (I := I) (M := M) g 2 2 A T)‖ ≤
            D *
              (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
                ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
                  ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ +
                ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
                  ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
                  ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖) := by
  obtain ⟨Ca, hCa, happ⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Lambda 0 2 2
  obtain ⟨Cm0, hCm0, hmor0⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hLambda 0 2
  obtain ⟨Cm2, hCm2, hmor2⟩ :=
    morreyRS_uniform (I := I) (M := M) hDim gBase hLambda 2 2
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hLambda
  let Ct : ℝ := hs2FibreActionC Cm0 Kcurv.rankTwo
  let Cj : ℝ := h3CovsumC Kcurv.rankTwo Kcurv.rankThree
  have hCt : 0 ≤ Ct := by
    dsimp only [Ct]
    exact hs2FibreAct_nonneg hCm0 _
  have hCj : 0 ≤ Cj := by
    dsimp only [Cj]
    exact h3CovsumC_nonneg _ _
  intro g hEq hjet
  obtain ⟨hact2, hact3⟩ := hKcurv.bounds g hEq hjet
  obtain ⟨K0, K2, hK0, hK2, hself⟩ :=
    selfLowJetQBackground (I := I) (M := M) hDim g gBase
  obtain ⟨C3, hC3, hjet3⟩ := hsJet_le (I := I) (M := M) g 2 3
  obtain ⟨C4, hC4, hjet4⟩ := hsJet_le (I := I) (M := M) g 2 4
  obtain ⟨Ch, hCh, hhs⟩ := hs_le_jet (I := I) (M := M) g 2 3
  let A3 : ℝ := (K0 3 + K2 3 * C3 ^ 2) * (1 + C4 ^ 2)
  let A2 : ℝ := (K0 2 + K2 2 * C3 ^ 2) * (1 + C3 ^ 2)
  let Jc3 : ℝ := covariantJetNormSq (I := I) (M := M) g 3
    (metricPrincipalDefectCurvCoeff (I := I) g g)
  let Jc2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricPrincipalDefectCurvCoeff (I := I) g g)
  let B3 : ℝ := 2 * (A3 + Jc3)
  let B2 : ℝ := 2 * (A2 + Jc2)
  let K3 : ℝ := Ca * Ct ^ 2 * B3
  let K2a : ℝ := Ca * Cm2 ^ 2 * B2 * Cj ^ 2
  let K : ℝ := 2 * (K3 + K2a)
  let D : ℝ := 2 * Ch * Real.sqrt K
  have hA3 : 0 ≤ A3 := by
    dsimp only [A3]
    exact mul_nonneg
      (add_nonneg (hK0 3) (mul_nonneg (hK2 3) (sq_nonneg C3)))
      (add_nonneg (by norm_num) (sq_nonneg C4))
  have hA2 : 0 ≤ A2 := by
    dsimp only [A2]
    exact mul_nonneg
      (add_nonneg (hK0 2) (mul_nonneg (hK2 2) (sq_nonneg C3)))
      (add_nonneg (by norm_num) (sq_nonneg C3))
  have hJc3 : 0 ≤ Jc3 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJc2 : 0 ≤ Jc2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB3 : 0 ≤ B3 := mul_nonneg (by norm_num) (add_nonneg hA3 hJc3)
  have hB2 : 0 ≤ B2 := mul_nonneg (by norm_num) (add_nonneg hA2 hJc2)
  have hK3 : 0 ≤ K3 := by dsimp only [K3]; positivity
  have hK2a : 0 ≤ K2a := by dsimp only [K2a]; positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by norm_num) (add_nonneg hK3 hK2a)
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (mul_nonneg (by norm_num) hCh) (Real.sqrt_nonneg _)
  refine ⟨D, hD, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ s hs
    R hRone hT2
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let S : SmoothCcTensor g 2 2 := RicciDeTurckLowOrder.pathIntegrand
    (I := I) (M := M) g gBase T hdelta hdeltaZ s
  let C : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
  let A : SmoothCcTensor g 2 2 := S + C
  let Y : SmoothCcTensor g 0 2 := operatorFieldApply (I := I) (M := M) g 2 2 A T
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hxy : x ≤ y := by
    dsimp only [x, y]
    exact ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have hxone : x ≤ 1 := hT2.trans hRone
  have hinterp : y ^ 2 ≤ x * q := by
    dsimp only [x, y, q]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hsum4 :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ≤ C3 * y := by
    simpa only [y, Nat.reduceAdd, Nat.cast_ofNat] using hjet3 T
  have hsq4 :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (C3 * y) ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
      _ ≤ (C3 * y) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg _) hsum4 2
  have hsum5 :
      ∑ j ∈ Finset.range 5,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ≤ C4 * q := by
    simpa only [q, Nat.reduceAdd, Nat.cast_ofNat] using hjet4 T
  have hsq5 :
      ∑ j ∈ Finset.range 5,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (C4 * q) ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 5,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
      _ ≤ (C4 * q) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg _) hsum5 2
  have hshift :
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 ≤
            (C3 * y) ^ 2 := by
    refine (show
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 ≤
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.reduceAdd]
      nlinarith [sq_nonneg ‖iteratedCovGrad (I := I) g 0 2 0 T‖]).trans hsq4
  have hS3 : covariantJetNormSq (I := I) (M := M) g 3 S ≤
      A3 * (1 + y ^ 2) * (1 + q ^ 2) := by
    have hraw := hself T hTsymm hdelta0 hdelta_le hdelta hdeltaZ 3 s hs
    let U : ℝ := ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2
    let V : ℝ := ∑ j ∈ Finset.range 5,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2
    have hU : U ≤ (C3 * y) ^ 2 := by simpa only [U] using hshift
    have hV : V ≤ (C4 * q) ^ 2 := by simpa only [V] using hsq5
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hfirst : K0 3 + K2 3 * U ≤ K0 3 + K2 3 * (C3 * y) ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (hK2 3))
    have hsecond : 1 + V ≤ 1 + (C4 * q) ^ 2 := add_le_add le_rfl hV
    have hfactor1 : K0 3 + K2 3 * (C3 * y) ^ 2 ≤
        (K0 3 + K2 3 * C3 ^ 2) * (1 + y ^ 2) := by
      calc
        _ ≤ (K0 3 + K2 3 * (C3 * y) ^ 2) +
            (K2 3 * C3 ^ 2 + K0 3 * y ^ 2) :=
          le_add_of_nonneg_right (add_nonneg
            (mul_nonneg (hK2 3) (sq_nonneg C3))
            (mul_nonneg (hK0 3) (sq_nonneg y)))
        _ = _ := by ring
    have hfactor2 : 1 + (C4 * q) ^ 2 ≤
        (1 + C4 ^ 2) * (1 + q ^ 2) := by
      calc
        _ ≤ (1 + (C4 * q) ^ 2) + (C4 ^ 2 + q ^ 2) :=
          le_add_of_nonneg_right (add_nonneg (sq_nonneg C4) (sq_nonneg q))
        _ = _ := by ring
    calc
      covariantJetNormSq (I := I) (M := M) g 3 S ≤
          (K0 3 + K2 3 * U) * (1 + V) := by
        simpa only [S, U, V, Nat.reduceAdd] using hraw
      _ ≤ (K0 3 + K2 3 * (C3 * y) ^ 2) *
          (1 + (C4 * q) ^ 2) :=
        mul_le_mul hfirst hsecond (add_nonneg (by norm_num) hV0)
          (add_nonneg (hK0 3)
            (mul_nonneg (hK2 3) (sq_nonneg (C3 * y))))
      _ ≤ A3 * (1 + y ^ 2) * (1 + q ^ 2) := by
        calc
          _ ≤ ((K0 3 + K2 3 * C3 ^ 2) * (1 + y ^ 2)) *
              ((1 + C4 ^ 2) * (1 + q ^ 2)) :=
            mul_le_mul hfactor1 hfactor2
              (add_nonneg (by norm_num) (sq_nonneg (C4 * q)))
              (mul_nonneg
                (add_nonneg (hK0 3) (mul_nonneg (hK2 3) (sq_nonneg C3)))
                (add_nonneg (by norm_num) (sq_nonneg y)))
          _ = A3 * (1 + y ^ 2) * (1 + q ^ 2) := by
            dsimp only [A3]
            ring
  have hS2 : covariantJetNormSq (I := I) (M := M) g 2 S ≤
      A2 * (1 + y ^ 2) ^ 2 := by
    have hraw := hself T hTsymm hdelta0 hdelta_le hdelta hdeltaZ 2 s hs
    let U : ℝ := ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2
    let V : ℝ := ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2
    have hU : U ≤ (C3 * y) ^ 2 := by simpa only [U] using hshift
    have hV : V ≤ (C3 * y) ^ 2 := by simpa only [V] using hsq4
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hfirst : K0 2 + K2 2 * U ≤ K0 2 + K2 2 * (C3 * y) ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (hK2 2))
    have hsecond : 1 + V ≤ 1 + (C3 * y) ^ 2 := add_le_add le_rfl hV
    have hfactor1 : K0 2 + K2 2 * (C3 * y) ^ 2 ≤
        (K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2) := by
      calc
        _ ≤ (K0 2 + K2 2 * (C3 * y) ^ 2) +
            (K2 2 * C3 ^ 2 + K0 2 * y ^ 2) :=
          le_add_of_nonneg_right (add_nonneg
            (mul_nonneg (hK2 2) (sq_nonneg C3))
            (mul_nonneg (hK0 2) (sq_nonneg y)))
        _ = _ := by ring
    have hfactor2 : 1 + (C3 * y) ^ 2 ≤
        (1 + C3 ^ 2) * (1 + y ^ 2) := by
      calc
        _ ≤ (1 + (C3 * y) ^ 2) + (C3 ^ 2 + y ^ 2) :=
          le_add_of_nonneg_right (add_nonneg (sq_nonneg C3) (sq_nonneg y))
        _ = _ := by ring
    calc
      covariantJetNormSq (I := I) (M := M) g 2 S ≤
          (K0 2 + K2 2 * U) * (1 + V) := by
        simpa only [S, U, V, Nat.reduceAdd] using hraw
      _ ≤ (K0 2 + K2 2 * (C3 * y) ^ 2) *
          (1 + (C3 * y) ^ 2) :=
        mul_le_mul hfirst hsecond (add_nonneg (by norm_num) hV0)
          (add_nonneg (hK0 2)
            (mul_nonneg (hK2 2) (sq_nonneg (C3 * y))))
      _ ≤ A2 * (1 + y ^ 2) ^ 2 := by
        calc
          _ ≤ ((K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2)) *
              ((1 + C3 ^ 2) * (1 + y ^ 2)) :=
            mul_le_mul hfactor1 hfactor2
              (add_nonneg (by norm_num) (sq_nonneg (C3 * y)))
              (mul_nonneg
                (add_nonneg (hK0 2) (mul_nonneg (hK2 2) (sq_nonneg C3)))
                (add_nonneg (by norm_num) (sq_nonneg y)))
          _ = A2 * (1 + y ^ 2) ^ 2 := by
            dsimp only [A2]
            ring
  have hF3one : 1 ≤ (1 + y ^ 2) * (1 + q ^ 2) := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ (1 + y ^ 2) * (1 + q ^ 2) :=
        mul_le_mul (le_add_of_nonneg_right (sq_nonneg y))
          (le_add_of_nonneg_right (sq_nonneg q)) (by norm_num)
          (add_nonneg (by norm_num) (sq_nonneg y))
  have hF2one : 1 ≤ (1 + y ^ 2) ^ 2 := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ (1 + y ^ 2) * (1 + y ^ 2) :=
        mul_le_mul (le_add_of_nonneg_right (sq_nonneg y))
          (le_add_of_nonneg_right (sq_nonneg y)) (by norm_num)
          (add_nonneg (by norm_num) (sq_nonneg y))
      _ = (1 + y ^ 2) ^ 2 := by ring
  have hAjet3 : covariantJetNormSq (I := I) (M := M) g 3 A ≤
      B3 * (1 + y ^ 2) * (1 + q ^ 2) := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 3 S + Jc3) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 3 S C
      _ ≤ 2 * (A3 * ((1 + y ^ 2) * (1 + q ^ 2)) +
          Jc3 * ((1 + y ^ 2) * (1 + q ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · simpa only [mul_assoc] using hS3
        · calc
            Jc3 = Jc3 * 1 := (mul_one Jc3).symm
            _ ≤ Jc3 * ((1 + y ^ 2) * (1 + q ^ 2)) :=
              mul_le_mul_of_nonneg_left hF3one hJc3
      _ = B3 * (1 + y ^ 2) * (1 + q ^ 2) := by
        dsimp only [B3]
        ring
  have hAjet2 : covariantJetNormSq (I := I) (M := M) g 2 A ≤
      B2 * (1 + y ^ 2) ^ 2 := by
    calc
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 S + Jc2) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 S C
      _ ≤ 2 * (A2 * (1 + y ^ 2) ^ 2 + Jc2 * (1 + y ^ 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add hS2
        calc
          Jc2 = Jc2 * 1 := (mul_one Jc2).symm
          _ ≤ Jc2 * (1 + y ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hF2one hJc2
      _ = B2 * (1 + y ^ 2) ^ 2 := by
        dsimp only [B2]
        ring
  let Ap : ℝ := Cm2 * Real.sqrt B2 * (1 + y ^ 2)
  have hAp : 0 ≤ Ap := by dsimp only [Ap]; positivity
  have hApt : ∀ z : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 z (A.toSection z) ≤
        Ap ^ 2 := by
    intro z
    have hm := hmor2 g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) A z
    calc
      _ ≤ Cm2 ^ 2 * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 2 2 j A‖ ^ 2 := hm
      _ ≤ Cm2 ^ 2 * (B2 * (1 + y ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hAjet2 (sq_nonneg Cm2)
      _ = Ap ^ 2 := by
        dsimp only [Ap]
        rw [show (Cm2 * Real.sqrt B2 * (1 + y ^ 2)) ^ 2 =
            Cm2 ^ 2 * (Real.sqrt B2) ^ 2 * (1 + y ^ 2) ^ 2 by ring,
          Real.sq_sqrt hB2]
        ring
  have hmor0' : ∀ (U : SmoothCcTensor g 0 2) (z : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 2 z (U.toSection z) ≤
        Cm0 ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 2 j U‖ ^ 2 := by
    intro U z
    rw [hDim]
    norm_num
    exact hmor0 g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) U z
  have hTpt : ∀ z : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 z (T.toSection z) ≤
        (Ct * x) ^ 2 := by
    intro z
    calc
      _ ≤ Ct ^ 2 * x ^ 2 := by
        simpa only [Ct, x] using
          hs2_fiber_sq_action (I := I) (M := M) hDim g hact2 hmor0' T z
      _ = (Ct * x) ^ 2 := by ring
  have hTjet :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (Cj * y) ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
      _ ≤ (Cj * y) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ => norm_nonneg _)
        (by simpa only [Cj, y] using
          covsum_hs_three (I := I) (M := M) g 2 hact2 hact3 T) 2
  let P2 : ℝ := y ^ 2 + (x * q) ^ 2 + (x * y * q) ^ 2
  have hP2 : 0 ≤ P2 := by dsimp only [P2]; positivity
  have hx2y2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have hx2one : x ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hx hxone 2
  have hy4 : y ^ 4 ≤ (x * q) ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg y) hinterp 2
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ ≤ (x * q) ^ 2 := h
  have hy6 : y ^ 6 ≤ (x * y * q) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hy4 (sq_nonneg y)
    calc
      y ^ 6 = y ^ 2 * y ^ 4 := by ring
      _ ≤ y ^ 2 * (x * q) ^ 2 := h
      _ = (x * y * q) ^ 2 := by ring
  have hcore3 : x ^ 2 * (1 + y ^ 2) * (1 + q ^ 2) ≤ 2 * P2 := by
    dsimp only [P2]
    nlinarith only [hx2y2,
      mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hx2one),
      sq_nonneg (x * q), sq_nonneg (x * y * q)]
  have hcore2 : y ^ 2 * (1 + y ^ 2) ^ 2 ≤ 2 * P2 := by
    dsimp only [P2]
    nlinarith only [hy4, hy6, sq_nonneg y, sq_nonneg (x * q),
      sq_nonneg (x * y * q)]
  have hYjet : covariantJetNormSq (I := I) (M := M) g 3 Y ≤ K * P2 := by
    have happRaw := happ g hEq A T Ap (Ct * x)
      hAp (mul_nonneg hCt hx) hApt hTpt
    change (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j Y‖ ^ 2) ≤ _
    refine happRaw.trans ?_
    calc
      Ca * ((Ct * x) ^ 2 * ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 2 2 j A‖ ^ 2 +
          Ap ^ 2 * ∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
          K3 * (x ^ 2 * (1 + y ^ 2) * (1 + q ^ 2)) +
            K2a * (y ^ 2 * (1 + y ^ 2) ^ 2) := by
        rw [show K3 * (x ^ 2 * (1 + y ^ 2) * (1 + q ^ 2)) +
            K2a * (y ^ 2 * (1 + y ^ 2) ^ 2) =
          Ca * (Ct ^ 2 * x ^ 2 *
              (B3 * (1 + y ^ 2) * (1 + q ^ 2)) +
            (Cm2 ^ 2 * B2 * (1 + y ^ 2) ^ 2) *
              (Cj ^ 2 * y ^ 2)) by
          dsimp only [K3, K2a]
          ring]
        apply mul_le_mul_of_nonneg_left _ hCa
        apply add_le_add
        · calc
            (Ct * x) ^ 2 * ∑ j ∈ Finset.range 4,
                ‖iteratedCovGrad (I := I) g 2 2 j A‖ ^ 2 ≤
                (Ct * x) ^ 2 *
                  (B3 * (1 + y ^ 2) * (1 + q ^ 2)) :=
              mul_le_mul_of_nonneg_left hAjet3 (sq_nonneg (Ct * x))
            _ = Ct ^ 2 * x ^ 2 *
                (B3 * (1 + y ^ 2) * (1 + q ^ 2)) := by ring
        · calc
            Ap ^ 2 * ∑ j ∈ Finset.range 4,
                ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤
                Ap ^ 2 * (Cj * y) ^ 2 :=
              mul_le_mul_of_nonneg_left hTjet (sq_nonneg Ap)
            _ = (Cm2 ^ 2 * B2 * (1 + y ^ 2) ^ 2) *
                (Cj ^ 2 * y ^ 2) := by
              dsimp only [Ap]
              rw [show (Cm2 * Real.sqrt B2 * (1 + y ^ 2)) ^ 2 =
                  Cm2 ^ 2 * (Real.sqrt B2) ^ 2 * (1 + y ^ 2) ^ 2 by ring,
                Real.sq_sqrt hB2]
              ring
      _ ≤ K * P2 := by
        have h3 := mul_le_mul_of_nonneg_left hcore3 hK3
        have h2 := mul_le_mul_of_nonneg_left hcore2 hK2a
        dsimp only [K]
        nlinarith only [h3, h2]
  let P : ℝ := y + x * q + x * y * q
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hP2P : P2 ≤ P ^ 2 := by
    dsimp only [P2, P]
    nlinarith only [mul_nonneg hy (mul_nonneg hx hq),
      mul_nonneg hy (mul_nonneg (mul_nonneg hx hy) hq),
      mul_nonneg (mul_nonneg hx hq) (mul_nonneg (mul_nonneg hx hy) hq)]
  have hYjet' : covariantJetNormSq (I := I) (M := M) g 3 Y ≤
      (Real.sqrt K * P) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
    exact hYjet.trans (mul_le_mul_of_nonneg_left hP2P hK)
  let JY : ℝ := ∑ j ∈ Finset.range 4,
    ‖iteratedCovGrad (I := I) g 0 2 j Y‖
  have hJY0 : 0 ≤ JY := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hJYsq : JY ^ 2 ≤ 4 * covariantJetNormSq (I := I) (M := M) g 3 Y := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := Finset.range 4)
      (f := fun j => ‖iteratedCovGrad (I := I) g 0 2 j Y‖)
    simpa only [JY, Finset.card_range, Nat.cast_ofNat, covariantJetNormSq,
      Nat.reduceAdd] using h
  have hJY : JY ≤ 2 * (Real.sqrt K * P) := by
    nlinarith only [hJYsq.trans
      (mul_le_mul_of_nonneg_left hYjet' (by norm_num)), hJY0,
      mul_nonneg (Real.sqrt_nonneg K) hP]
  change ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ ≤ D * P
  calc
    _ ≤ Ch * JY := by
      simpa only [JY, Nat.reduceAdd, Nat.cast_ofNat] using hhs Y
    _ ≤ Ch * (2 * (Real.sqrt K * P)) :=
      mul_le_mul_of_nonneg_left hJY hCh
    _ = D * P := by
      dsimp only [D]
      ring

theorem fifth_order_energy_pairing_bound_of_h3_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2) {eta D : ℝ}
    (heta : 0 < eta)
    (hT2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1)
    (hY : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ ≤
      D *
        (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ +
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖)) :
    2 * |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
        8 * eta⁻¹ * D ^ 2 *
          (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
              ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2) := by
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  let P : ℝ := y + x * q + x * y * q
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hxone : x ≤ 1 := by simpa only [x] using hT2
  have hyq : y ≤ q := by
    dsimp only [y, q]
    exact ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have hPsmall : P ≤ 2 * q + y * q := by
    dsimp only [P]
    have hxq : x * q ≤ q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hxone hq
    have hxyq : x * y * q ≤ y * q := by
      have hxy : x * y ≤ y := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hxone hy
      exact mul_le_mul_of_nonneg_right hxy hq
    linarith
  have hP2 : P ^ 2 ≤ 8 * (q ^ 2 + y ^ 2 * q ^ 2) := by
    have hP0 : 0 ≤ P := by dsimp only [P]; positivity
    have hs := pow_le_pow_left₀ hP0 hPsmall 2
    nlinarith [hs, sq_nonneg (2 * q - y * q),
      mul_nonneg (sq_nonneg y) (sq_nonneg q)]
  have hpair := oneMinusConnLapSmooth_pair_h5_h3
    (I := I) (M := M) g T Y
  have hraw :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2
              (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
          (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        2 * z * (D * P) := by
    calc
      _ ≤ 2 * (z *
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [z] using hpair) (by norm_num)
      _ ≤ 2 * (z * (D * P)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa only [P, x, y, q] using hY) hz)
          (by norm_num)
      _ = 2 * z * (D * P) := by ring
  have hinv : 0 ≤ eta⁻¹ := inv_nonneg.mpr heta.le
  have hDP2 : (D * P) ^ 2 ≤
      8 * D ^ 2 * (q ^ 2 + y ^ 2 * q ^ 2) := by
    calc
      (D * P) ^ 2 = D ^ 2 * P ^ 2 := by ring
      _ ≤ D ^ 2 * (8 * (q ^ 2 + y ^ 2 * q ^ 2)) :=
        mul_le_mul_of_nonneg_left hP2 (sq_nonneg D)
      _ = 8 * D ^ 2 * (q ^ 2 + y ^ 2 * q ^ 2) := by ring
  have hyoung : 2 * z * (D * P) ≤
      eta * z ^ 2 + eta⁻¹ * (D * P) ^ 2 := by
    have hs := mul_nonneg hinv (sq_nonneg (eta * z - D * P))
    have hexpand : eta⁻¹ * (eta * z - D * P) ^ 2 =
        eta * z ^ 2 - 2 * z * (D * P) + eta⁻¹ * (D * P) ^ 2 := by
      field_simp [ne_of_gt heta]
      ring
    rw [hexpand] at hs
    linarith
  calc
    _ ≤ 2 * z * (D * P) := hraw
    _ ≤ eta * z ^ 2 + eta⁻¹ * (D * P) ^ 2 := hyoung
    _ ≤ eta * z ^ 2 +
        eta⁻¹ * (8 * D ^ 2 * (q ^ 2 + y ^ 2 * q ^ 2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hDP2 hinv)
    _ = eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
        8 * eta⁻¹ * D ^ 2 *
          (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
              ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2) := by
      dsimp only [z, y, q]
      ring

theorem ricciDeTurck_remainder_pairing_h5_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Lambda : ℝ}
    (hLambda : 1 ≤ Lambda) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Lambda →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Lambda) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
              ∀ {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
              let R0 := rhsDecomposition0 (I := I) (M := M) g gBase T
                hdelta hdeltaZ s
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
                ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                  ricciDecompositionQA ricciDecompositionQB lieDecompositionQ lieDecompositionEps s
              let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
              let Cross :=
                operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
              let PairComm :=
                oneMinusConnLapSmooth (I := I) g 0 2 Z -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
              let C : SmoothCcTensor g 4 2 :=
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
              let J :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
                  PairComm +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
              let V := oneMinusConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmooth (I := I) g 0 2 LT)
              2 * |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (J + Cross).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
                  G *
                    (‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
                        ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hcenter⟩ :=
    ricciDeTurck_remainder_pairing_h5_bound_of_low_order_action_pairing_bound (I := I) (M := M)
      hDim gBase hLambda heta
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨Gd, hGd, hcenterG⟩ := hcenter g hEq hjet
  obtain ⟨D, hD, hcarrier⟩ :=
    ricciDeTurck_low_order_path_action_h3_bound (I := I) (M := M) hDim gBase hLambda g hEq hjet
  let e : ℝ := eta / 5
  let Gc : ℝ := 8 * e⁻¹ * D ^ 2
  let G : ℝ := Gc + Gd
  have he : 0 < e := by dsimp only [e]; positivity
  have hGc : 0 ≤ Gc := by
    dsimp only [Gc]
    exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr he.le))
      (sq_nonneg D)
  have hG : 0 ≤ G := add_nonneg hGc hGd
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ s hs
    R hR hRle hT2
  let A : SmoothCcTensor g 2 2 :=
    RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g gBase T hdelta hdeltaZ s +
      metricPrincipalDefectCurvCoeff (I := I) g g
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 A T
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  have hdelta_third : delta ≤ 1 / 3 := hdelta_le.trans hdelta2third
  have hRone : R ≤ 1 := hRle.trans hR2one
  have hY := hcarrier T hTsymm hdelta_third hdelta0
    hdelta hdeltaZ hs hRone hT2
  have hpair := fifth_order_energy_pairing_bound_of_h3_action_bound
    (I := I) (M := M) g T Y (eta := e) he (hT2.trans hRone) (by
      simpa only [A, Y] using hY)
  have hpair' :
      2 * |tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2
              (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
          (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        (eta / 5) *
            ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
          Gc * (q ^ 2 + y ^ 2 * q ^ 2) := by
    simpa only [e, Gc, q] using hpair
  have hassembled := hcenterG T hTsymm hdelta_le hdelta0
    hdelta hdeltaZ hs hR hRle hT2
      (Lc := Gc * (q ^ 2 + y ^ 2 * q ^ 2)) (by
        simpa only [Y, A, q, y] using hpair')
  dsimp only at hassembled ⊢
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg _
  have hyq2 : 0 ≤ y ^ 2 * q ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy4 : 0 ≤ y ^ 4 := by positivity
  calc
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
        Gc * (q ^ 2 + y ^ 2 * q ^ 2) +
          Gd * (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
      simpa only [q, y] using hassembled
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
        G * (q ^ 2 + y ^ 2 * q ^ 2 + y ^ 4) := by
      dsimp only [G]
      nlinarith [mul_nonneg hGc hy4]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Pairing/TopOrderH5Bounds.lean ======
