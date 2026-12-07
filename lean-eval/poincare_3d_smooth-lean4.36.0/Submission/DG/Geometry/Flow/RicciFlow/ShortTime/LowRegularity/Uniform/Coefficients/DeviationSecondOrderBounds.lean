-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Coefficient/DimensionBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/DeviationSecondOrderBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CometricTraceSelf
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition
import Submission.DG.Analysis.Estimates.ProductBounds
import Submission.DG.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Permutation.FiberNorm
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.InverseSecondOrderBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Coefficient/DimensionBound.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def pccJetC (i : ℕ) : ℝ :=
  operatorFieldApplicationGdiag (E := E) i * (Module.finrank ℝ E : ℝ) ^ 8

def ricciJetC (i : ℕ) : ℝ := (10 / 4 : ℝ) * pccJetC (E := E) i

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem pccJetC_nonneg (i : ℕ) : 0 ≤ pccJetC (E := E) i := by
  exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) (by positivity)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem ricciJetC_nonneg (i : ℕ) : 0 ≤ ricciJetC (E := E) i := by
  exact mul_nonneg (by norm_num) (pccJetC_nonneg (E := E) i)

omit [SigmaCompactSpace M] in
theorem pcc_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  have h := pcc_riemannianFiberNormSq_of_bound (I := I) (M := M) g₀ g₁
    (K := (Module.finrank ℝ E : ℝ) ^ 6) (by positivity)
    (fun b => cometricTrace_riemannianFiberNormSq (I := I) (M := M) g₀ b) i x
  convert h using 1
  simp only [pccJetC]
  ring

omit [SigmaCompactSpace M] in
theorem ricci_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
            - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)).toSection x) ≤
      ricciJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  refine (ricci_sub_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ i x).trans ?_
  calc
    _ ≤ (10 / 4 : ℝ) * (pccJetC (E := E) i *
          ∑ j ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x)) :=
      mul_le_mul_of_nonneg_left (pcc_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i x) (by norm_num)
    _ = ricciJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
      simp only [ricciJetC]
      ring

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceCoeff_sub_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g₀ g₁ -
        traceHessianCoeff (I := I) (M := M) g₀ g₀ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
        traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    traceHessianCoeff_toSection, traceHessianCoeff_toSection,
    reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, reindexCoefficientInputSlotsFiber_apply,
    deTurckPrincipalCometricCoeff_toSection_clm_eq,
    sub_apply, traceHessianFib, traceHessianFib,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    domDomCongrFib_apply]

omit [SigmaCompactSpace M] in
theorem trace_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 4 2 i
          (traceHessianCoeff (I := I) (M := M) g₀ g₁ -
            traceHessianCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  rw [traceCoeff_sub_eq (I := I) (M := M) g₀ g₁,
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
      traceHessianSlotPerm i x]
  exact pcc_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem jetL2_of_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (A : SmoothCcTensor g 4 2)
    (B : SmoothCcTensor g 2 2) (C : ℝ) (i : ℕ)
    (h : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((iteratedCovGrad (I := I) g 4 2 i A).toSection x) ≤
        C * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
            ((iteratedCovGrad (I := I) g 2 2 j B).toSection x)) :
    ‖iteratedCovGrad (I := I) g 4 2 i A‖ ^ 2 ≤
      C * ∑ j ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g 2 2 j B‖ ^ 2 := by
  have hF_int : MeasureTheory.Integrable
      (fun x => C * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
          ((iteratedCovGrad (I := I) g 2 2 j B).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (MeasureTheory.integrable_finsetSum (Finset.range (i + 1))
      (fun j _ => integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g 2 (2 + j)
        (iteratedCovGrad (I := I) g 2 2 j B))).const_mul C
  have key := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 4 (2 + i) (iteratedCovGrad (I := I) g 4 2 i A)
    (fun x => C * ∑ j ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
        ((iteratedCovGrad (I := I) g 2 2 j B).toSection x)) hF_int h
  refine le_trans key (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum (Finset.range (i + 1))
    (fun j _ => integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 2 (2 + j)
      (iteratedCovGrad (I := I) g 2 2 j B))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [SmoothCcTensor.norm_def (I := I) (M := M)
    (iteratedCovGrad (I := I) g 2 2 j B)]
  exact (tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
    (I := I) (M := M) g 2 (2 + j)
    (iteratedCovGrad (I := I) g 2 2 j B)).symm

theorem pcc_l2_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
  jetL2_of_riemannianFiberNormSq (I := I) (M := M) g₀
    (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) (pccJetC (E := E) i) i
    (pcc_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i)

theorem ricci_l2_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
          ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
      ricciJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
  jetL2_of_riemannianFiberNormSq (I := I) (M := M) g₀
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
      ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) (ricciJetC (E := E) i) i
    (ricci_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i)

theorem trace_l2_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (traceHessianCoeff (I := I) (M := M) g₀ g₁ -
          traceHessianCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
      pccJetC (E := E) i * ∑ j ∈ Finset.range (i + 1),
        ‖iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
  jetL2_of_riemannianFiberNormSq (I := I) (M := M) g₀
    (traceHessianCoeff (I := I) (M := M) g₀ g₁ -
      traceHessianCoeff (I := I) (M := M) g₀ g₀)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) (pccJetC (E := E) i) i
    (trace_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i)

end DifferentialGeometry.Integral.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/RicciDeTurck/Coefficient/DimensionBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/DeviationSecondOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Topology DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_sub_le)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis (norm_sq_add_le norm_sq_sub_le)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

theorem phi_dev_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 3,
                ‖iteratedCovGrad (I := I) g 4 2 i
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C * R) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_secondOrder_bound_uniform (I := I) (M := M) hDim gBase hΛ
  let CTH : ℕ → ℝ := pccJetC (E := E)
  let CR : ℕ → ℝ := ricciJetC (E := E)
  let DTH : ℕ → ℝ := pccJetC (E := E)
  let DR : ℕ → ℝ := ricciJetC (E := E)
  let Kpt : ℝ := 8 * CTH 0 + 8 * CR 0
  let Kjet : ℝ := 8 * (∑ i ∈ Finset.range 3, DTH i) +
    8 * (∑ i ∈ Finset.range 3, DR i)
  let K : ℝ := Kpt + Kjet
  let C : ℝ := Real.sqrt K * Cinv
  have hCTH_nn : ∀ i, 0 ≤ CTH i := by
    intro i
    simpa only [CTH] using pccJetC_nonneg (E := E) i
  have hCR_nn : ∀ i, 0 ≤ CR i := by
    intro i
    simpa only [CR] using ricciJetC_nonneg (E := E) i
  have hDTH_nn : ∀ i, 0 ≤ DTH i := by
    intro i
    simpa only [DTH] using pccJetC_nonneg (E := E) i
  have hDR_nn : ∀ i, 0 ≤ DR i := by
    intro i
    simpa only [DR] using ricciJetC_nonneg (E := E) i
  have hKpt : 0 ≤ Kpt := by
    dsimp only [Kpt]
    exact add_nonneg (mul_nonneg (by norm_num) (hCTH_nn 0))
      (mul_nonneg (by norm_num) (hCR_nn 0))
  have hKjet : 0 ≤ Kjet := by
    dsimp only [Kjet]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDTH_nn i))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDR_nn i))
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' s hs0 hs1
  have hCTH : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((iteratedCovGrad (I := I) g 4 2 i
            (traceHessianCoeff (I := I) (M := M) g g₁ -
              traceHessianCoeff (I := I) (M := M) g g)).toSection x) ≤
        CTH i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
            ((iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)).toSection x) := by
    intro g₁ i x
    simpa only [CTH] using trace_riemannianFiberNormSq_le (I := I) (M := M) g g₁ i x
  have hCR : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((iteratedCovGrad (I := I) g 4 2 i
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
              ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)).toSection x) ≤
        CR i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
            ((iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)).toSection x) := by
    intro g₁ i x
    simpa only [CR] using ricci_riemannianFiberNormSq_le (I := I) (M := M) g g₁ i x
  have hDTH : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖iteratedCovGrad (I := I) g 4 2 i
          (traceHessianCoeff (I := I) (M := M) g g₁ -
            traceHessianCoeff (I := I) (M := M) g g)‖ ^ 2 ≤
        DTH i * ∑ j ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
    intro g₁ i
    simpa only [DTH] using trace_l2_le (I := I) (M := M) g g₁ i
  have hDR : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖iteratedCovGrad (I := I) g 4 2 i
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
            ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)‖ ^ 2 ≤
        DR i * ∑ j ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
    intro g₁ i
    simpa only [DR] using ricci_l2_le (I := I) (M := M) g g₁ i
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  have hP : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ R := by
    simpa [P] using convex_hs_bound (I := I) (M := M) g T T' hs0 hs1 hT hT'
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt ⟨hs0, hs1⟩
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ' hs_mem y v w
  obtain ⟨hinv_pt, hinv_jet⟩ :=
    hinv g hEq hjet P g₁ (hP.trans hRρ) htie
  have hinv_scale :
      (Cinv * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖) ^ 2 ≤
        (Cinv * R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCinv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hP hCinv) 2
  have hinv_jet_R : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
        (Cinv * R) ^ 2 := hinv_jet.trans hinv_scale
  let DTHs : SmoothCcTensor g 4 2 :=
    traceHessianCoeff (I := I) (M := M) g g₁ -
      traceHessianCoeff (I := I) (M := M) g g
  let DRs : SmoothCcTensor g 4 2 :=
    ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
      ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g
  let Dev : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g₁ -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let ρA : Equiv.Perm (Fin 4) :=
    traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermA
  let ρAT : Equiv.Perm (Fin 4) :=
    traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermAT
  have hdev_eq : Dev =
      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
        reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT -
          (DRs + DRs) := by
    dsimp [Dev, DTHs, DRs]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g₁,
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g,
      reindexCoefficientInputSlots_sub g _ _ ρA,
      reindexCoefficientInputSlots_sub g _ _ ρAT]
    abel
  have htarget : (C * R) ^ 2 = K * (Cinv * R) ^ 2 := by
    dsimp [C]
    rw [show (Real.sqrt K * Cinv * R) ^ 2 =
        (Real.sqrt K) ^ 2 * (Cinv * R) ^ 2 by ring,
      Real.sq_sqrt hK]
  refine ⟨?_, ?_⟩
  · intro x
    let Ks : ℝ := riemannianFiberNormSq (I := I) (M := M) g 2 2 x
      ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x)
    have hKs : Ks ≤ (Cinv * R) ^ 2 := (hinv_pt x).trans hinv_scale
    have hKs_nn : 0 ≤ Ks := by
      dsimp [Ks]
      exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 2 2 x _
    have hTH0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (DTHs.toSection x) ≤ CTH 0 * Ks := by
      simpa [DTHs, Ks] using hCTH g₁ 0 x
    have hR0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (DRs.toSection x) ≤ CR 0 * Ks := by
      simpa [DRs, Ks] using hCR g₁ 0 x
    have hAr : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x (DTHs.toSection x) := by
      rw [reindexCoefficientInputSlots_toSection]
      exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
        (I := I) (M := M) g 4 2 x ρA
          (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from DTHs.toSection x)
    have hATr : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x (DTHs.toSection x) := by
      rw [reindexCoefficientInputSlots_toSection]
      exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
        (I := I) (M := M) g 4 2 x ρAT
          (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from DTHs.toSection x)
    have h0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (Dev.toSection x) ≤
          4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x) +
          4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x) +
          8 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            (DRs.toSection x) := by
      rw [hdev_eq]
      simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
        SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
      have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x +
          (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x)
        (DRs.toSection x + DRs.toSection x)
      have hadd1 := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x)
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x)
      have hadd2 := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
        (DRs.toSection x) (DRs.toSection x)
      linarith
    rw [hAr, hATr] at h0
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (Dev.toSection x) ≤ Kpt * (Cinv * R) ^ 2 := by
      dsimp [Kpt]
      nlinarith [mul_le_mul_of_nonneg_left hKs hKpt, hCTH_nn 0, hCR_nn 0]
    rw [htarget]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (by dsimp [K]; linarith [hKjet]) (sq_nonneg _))
  · have hDTHsum : (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) ≤
        (∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2 := by
      calc
        (∑ i ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3, DTH i * (Cinv * R) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi3 : i < 3 := Finset.mem_range.mp hi
              have hwindow : (∑ j ∈ Finset.range (i + 1),
                  ‖iteratedCovGrad (I := I) g 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
                  ∑ j ∈ Finset.range 3,
                    ‖iteratedCovGrad (I := I) g 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
              have hcoeff :
                  ‖iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2 ≤
                    DTH i * ∑ j ∈ Finset.range (i + 1),
                      ‖iteratedCovGrad (I := I) g 2 2 j
                        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
                simpa [DTHs] using hDTH g₁ i
              exact hcoeff.trans
                (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_R) (hDTH_nn i))
        _ = (∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2 := by
              rw [Finset.sum_mul]
    have hDRsum : (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) ≤
        (∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2 := by
      calc
        (∑ i ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3, DR i * (Cinv * R) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi3 : i < 3 := Finset.mem_range.mp hi
              have hwindow : (∑ j ∈ Finset.range (i + 1),
                  ‖iteratedCovGrad (I := I) g 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
                  ∑ j ∈ Finset.range 3,
                    ‖iteratedCovGrad (I := I) g 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
              have hcoeff :
                  ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2 ≤
                    DR i * ∑ j ∈ Finset.range (i + 1),
                      ‖iteratedCovGrad (I := I) g 2 2 j
                        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
                simpa [DRs] using hDR g₁ i
              exact hcoeff.trans
                (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_R) (hDR_nn i))
        _ = (∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2 := by
              rw [Finset.sum_mul]
    have hdev_sum : (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
        8 * (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) +
        8 * (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
      have hsub : (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
          2 * (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 4 2 i
              (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) +
          2 * (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
        calc
          (∑ i ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2)
              ≤ ∑ i ∈ Finset.range 3,
                (2 * ‖iteratedCovGrad (I := I) g 4 2 i
                    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2 +
                  2 * ‖iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
                    apply Finset.sum_le_sum
                    intro i hi
                    rw [hdev_eq, iteratedCovGrad_sub]
                    exact norm_sq_sub_le _ _
          _ = 2 * (∑ i ∈ Finset.range 3,
                ‖iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                    reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) +
              2 * (∑ i ∈ Finset.range 3,
                ‖iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have hAB : (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 i
            (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
              reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) ≤
          4 * (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) := by
        calc
          _ ≤ ∑ i ∈ Finset.range 3,
              (2 * ‖iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA)‖ ^ 2 +
                2 * ‖iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [iteratedCovGrad_add]
                  exact norm_sq_add_le _ _
          _ = 4 * (∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                simp only [norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g 4 2]
                ring
      have hCC : (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) ≤
          4 * (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
        calc
          _ ≤ ∑ i ∈ Finset.range 3,
              (2 * ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2 +
                2 * ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [iteratedCovGrad_add]
                  exact norm_sq_add_le _ _
          _ = 4 * (∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
      linarith
    have hraw : (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
        Kjet * (Cinv * R) ^ 2 := by
      dsimp [Kjet]
      nlinarith
    rw [htarget]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (by dsimp [K]; linarith [hKpt]) (sq_nonneg _))

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/DeviationSecondOrderBounds.lean ======
