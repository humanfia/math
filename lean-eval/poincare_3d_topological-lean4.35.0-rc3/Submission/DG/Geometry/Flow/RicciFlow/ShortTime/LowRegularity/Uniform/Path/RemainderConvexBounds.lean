-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/MixedConnectionFirstOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/VectorBundleFirstOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/DeTurckLie/CovariantDerivativeInsertionBackgroundDifference.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/TailFirstOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/LowOrderRicciBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/RicciConnectionDifferenceFirstOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Path/RemainderConvexBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.DeTurckLieFirstOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorFirstSecondOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.SecondOrderBounds
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.ZeroState
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.MixedTensorSecondOrderBounds
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.Decomposition
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.Expansion
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.CurvatureBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.ConnectionInsertionFirstOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.RiemannFirstOrderBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.TameEnvelope
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.DeTurckLie.ConnectionDifferenceDerivativeCoefficient
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.RicciConnectionDifferenceFirstOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.ConvexJets
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.FirstOrderBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/MixedConnectionFirstOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.LieCorrectionZeroFiberOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem amix_jet_two
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s j ((2 : ℝ) • W)‖ ^ 2) =
      4 * ∑ j ∈ Finset.range n,
        ‖iteratedCovGrad (I := I) g r s j W‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_smul_real,
    norm_smul, Real.norm_eq_abs]
  norm_num
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem amix_jet_sum2
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W Z : SmoothCcTensor g r s) (A B : ℝ)
    (hW : (∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s j W‖ ^ 2) ≤ A ^ 2)
    (hZ : (∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s j Z‖ ^ 2) ≤ B ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s j (W + Z)‖ ^ 2) ≤
      2 * (A ^ 2 + B ^ 2) := by
  have hterm : ∀ j ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s j (W + Z)‖ ^ 2 ≤
        2 * (‖iteratedCovGrad (I := I) g r s j W‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g r s j Z‖ ^ 2) := by
    intro j _
    rw [iteratedCovGrad_add]
    have htri := norm_add_le
      (iteratedCovGrad (I := I) g r s j W)
      (iteratedCovGrad (I := I) g r s j Z)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg
      (‖iteratedCovGrad (I := I) g r s j W‖ -
        ‖iteratedCovGrad (I := I) g r s j Z‖)]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        2 * (‖iteratedCovGrad (I := I) g r s j W‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g r s j Z‖ ^ 2) :=
      Finset.sum_le_sum hterm
    _ = 2 * ((∑ j ∈ Finset.range n,
          ‖iteratedCovGrad (I := I) g r s j W‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖iteratedCovGrad (I := I) g r s j Z‖ ^ 2)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 2 * (A ^ 2 + B ^ 2) := by gcongr

theorem lieCorrectionZeroMixedConnection_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gBase)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Bt2, hBt2, htr2⟩ :=
    trace_h2_uniform (I := I) (M := M) 2 hDim gBase hΛ0 hδ₀
  obtain ⟨Bt3, hBt3, htr3⟩ :=
    trace_h2_uniform (I := I) (M := M) 3 hDim gBase hΛ0 hδ₀
  obtain ⟨Bt4, hBt4, htr4⟩ :=
    trace_h2_uniform (I := I) (M := M) 4 hDim gBase hΛ0 hδ₀
  obtain ⟨BK, hBK, hkbg⟩ :=
    kappaBackground_h1_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Cq, hCq, hqprod⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 5 3
  obtain ⟨Cn, hCn, hnprod⟩ :=
    operatorFieldComposition_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 3 6
  obtain ⟨Cm, hCm, hmprod⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 6 4
  obtain ⟨Co, hCo, hoprod⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  let sf : ℕ → ℝ := fun w =>
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let Qb : ℝ → ℝ → ℝ := fun R A =>
    Cq * Bt3 R * (sf 2 * (4 * (R + A)))
  let Nb : ℝ → ℝ → ℝ := fun R A =>
    Cn * (sf 3 * BK R) * Qb R A
  let Mb : ℝ → ℝ → ℝ := fun R A =>
    Cm * Bt4 R * Nb R A
  let Ob : ℝ → ℝ → ℝ := fun R A =>
    Co * Bt2 R * Mb R A
  let F : ℝ → ℝ := fun R =>
    4 * Co * Bt2 R *
      (Cm * Bt4 R *
        (Cn * (sf 3 * BK R) *
          (Cq * Bt3 R * (sf 2 * 4))))
  let B0 : ℝ → ℝ := fun R => F R * R
  let B1 : ℝ → ℝ := F
  have hsf : ∀ w : ℕ, 0 ≤ sf w :=
    fun _ => Real.sqrt_nonneg _
  have hQb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Qb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCq (hBt3 R hR))
      (mul_nonneg (hsf 2)
        (mul_nonneg (by norm_num) (add_nonneg hR hA)))
  have hNb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Nb R A := by
    intro R hR A hA
    exact mul_nonneg
      (mul_nonneg hCn (mul_nonneg (hsf 3) (hBK R hR)))
      (hQb R hR A hA)
  have hMb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Mb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCm (hBt4 R hR))
      (hNb R hR A hA)
  have hOb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ob R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR))
      (hMb R hR A hA)
  have hF : ∀ R : ℝ, 0 ≤ R → 0 ≤ F R := by
    intro R hR
    dsimp only [F]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCo) (hBt2 R hR))
      (mul_nonneg
        (mul_nonneg hCm (hBt4 R hR))
        (mul_nonneg
          (mul_nonneg hCn (mul_nonneg (hsf 3) (hBK R hR)))
          (mul_nonneg
            (mul_nonneg hCq (hBt3 R hR))
            (mul_nonneg (hsf 2) (by norm_num)))))
  refine ⟨B0, B1,
    fun R hR => by
      dsimp only [B0]
      exact mul_nonneg (hF R hR) hR,
    fun R hR => by
      simpa only [B1] using hF R hR, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie
    δ hδ_le hδ_nonneg hbound R A hR hA hP2 htop
  have hRA : 0 ≤ R + A := add_nonneg hR hA
  have htop2 :
      ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htop 2
  have hP3 :
      (∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
        (R + A) ^ 2 := by
    calc
      _ = (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) +
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 := by
        rw [show (4 : ℕ) = 3 + 1 by norm_num, Finset.sum_range_succ]
      _ ≤ R ^ 2 + A ^ 2 := add_le_add hP2 htop2
      _ ≤ (R + A) ^ 2 := by nlinarith [mul_nonneg hR hA]
  let T2a : SmoothCcTensor g₀ 4 2 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let T2b : SmoothCcTensor g₀ 4 2 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 2
      (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  let T3 : SmoothCcTensor g₀ 5 3 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let T4 : SmoothCcTensor g₀ 6 4 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let K0 : SmoothCcTensor g₀ 0 3 :=
    lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀
  let KB : SmoothCcTensor g₀ 0 3 :=
    lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gBase
  let K0s : SmoothCcTensor g₀ 2 5 :=
    slotExtendIter (I := I) (M := M) g₀ 0 3 2 K0
  let Q : SmoothCcTensor g₀ 2 3 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3 T3 K0s
  let KBs : SmoothCcTensor g₀ 3 6 :=
    slotExtendIter (I := I) (M := M) g₀ 0 3 3 KB
  let N : SmoothCcTensor g₀ 2 6 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6 KBs Q
  let Mid : SmoothCcTensor g₀ 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 T4 N
  let Oa : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2a Mid
  let Ob' : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2b Mid
  have hT2a :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 4 2 i T2a‖ ^ 2) ≤
        (Bt2 R) ^ 2 := by
    simpa only [T2a] using
      htr2 g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne R hR hP2
  have hT2b :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 4 2 i T2b‖ ^ 2) ≤
        (Bt2 R) ^ 2 := by
    simpa only [T2b] using
      htr2 g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) R hR hP2
  have hT3 :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 5 3 i T3‖ ^ 2) ≤
        (Bt3 R) ^ 2 := by
    simpa only [T3] using
      htr3 g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour R hR hP2
  have hT4 :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 6 4 i T4‖ ^ 2) ≤
        (Bt4 R) ^ 2 := by
    simpa only [T4] using
      htr4 g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne R hR hP2
  have hK0 :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 0 3 i K0‖ ^ 2) ≤
        (4 * (R + A)) ^ 2 := by
    simpa only [K0] using
      kappaSelf_h2 (I := I) (M := M) g₀ g₁ P htie
        (R + A) hP3
  have hKB :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 0 3 i KB‖ ^ 2) ≤
        (BK R) ^ 2 := by
    simpa only [KB] using
      hkbg g₀ hEq hjet1 hjet2 hjet3 g₁ P htie R hR hP2
  have hK0s :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 2 5 i K0s‖ ^ 2) ≤
        (sf 2 * (4 * (R + A))) ^ 2 := by
    simpa only [K0s, sf] using
      slotIter_h2b (I := I) (M := M) g₀ 0 3 2 K0
        (4 * (R + A)) hK0
  have hQ :
      (∑ i ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g₀ 2 3 i Q‖ ^ 2) ≤
        (Qb R A) ^ 2 := by
    simpa only [Q, Qb] using
      hqprod g₀ hEq hjet1 hjet2 T3 K0s
        (Bt3 R) (sf 2 * (4 * (R + A)))
        (hBt3 R hR)
        (mul_nonneg (hsf 2)
          (mul_nonneg (by norm_num) hRA))
        hT3 hK0s
  have hKBs :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 3 6 i KBs‖ ^ 2) ≤
        (sf 3 * BK R) ^ 2 := by
    simpa only [KBs, sf] using
      slotIter_h1b (I := I) (M := M) g₀ 0 3 3 KB (BK R) hKB
  have hN :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 6 i N‖ ^ 2) ≤
        (Nb R A) ^ 2 := by
    have hnorm :=
      hnprod g₀ hEq hjet1 hjet2 KBs Q
        (sf 3 * BK R) (Qb R A)
        (mul_nonneg (hsf 3) (hBK R hR))
        (hQb R hR A hA) hKBs hQ
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6 KBs Q⟩ :
          SmoothCcTensorH1 g₀ 2 6)) hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 6
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6 KBs Q)] at hsquare
    simpa only [N, Nb, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ,
      Nat.zero_add] using hsquare
  have hMid :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 4 i Mid‖ ^ 2) ≤
        (Mb R A) ^ 2 := by
    have hnorm :=
      hmprod g₀ hEq hjet1 hjet2 T4 N
        (Bt4 R) (Nb R A)
        (hBt4 R hR) (hNb R hR A hA) hT4 hN
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 T4 N⟩ :
          SmoothCcTensorH1 g₀ 2 4)) hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 T4 N)] at hsquare
    simpa only [Mid, Mb, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ,
      Nat.zero_add] using hsquare
  have hOa :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 i Oa‖ ^ 2) ≤
        (Ob R A) ^ 2 := by
    have hnorm :=
      hoprod g₀ hEq hjet1 hjet2 T2a Mid
        (Bt2 R) (Mb R A)
        (hBt2 R hR) (hMb R hR A hA) hT2a hMid
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2a Mid⟩ :
          SmoothCcTensorH1 g₀ 2 2)) hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 2
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2a Mid)] at hsquare
    simpa only [Oa, Ob, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ,
      Nat.zero_add] using hsquare
  have hOb' :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 i Ob'‖ ^ 2) ≤
        (Ob R A) ^ 2 := by
    have hnorm :=
      hoprod g₀ hEq hjet1 hjet2 T2b Mid
        (Bt2 R) (Mb R A)
        (hBt2 R hR) (hMb R hR A hA) hT2b hMid
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2b Mid⟩ :
          SmoothCcTensorH1 g₀ 2 2)) hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 2
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2b Mid)] at hsquare
    simpa only [Ob', Ob, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ,
      Nat.zero_add] using hsquare
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g₀ g₁ gBase]
  have hsum :=
    amix_jet_sum2 (I := I) (M := M) g₀ 2 2 2 Oa Ob'
      (Ob R A) (Ob R A) hOa hOb'
  have htwo :=
    amix_jet_two (I := I) (M := M) g₀ 2 2 2 (Oa + Ob')
  have hOa :
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gBase
          lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne = Oa := by
    rfl
  have hOb :
      lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gBase
          (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation *
            lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) = Ob' := by
    rfl
  rw [show lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g₀ g₁ gBase =
      (2 : ℝ) •
        (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gBase
            lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gBase
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation *
              lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) by rfl,
    hOa, hOb, htwo]
  change 4 * (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i (Oa + Ob')‖ ^ 2) ≤
    (B0 R + B1 R * A) ^ 2
  calc
    _ ≤ 4 * (2 * ((Ob R A) ^ 2 + (Ob R A) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (B0 R + B1 R * A) ^ 2 := by
      dsimp only [B0, B1, F, Ob, Mb, Nb, Qb]
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/MixedConnectionFirstOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/VectorBundleFirstOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem lieCorrectionZeroVectorBundle_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Bt1, hBt1, htr1⟩ :=
    trace_h2_uniform (I := I) (M := M) 1 hDim gBase hΛ0 hδ₀
  obtain ⟨Bt2, hBt2, htr2⟩ :=
    trace_h2_uniform (I := I) (M := M) 2 hDim gBase hΛ0 hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame_uniform (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨Cω, hCω, hωprod⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 3 1
  obtain ⟨Cip, hCip, hiprod⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 3 1
  obtain ⟨Cn, hCn, hnprod⟩ :=
    operatorFieldComposition_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 1 4
  obtain ⟨Co, hCo, hoprod⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  let sf : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  let Cb : ℝ → ℝ → ℝ := fun R A => Bc0 R + Bc1 R * (R + A)
  let Ωb : ℝ → ℝ → ℝ := fun R A => Cω * Bt1 R * Cb R A
  let Sb : ℝ → ℝ → ℝ := fun R A => sf * Ωb R A
  let Ib : ℝ → ℝ → ℝ := fun R A => Cip * Bt1 0 * Sb R A
  let Hb : ℝ → ℝ := fun R => Real.sqrt 3 * (4 * R)
  let Nb : ℝ → ℝ → ℝ := fun R A => Cn * Hb R * Ib R A
  let Ob : ℝ → ℝ → ℝ := fun R A => Co * Bt2 R * Nb R A
  let F : ℝ → ℝ := fun R =>
    2 * Co * Bt2 R *
      (Cn * Hb R * (Cip * Bt1 0 * (sf * (Cω * Bt1 R))))
  let B0 : ℝ → ℝ := fun R => F R * (Bc0 R + Bc1 R * R)
  let B1 : ℝ → ℝ := fun R => F R * Bc1 R
  have hsf : 0 ≤ sf := Real.sqrt_nonneg _
  have hCb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Cb R A := by
    intro R hR A hA
    exact add_nonneg (hBc0 R hR)
      (mul_nonneg (hBc1 R hR) (add_nonneg hR hA))
  have hΩb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ωb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCω (hBt1 R hR)) (hCb R hR A hA)
  have hSb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Sb R A := by
    intro R hR A hA
    exact mul_nonneg hsf (hΩb R hR A hA)
  have hIb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ib R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCip (hBt1 0 le_rfl)) (hSb R hR A hA)
  have hHb : ∀ R : ℝ, 0 ≤ R → 0 ≤ Hb R := by
    intro R hR
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hR)
  have hNb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Nb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCn (hHb R hR)) (hIb R hR A hA)
  have hOb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ob R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR)) (hNb R hR A hA)
  have hF : ∀ R : ℝ, 0 ≤ R → 0 ≤ F R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCo) (hBt2 R hR))
      (mul_nonneg (mul_nonneg hCn (hHb R hR))
        (mul_nonneg (mul_nonneg hCip (hBt1 0 le_rfl))
          (mul_nonneg hsf (mul_nonneg hCω (hBt1 R hR)))))
  refine ⟨B0, B1,
    fun R hR => mul_nonneg (hF R hR)
      (add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hR)),
    fun R hR => mul_nonneg (hF R hR) (hBc1 R hR), ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hRA : 0 ≤ R + A := add_nonneg hR hA
  have htop2 : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htop 2
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (R + A) ^ 2 := by
    calc
      _ = (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) +
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 := by
            rw [show (4 : ℕ) = 3 + 1 by norm_num, Finset.sum_range_succ]
      _ ≤ R ^ 2 + A ^ 2 := add_le_add hP2 htop2
      _ ≤ (R + A) ^ 2 := by nlinarith [mul_nonneg hR hA]
  let T1 : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let C : SmoothCcTensor g₀ 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁
  let Ω : SmoothCcTensor g₀ 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀
  let Hf : SmoothCcTensor g₀ 1 4 :=
    lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g₀ g₁
  let Carm : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₀ 1 ipTracePerm
  let Ωs : SmoothCcTensor g₀ 2 3 :=
    slotExtendIter (I := I) (M := M) g₀ 0 1 2 Ω
  let Ip : SmoothCcTensor g₀ 2 1 :=
    ipLowCc (I := I) (M := M) g₀ Ω
  let T2 : SmoothCcTensor g₀ 4 2 :=
    reindexedCometricDoubleTrace (I := I) (M := M) g₀ g₁
  let Inn : SmoothCcTensor g₀ 2 4 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Hf Ip
  let Out : SmoothCcTensor g₀ 2 2 :=
    ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn
  have hT1 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 3 1 i T1‖ ^ 2) ≤ (Bt1 R) ^ 2 := by
    simpa only [T1] using htr1 g₀ hEq hjet1 hjet2 g₁ P htie
      hδ_le hδ_nonneg hbound (Equiv.refl _) R hR hP2
  have hC : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i C‖ ^ 2) ≤ (Cb R A) ^ 2 := by
    simpa only [C, Cb] using hconn g₀ hEq hjet1 hjet2 g₁ P htie
      hδ_le hδ_nonneg hbound R (R + A) hR hRA hP2 hP3
  have hΩ : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 1 i Ω‖ ^ 2) ≤ (Ωb R A) ^ 2 := by
    rw [show Ω = ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 T1 C by
      simpa only [Ω, T1, C] using
        deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g₀ g₁]
    simpa only [Ωb] using hωprod g₀ hEq hjet1 hjet2 T1 C
      (Bt1 R) (Cb R A) (hBt1 R hR) (hCb R hR A hA) hT1 hC
  have hK1 : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i
        (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤ (4 * R) ^ 2 := by
    simpa only using kappaSelf_h1
      (I := I) (M := M) g₀ g₁ P htie R hP2
  have hHterm : ∀ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 1 4 i Hf‖ ^ 2 ≤
        3 * ‖iteratedCovGrad (I := I) g₀ 0 3 i
          (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 := by
    intro i hi
    have h := norm_iteratedCovGrad_lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm_sq_le (I := I) (M := M) g₀ g₁ i
    have hκ : lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀ =
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀ := by
      apply SmoothCcTensor.ext
      rfl
    rw [hκ]
    simpa only [Hf, hDim, Nat.cast_ofNat] using h
  have hH : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 1 4 i Hf‖ ^ 2) ≤ (Hb R) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2,
          3 * ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 :=
        Finset.sum_le_sum hHterm
      _ = 3 * (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 3 * (4 * R) ^ 2 := mul_le_mul_of_nonneg_left hK1 (by norm_num)
      _ = (Hb R) ^ 2 := by
        dsimp only [Hb]
        conv_rhs => rw [mul_pow]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hzeroTie : ∀ (y : M) (v w : TangentSpace I y),
      g₀.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) y v w := by
    intro y v w
    rw [ccTensorBilinSymm_zero_apply, add_zero]
  have hzeroBound : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ := by
    intro y v w
    rw [ccTensorBilinSymm_zero_apply]
    simpa only [abs_zero] using
      (mul_nonneg (mul_nonneg hδ_nonneg (Real.sqrt_nonneg (g₀.inner y v v)))
        (Real.sqrt_nonneg (g₀.inner y w w)))
  have hzeroJet : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j
        (0 : SmoothCcTensor g₀ 0 2)‖ ^ 2) ≤ (0 : ℝ) ^ 2 := by
    calc
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hz := DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_smul_real
          (I := I) (M := M) g₀ 0 2 j
          (0 : ℝ) (0 : SmoothCcTensor g₀ 0 2)
        have hzero : iteratedCovGrad (I := I) g₀ 0 2 j
            (0 : SmoothCcTensor g₀ 0 2) = 0 := by
          simpa only [zero_smul] using hz
        rw [hzero, norm_zero, zero_pow (by norm_num)]
      _ ≤ (0 : ℝ) ^ 2 := by norm_num
  have hCarm : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 3 1 i Carm‖ ^ 2) ≤ (Bt1 0) ^ 2 := by
    simpa only [Carm] using htr1 g₀ hEq hjet1 hjet2 g₀
      (0 : SmoothCcTensor g₀ 0 2) hzeroTie hδ_le hδ_nonneg hzeroBound
      ipTracePerm 0 le_rfl hzeroJet
  have hΩs : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 3 i Ωs‖ ^ 2) ≤ (Sb R A) ^ 2 := by
    simpa only [Ωs, Sb, sf] using slotIter_h2b
      (I := I) (M := M) g₀ 0 1 2 Ω (Ωb R A) hΩ
  have hIpForm :
      Ip = ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1 Carm Ωs := by
    apply SmoothCcTensor.ext
    rfl
  have hIp : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 2 1 i Ip‖ ^ 2) ≤ (Ib R A) ^ 2 := by
    rw [hIpForm]
    simpa only [Ib] using hiprod g₀ hEq hjet1 hjet2 Carm Ωs
      (Bt1 0) (Sb R A) (hBt1 0 le_rfl) (hSb R hR A hA) hCarm hΩs
  have hInn : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 4 i Inn‖ ^ 2) ≤ (Nb R A) ^ 2 := by
    have hnorm := hnprod g₀ hEq hjet1 hjet2 Hf Ip
      (Hb R) (Ib R A) (hHb R hR) (hIb R hR A hA) hH hIp
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Hf Ip⟩ :
          SmoothCcTensorH1 g₀ 2 4)) hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 4
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Hf Ip)] at hsquare
    simpa only [Inn, Nb, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hT2RF :
      T2 = reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 (Equiv.refl _) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    dsimp only [T2]
    change (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedCometricDoubleTrace (I := I) (M := M) g₀ g₁).toSection x) =
      (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 (Equiv.refl _)).toSection x)
    rw [reindexedCometricDoubleTrace_toSection, reindexedPureTrace_toSection]
    rfl
  have hT2 : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i T2‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    rw [hT2RF]
    exact htr2 g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl _) R hR hP2
  have hOut : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤ (Ob R A) ^ 2 := by
    have hnorm := hoprod g₀ hEq hjet1 hjet2 T2 Inn
      (Bt2 R) (Nb R A) (hBt2 R hR) (hNb R hR A hA) hT2 hInn
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn⟩ :
          SmoothCcTensorH1 g₀ 2 2)) hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 2
      (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn)] at hsquare
    simpa only [Out, Ob, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add] using hsquare
  rw [lieCorrectionZeroVectorBundle_eq_expansion (I := I) (M := M) g₀ g₁]
  have htwo : (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 j ((2 : ℝ) • Out)‖ ^ 2) =
      4 * ∑ j ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 j Out‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_smul_real,
      norm_smul, Real.norm_eq_abs]
    rw [mul_pow]
    norm_num
  have hExpansion :
      lieCorrectionZeroVectorBundleExpansion (I := I) (M := M) g₀ g₁ =
        (2 : ℝ) • ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn := by
    rw [lieCorrectionZeroVectorBundleExpansion]
  have hOut_def :
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn = Out := by
    rfl
  rw [hExpansion, hOut_def, htwo]
  change 4 * (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤
    (B0 R + B1 R * A) ^ 2
  calc
    _ ≤ 4 * (Ob R A) ^ 2 := mul_le_mul_of_nonneg_left hOut (by norm_num)
    _ = (B0 R + B1 R * A) ^ 2 := by
      dsimp only [B0, B1, F, Ob, Nb, Ib, Sb, Ωb, Cb]
      ring

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Application/VectorBundleFirstOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/DeTurckLie/CovariantDerivativeInsertionBackgroundDifference.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connLow_self_zero
    (g : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifferenceCoefficient (I := I) g g = 0 := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  change unitModel (I := I) (M := M) g 3
      (metricLoweredConnectionDifferenceCoefficient (I := I) g g) x m = 0
  rw [show m = fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) by
    funext i
    exact (tangentSpaceModelContinuousLinearEquiv (I := I) x).apply_symm_apply (m i)]
  rw [connectionDifferenceLoweredCc_unitModel_apply]
  rw [PDE.DeTurck.connectionDifference_self]
  simp

private theorem norm_add_sq_le
    {V : Type*} [SeminormedAddCommGroup V] (u v : V) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [hsq, sq_nonneg (‖u‖ - ‖v‖)]

omit [NeZero (Module.finrank ℝ E)] in
private theorem dom_h1_eq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g 0 s) :
    (∑ q ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 0 s q
          (domDomCongrSection (I := I) g σ S)‖ ^ 2) =
      ∑ q ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g 0 s q S‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro q _
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g σ S q x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem raise_sub
    (g : SmoothRiemannianMetric I M) (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W - W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W -
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext 1 1 x
  intro om
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply]
  simp only [cometricRaiseSlot0Field_toSection]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem wAlphaB_sub_eq_ccOperatorFieldComp
    (g₀ g₁ gA gB : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gA -
        deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB =
      ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA -
          deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) := by
  unfold deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference
  calc
    operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA) -
        operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) =
      ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA) -
        ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) := by
      exact congrArg₂ (fun X Y => X - Y)
        (operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA)).symm
        (operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
          (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB)).symm
    _ = ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA -
          deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB) :=
      (operatorFieldComposition_sub_right (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gA)
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB)).symm

theorem exists_uniform_deTurckLieCovariantDerivativeInsertionField_background_difference_jet_one_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ R : ℝ, 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gBase -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Bt, hBt, htr⟩ := trace_h2_uniform
    (I := I) (M := M) 1 hDim gBase hΛ0 hδ₀
  obtain ⟨CO, hCO, hoprod⟩ := operatorFieldComposition_h2_h2_to_h2_uniform_bound
    (I := I) (M := M) hDim gBase hΛ 0 3 1
  obtain ⟨BC, hBC, hc⟩ := connSec_h1_uniform
    (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨CA, hCA, haprod⟩ := operatorFieldComposition_h1_uniform_bound
    (I := I) (M := M) hDim gBase hΛ 0 1 2
  obtain ⟨F, hF, hfix⟩ := connFix_h2_uniform
    (I := I) (M := M) hDim gBase hΛ
  let BO : ℝ → ℝ := fun R => CO * Bt R * F
  let BAB : ℝ → ℝ := fun R => CA * BC R * BO R
  let Q : ℝ → ℝ := fun R =>
    4 * (Module.finrank ℝ E : ℝ) *
      (2 * ((BO R) ^ 2 + (BAB R) ^ 2))
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  have hBO : ∀ R : ℝ, 0 ≤ R → 0 ≤ BO R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCO (hBt R hR)) hF
  have hBAB : ∀ R : ℝ, 0 ≤ R → 0 ≤ BAB R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCA (hBC R hR)) (hBO R hR)
  have hQ : ∀ R : ℝ, 0 ≤ Q R := by
    intro R
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie δ hδ_le hδ_nonneg hbound
    R hR hP
  let Tr : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let Fix : SmoothCcTensor g₀ 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₀ -
      metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase
  let OD : SmoothCcTensor g₀ 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀
  let AA : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g₀
  let AB : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g₀
  let AD : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g₀
  let WD : SmoothCcTensor g₀ 1 1 :=
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ gBase -
      deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀
  have hTr : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 3 1 i Tr‖ ^ 2) ≤ (Bt R) ^ 2 := by
    simpa only [Tr] using
      htr g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound
        (Equiv.refl _) R hR hP
  have hFixEq : Fix = -metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase := by
    dsimp only [Fix]
    rw [connLow_self_zero (I := I) g₀, zero_sub]
  have hFix : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 3 i Fix‖ ^ 2) ≤ F ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 3 i
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gBase)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hFixEq, iteratedCovGrad_neg, norm_neg]
      _ = ∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 1 2 i
            (connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection
          (I := I) (M := M) g₀ gBase i]
      _ ≤ F ^ 2 := hfix g₀ hEq hjet1 hjet2 hjet3
  have hODform :
      OD = ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 Tr Fix := by
    simpa only [OD, Tr, Fix] using
      deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g₀ g₁ gBase g₀
  have hOD : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 1 i OD‖ ^ 2) ≤ (BO R) ^ 2 := by
    rw [hODform]
    simpa only [BO] using
      hoprod g₀ hEq hjet1 hjet2 Tr Fix (Bt R) F
        (hBt R hR) hF hTr hFix
  have hCAjet : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 1 2 i
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (BC R) ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 1 2 i
            (connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_iteratedCovGrad_connectionDifferenceRaisedEndomorphism_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ i]
      _ ≤ (BC R) ^ 2 :=
        hc g₀ hEq hjet1 hjet2 g₁ P htie hδ_le hδ_nonneg hbound R hR hP
  have hAAform :
      AA = domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g₀ 0 1 OD) := by
    dsimp only [AA, OD]
    unfold deTurckVectorFieldCovariantDerivativeLoweredBase
    rw [covGrad_sub,
      DifferentialGeometry.Analysis.Sobolev.domDomCongrSection_sub]
  have hAA : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 0 2 i AA‖ ^ 2) ≤ (BO R) ^ 2 := by
    rw [hAAform, dom_h1_eq]
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 1 i OD‖ ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          iteratedCovGrad_zero, iteratedCovGrad_succ]
        nlinarith [sq_nonneg ‖OD‖]
      _ ≤ (BO R) ^ 2 := hOD
  have hAB : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 0 2 i AB‖ ^ 2) ≤ (BAB R) ^ 2 := by
    dsimp only [AB, OD]
    rw [wAlphaB_sub_eq_ccOperatorFieldComp (I := I) (M := M)]
    have hnorm := haprod g₀ hEq hjet1 hjet2
      (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD
      (BC R) (BO R) (hBC R hR) (hBO R hR) hCAjet hOD
    have hsquare := pow_le_pow_left₀
      (norm_nonneg
        (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
          (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD⟩ :
            SmoothCcTensorH1 g₀ 0 2))
      hnorm 2
    rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 0 2
      (ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD)] at hsquare
    simpa only [BAB, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hADform : AD = AA + AB := by
    dsimp only [AD, AA, AB]
    unfold deTurckVectorFieldCovariantDerivativeLowered
    abel
  have hAD : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2) ≤
        2 * ((BO R) ^ 2 + (BAB R) ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2,
          (2 * ‖iteratedCovGrad (I := I) g₀ 0 2 i AA‖ ^ 2 +
            2 * ‖iteratedCovGrad (I := I) g₀ 0 2 i AB‖ ^ 2) := by
        rw [hADform]
        apply Finset.sum_le_sum
        intro i _
        rw [iteratedCovGrad_add]
        exact norm_add_sq_le _ _
      _ = 2 * (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 0 2 i AA‖ ^ 2) +
          2 * (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 0 2 i AB‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (BO R) ^ 2 + 2 * (BAB R) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hAA (by norm_num))
          (mul_le_mul_of_nonneg_left hAB (by norm_num))
      _ = 2 * ((BO R) ^ 2 + (BAB R) ^ 2) := by ring
  have hWDform :
      WD = cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 AD := by
    dsimp only [WD, AD]
    rw [deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
      deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered, ← raise_sub]
  have hWD : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) ≤
        2 * ((BO R) ^ 2 + (BAB R) ^ 2) := by
    rw [hWDform]
    calc
      _ = ∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g₀ 0 AD i]
      _ ≤ 2 * ((BO R) ^ 2 + (BAB R) ^ 2) := hAD
  have hraw :
      (∑ i ∈ Finset.range 2,
        ‖iteratedCovGrad (I := I) g₀ 2 2 i
          (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gBase -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
        4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 2,
          4 * (Module.finrank ℝ E : ℝ) *
            ‖iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [WD] using
          normSq_iteratedCovGrad_deTurckLieCovariantDerivativeInsertion_backgroundDifference_le (I := I) (M := M) g₀ g₁ gBase g₀ i
      _ = 4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) := by
        rw [Finset.mul_sum]
  calc
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) *
        (∑ i ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 1 1 i WD‖ ^ 2) := hraw
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) *
        (2 * ((BO R) ^ 2 + (BAB R) ^ 2)) :=
      mul_le_mul_of_nonneg_left hWD
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ = (B R) ^ 2 := by
      symm
      simp only [B, Real.sq_sqrt (hQ R), Q]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/DeTurckLie/CovariantDerivativeInsertionBackgroundDifference.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/TailFirstOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private lemma sum5_sq_le_sq {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤
      (a + b + c + d + e) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd,
    mul_nonneg ha he, mul_nonneg hb hc, mul_nonneg hb hd,
    mul_nonneg hb he, mul_nonneg hc hd, mul_nonneg hc he,
    mul_nonneg hd he]

theorem tail_h1_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g₀ gBase Λ) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gBase +
                lieCorrectionZeroField (I := I) (M := M) g₀ g₁ gBase)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨BD, hBD, hD⟩ :=
    exists_uniform_deTurckLieCovariantDerivativeInsertionField_background_difference_jet_one_bound (I := I) (M := M) hDim gBase hΛ hδ₀
  obtain ⟨BI, hBI, hI⟩ :=
    insert_h1_uniform (I := I) (M := M) hDim gBase hΛ hδ₀
  obtain ⟨BV0, BV1, hBV0, hBV1, hV⟩ :=
    lieCorrectionZeroVectorBundle_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀
  obtain ⟨BA0, BA1, hBA0, hBA1, hA⟩ :=
    lieCorrectionZeroMixedConnection_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀
  obtain ⟨BR0, BR1, hBR0, hBR1, hRiem⟩ :=
    lieCorrectionZeroRiemann_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀
  let base : ℝ → ℝ := fun R =>
    BD R + BI R + BV0 R + BA0 R + BR0 R
  let slope : ℝ → ℝ := fun R => BV1 R + BA1 R + BR1 R
  let B0 : ℝ → ℝ := fun R => 5 * base R
  let B1 : ℝ → ℝ := fun R => 5 * slope R
  have hbase : ∀ R : ℝ, 0 ≤ R → 0 ≤ base R := by
    intro R hR
    dsimp only [base]
    exact add_nonneg
      (add_nonneg
        (add_nonneg (add_nonneg (hBD R hR) (hBI R hR)) (hBV0 R hR))
        (hBA0 R hR))
      (hBR0 R hR)
  have hslope : ∀ R : ℝ, 0 ≤ R → 0 ≤ slope R := by
    intro R hR
    dsimp only [slope]
    exact add_nonneg (add_nonneg (hBV1 R hR) (hBA1 R hR)) (hBR1 R hR)
  refine ⟨B0, B1,
    fun R hR => mul_nonneg (by norm_num) (hbase R hR),
    fun R hR => mul_nonneg (by norm_num) (hslope R hR), ?_⟩
  intro g₀ hEq hjet g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA_nonneg hP htop
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hjet3 := hjet 3 (by norm_num)
  have hDf := hD g₀ hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ) hδ_le hδ_nonneg hbound R hR hP
  have hIf := hI g₀ hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ) hδ_le hδ_nonneg hbound R hR hP
  have hVf := hV g₀ hEq hjet1 hjet2 g₁ P htie
    (δ := δ) hδ_le hδ_nonneg hbound R A hR hA_nonneg hP htop
  have hAf := hA g₀ hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ) hδ_le hδ_nonneg hbound R A hR hA_nonneg hP htop
  have hRf := hRiem g₀ hEq hjet g₁ P htie
    (δ := δ) hδ_le hδ_nonneg hbound R A hR hA_nonneg hP htop
  let dR : ℝ := BD R
  let iR : ℝ := BI R
  let vR : ℝ := BV0 R + BV1 R * A
  let aR : ℝ := BA0 R + BA1 R * A
  let rR : ℝ := BR0 R + BR1 R * A
  have hdR : 0 ≤ dR := by simpa only [dR] using hBD R hR
  have hiR : 0 ≤ iR := by simpa only [iR] using hBI R hR
  have hvR : 0 ≤ vR := by
    dsimp only [vR]
    exact add_nonneg (hBV0 R hR) (mul_nonneg (hBV1 R hR) hA_nonneg)
  have haR : 0 ≤ aR := by
    dsimp only [aR]
    exact add_nonneg (hBA0 R hR) (mul_nonneg (hBA1 R hR) hA_nonneg)
  have hrR : 0 ≤ rR := by
    dsimp only [rR]
    exact add_nonneg (hBR0 R hR) (mul_nonneg (hBR1 R hR) hA_nonneg)
  have htail := deTurckLieLowerOrderTail_h1_bound_of_component_bounds (I := I) (M := M) g₀ g₁ gBase
    dR iR vR aR rR
    (by simpa only [dR] using hDf)
    (by simpa only [iR] using hIf)
    (by simpa only [vR] using hVf)
    (by simpa only [aR] using hAf)
    (by simpa only [rR] using hRf)
  have hinside :
      0 ≤ 5 * (dR ^ 2 + iR ^ 2 + vR ^ 2 + aR ^ 2 + rR ^ 2) := by
    positivity
  rw [Real.sq_sqrt hinside] at htail
  have hfive := sum5_sq_le_sq hdR hiR hvR haR hrR
  have hB : B0 R + B1 R * A = 5 * (dR + iR + vR + aR + rR) := by
    dsimp only [B0, B1, base, slope, dR, iR, vR, aR, rR]
    ring
  refine htail.trans ?_
  rw [hB]
  nlinarith [hfive, sq_nonneg (dR + iR + vR + aR + rR)]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/TailFirstOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/LowOrderRicciBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem iteratedCovGrad_smul_real
    (g : SmoothRiemannianMetric I M) (r s j : ℕ) (c : ℝ)
    (W : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • W) =
      c • iteratedCovGrad (I := I) g r s j W := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
      rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih,
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem pure_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ =
      pureTrace (I := I) (M := M) g₀ g₁ 2 := by
  rfl


theorem linearizedRicciConnectionDifferenceOrder0CoeffField_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace2_h2_uniform (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨Ck, hCk, hkerPt⟩ :=
    ricci0_ker_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨Bk0, Bk1, hBk0, hBk1, hker⟩ :=
    h1_grid_uniform (I := I) (M := M) hDim gBase hΛ0
      (r := 2) (s := 4) Ck hCk
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * Bk0 R
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * Bk1 R
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (hBk0 R hR), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (hBk1 R hR), ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 htop
  have hkernel : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 4 i
        (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)‖ ^ 2) ≤
      (Bk0 R + Bk1 R * A) ^ 2 := by
    refine hker g₀ hEq hjet1 hjet2 P
      (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)
      R A hR hA hP2 htop ?_
    intro i hi x
    simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
      hkerPt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x
  let pureF : SmoothCcTensor g₀ 4 2 :=
    cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
  let R1 : SmoothCcTensor g₀ 4 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceArgPerm0231
  let R2 : SmoothCcTensor g₀ 4 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceArgPerm0321
  let R3 : SmoothCcTensor g₀ 4 2 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceArgPerm2301
  have hcomb : ricciCometricFourTraceCastG0 (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) • (R1 + R2 - pureF - R3) := by
    simpa only [pureF, R1, R2, R3] using
      ricciCometricFourTraceCastG0_eq_reindex_combination
        (I := I) (M := M) g₀ g₁
  have hreindex : ∀ (ρ : Equiv.Perm (Fin 4)) (i : ℕ),
      ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF ρ)‖ =
      ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ := by
    intro ρ i
    rw [iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
      norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
  have hpure : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2) ≤
      (Bt R) ^ 2 := by
    have ht := htrace g₀ hEq hjet1 hjet2 g₁ P htie
      hδ_le hδ_nonneg hbound (Equiv.refl (Fin 4)) R hR hP2
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 4 2 i
            (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2
              (Equiv.refl (Fin 4)))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [reindexedPureTrace, iteratedCovGrad_reindexCoefficientInputSlots
          (I := I) (M := M),
          norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
        dsimp only [pureF]
        rw [pure_eq (I := I) (M := M) g₀ g₁]
      _ ≤ (Bt R) ^ 2 := ht
  have hcastNorm : ∀ i : ℕ,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ≤
      2 * ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ := by
    intro i
    rw [hcomb, iteratedCovGrad_smul_real,
      iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      norm_smul, Real.norm_eq_abs,
      show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
    have h1 := norm_add_le
      (iteratedCovGrad (I := I) g₀ 4 2 i R1)
      (iteratedCovGrad (I := I) g₀ 4 2 i R2)
    have h2 := norm_sub_le
      (iteratedCovGrad (I := I) g₀ 4 2 i R1 +
        iteratedCovGrad (I := I) g₀ 4 2 i R2)
      (iteratedCovGrad (I := I) g₀ 4 2 i pureF)
    have h3 := norm_sub_le
      (iteratedCovGrad (I := I) g₀ 4 2 i R1 +
        iteratedCovGrad (I := I) g₀ 4 2 i R2 -
        iteratedCovGrad (I := I) g₀ 4 2 i pureF)
      (iteratedCovGrad (I := I) g₀ 4 2 i R3)
    rw [show ‖iteratedCovGrad (I := I) g₀ 4 2 i R1‖ =
        ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm0231 i,
      show ‖iteratedCovGrad (I := I) g₀ 4 2 i R2‖ =
        ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm0321 i] at h1
    rw [show ‖iteratedCovGrad (I := I) g₀ 4 2 i R3‖ =
        ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex fourTraceArgPerm2301 i] at h3
    linarith [norm_nonneg
      (iteratedCovGrad (I := I) g₀ 4 2 i pureF)]
  have hcast : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 4 2 i
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2) ≤
      (2 * Bt R) ^ 2 := by
    have hsq : ∀ i : ℕ,
        ‖iteratedCovGrad (I := I) g₀ 4 2 i
          (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)‖ ^ 2 ≤
        4 * ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2 := by
      intro i
      have h := pow_le_pow_left₀ (norm_nonneg _) (hcastNorm i) 2
      nlinarith
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          4 * ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i
      _ = 4 * (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (Bt R) ^ 2 :=
        mul_le_mul_of_nonneg_left hpure (by norm_num)
      _ = (2 * Bt R) ^ 2 := by ring
  rw [linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField
    (I := I) (M := M) g₀ g₁]
  have hout := happ g₀ hEq hjet1 hjet2
    (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
    (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)
    (2 * Bt R) (Bk0 R + Bk1 R * A)
    (mul_nonneg (by norm_num) (hBt R hR))
    (add_nonneg (hBk0 R hR) (mul_nonneg (hBk1 R hR) hA))
    hcast hkernel
  have hsquare := pow_le_pow_left₀
    (norm_nonneg
      (⟨ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁)⟩ :
          SmoothCcTensorH1 g₀ 2 2)) hout 2
  rw [smooth_cc_tensor_h1_norm_sq_eq_covariant_jet (I := I) (M := M) g₀ 2 2
    (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
      (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
      (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁))] at hsquare
  have houtJet : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
          (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
          (linearizedRicciConnectionDifferenceOrder0KernelField (I := I) g₀ g₁))‖ ^ 2) ≤
      (Capp * (2 * Bt R) * (Bk0 R + Bk1 R * A)) ^ 2 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add] using hsquare
  have hfactor :
      Capp * (2 * Bt R) * (Bk0 R + Bk1 R * A) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact houtJet

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/LowOrderRicciBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/RicciConnectionDifferenceFirstOrderBounds.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2),
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ P y v w) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          gFibreOpBound (I := I) (M := M) g₀
              (ccTensorBilinSymm (I := I) g₀ P) δ →
          ∀ (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciConnectionDifferenceOrder1CoeffField
                (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 :=
  exists_uniform_linearizedRicciConnectionDifferenceOrder1CoeffField_jet_two_tame_bound (EU := E) (HU := H) (IU := I) (MU := M)
    hDim gBase hΛ hδ₀

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/RicciConnectionDifferenceFirstOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Path/RemainderConvexBounds.lean ======
section


set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_uniform_component_bounds
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (C : ConvexJetConstants)
    (hC : HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ C)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g 0 2)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ₀)
        (hδ' : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g 2 2 i
              (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g gBase
                T T' hδ hδ' s)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  exact ricciDeTurckRemainderZeroOrderCoefficient_h1_tame_bound_of_segment_bounds (I := I) (M := M) hDim g gBase
    hδ₀_nonneg hδ₀_lt C.secondOrder C.thirdOrder hC.secondOrder_nonneg hC.thirdOrder_nonneg
    hpath2 hpath3

set_option backward.isDefEq.respectTransparency true in
theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
            (∑ i ∈ Finset.range 2,
              ‖iteratedCovGrad (I := I) g 2 2 i
                (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g gBase
                  T T' hδ hδ' s)‖ ^ 2) ≤
              (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := exists_convex_jets (I := I) (M := M) gBase hΛ
  obtain ⟨Br0, Br1, hBr0, hBr1, hric⟩ :=
    linearizedRicciConnectionDifferenceOrder0CoeffField_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  obtain ⟨Bd0, Bd1, hBd0, hBd1, hdla⟩ :=
    exists_uniform_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  obtain ⟨Bt0, Bt1, hBt0, hBt1, htail⟩ :=
    tail_h1_uniform (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  let R0 : ℝ → ℝ := fun R => Br0 (C.secondOrder * R)
  let R1 : ℝ → ℝ := fun R => Br1 (C.secondOrder * R) * C.thirdOrder
  let D0 : ℝ → ℝ := fun R => Bd0 (C.secondOrder * R)
  let D1 : ℝ → ℝ := fun R => Bd1 (C.secondOrder * R) * C.thirdOrder
  let T0 : ℝ → ℝ := fun R => Bt0 (C.secondOrder * R)
  let T1 : ℝ → ℝ := fun R => Bt1 (C.secondOrder * R) * C.thirdOrder
  let B0 : ℝ → ℝ := fun R => 4 * (R0 R + D0 R + T0 R)
  let B1 : ℝ → ℝ := fun R => 4 * (R1 R + D1 R + T1 R)
  have hCR : ∀ R : ℝ, 0 ≤ R → 0 ≤ C.secondOrder * R := fun R hR =>
    mul_nonneg hC.secondOrder_nonneg hR
  have hR0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R0 R := fun R hR =>
    hBr0 (C.secondOrder * R) (hCR R hR)
  have hR1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R1 R := fun R hR =>
    mul_nonneg (hBr1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  have hD0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D0 R := fun R hR =>
    hBd0 (C.secondOrder * R) (hCR R hR)
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := fun R hR =>
    mul_nonneg (hBd1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  have hT0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ T0 R := fun R hR =>
    hBt0 (C.secondOrder * R) (hCR R hR)
  have hT1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ T1 R := fun R hR =>
    mul_nonneg (hBt1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  refine ⟨B0, B1, fun R hR => mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hR0 R hR) (hD0 R hR)) (hT0 R hR)),
    fun R hR => mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hR1 R hR) (hD1 R hR)) (hT1 R hR)), ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3' s hs
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hjet3 := hjet 3 (by norm_num)
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  have hlow : 0 ≤ C.secondOrder * R := mul_nonneg hC.secondOrder_nonneg hR
  have hhigh : 0 ≤ C.thirdOrder * A := mul_nonneg hC.thirdOrder_nonneg hA
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.secondOrder * R) ^ 2 := by
    simpa only [P] using hpath2 T T' R hR hT2 hT2' s hs
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.thirdOrder * A) ^ 2 := by
    simpa only [P] using hpath3 T T' A hA hT3 hT3' s hs
  have hsingle : ‖iteratedCovGrad (I := I) g 0 2 3 P‖ ^ 2 ≤
      ∑ j ∈ Finset.range 4,
        ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact Finset.single_le_sum
      (f := fun j : ℕ => ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem
  have htopSq : ‖iteratedCovGrad (I := I) g 0 2 3 P‖ ^ 2 ≤
      (C.thirdOrder * A) ^ 2 := hsingle.trans hP3
  have htop : ‖iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ C.thirdOrder * A := by
    nlinarith [htopSq, hhigh,
      norm_nonneg (iteratedCovGrad (I := I) g 0 2 3 P)]
  have hPbound : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  let RB : ℝ := R0 R + R1 R * A
  let DB : ℝ := D0 R + D1 R * A
  let TB : ℝ := T0 R + T1 R * A
  have hRB : 0 ≤ RB := add_nonneg (hR0 R hR) (mul_nonneg (hR1 R hR) hA)
  have hDB : 0 ≤ DB := add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
  have hTB : 0 ≤ TB := add_nonneg (hT0 R hR) (mul_nonneg (hT1 R hR) hA)
  have hRicRaw := hric g hEq hjet1 hjet2 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 htop
  have hRic : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g 2 2 i
        (linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g g₁)‖ ^ 2) ≤ RB ^ 2 := by
    simpa only [RB, R0, R1, mul_assoc] using hRicRaw
  have hDlaRaw := hdla g hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 htop
  have hDla : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g₁ gBase)‖ ^ 2) ≤
      DB ^ 2 := by
    simpa only [DB, D0, D1, mul_assoc] using hDlaRaw
  have hTailRaw := htail g hEq hjet g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 htop
  have hTail : (∑ i ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g 2 2 i
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g₁ gBase +
          lieCorrectionZeroField (I := I) (M := M) g g₁ gBase)‖ ^ 2) ≤ TB ^ 2 := by
    simpa only [TB, T0, T1, mul_assoc] using hTailRaw
  have hraw := ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_component_bounds (I := I) (M := M) g gBase T T' hδ hδ'
    s RB DB TB (by simpa only [g₁] using hRic)
    (by simpa only [g₁] using hDla) (by simpa only [g₁] using hTail)
  have hinside : 0 ≤ 4 * (4 * RB ^ 2 + DB ^ 2 + TB ^ 2) := by
    positivity
  have hbound : (Real.sqrt (4 * (4 * RB ^ 2 + DB ^ 2 + TB ^ 2))) ^ 2 ≤
      (4 * (RB + DB + TB)) ^ 2 := by
    rw [Real.sq_sqrt hinside]
    nlinarith [sq_nonneg RB, sq_nonneg DB, sq_nonneg TB,
      mul_nonneg hRB hDB, mul_nonneg hRB hTB, mul_nonneg hDB hTB]
  have hfactor : 4 * (RB + DB + TB) = B0 R + B1 R * A := by
    dsimp only [RB, DB, TB, B0, B1]
    ring
  exact hraw.trans (hbound.trans_eq (by rw [hfactor]))

theorem ricciDeTurckRemainderZeroOrderPathIntegral_h1_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g 2 2 i
              (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T T'
                hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hcoeff⟩ :=
    ricciDeTurckRemainderZeroOrderCoefficient_h1_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_nonneg hδ₀_lt
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt
  have hBA : 0 ≤ B0 R + B1 R * A :=
    add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hA)
  have hpath := path_jetL2_le (I := I) (M := M) g 2 2 1
    (fun s => ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g gBase T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀)) metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g gBase T T' hδ hδ')
    (hcoeff g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3')
  simpa only [ricciDeTurckRemainderZeroOrderPathIntegral] using hpath

theorem ricciDeTurckRemainderFirstOrderCoefficient_h2_bound_of_uniform_component_bounds
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (C : ConvexJetConstants)
    (hC : HasUniformConvexPerturbationJetBounds (I := I) (M := M) gBase Λ C)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T T' : SmoothCcTensor g 0 2)
        (hδ : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ₀)
        (hδ' : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T') δ₀)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 3 2 i
              (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase
                T T' hδ hδ' s)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  exact ricciDeTurckRemainderFirstOrderCoefficient_h2_tame_bound_of_segment_bounds (I := I) (M := M) hDim g gBase
    hδ₀_nonneg hδ₀_lt C.secondOrder C.thirdOrder hC.secondOrder_nonneg hC.thirdOrder_nonneg
    hpath2 hpath3

theorem ricciDeTurckRemainderFirstOrderCoefficient_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
            (∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 3 2 i
                (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase
                  T T' hδ hδ' s)‖ ^ 2) ≤
              (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := exists_convex_jets (I := I) (M := M) gBase hΛ
  obtain ⟨Br0, Br1, hBr0, hBr1, hric⟩ :=
    exists_uniform_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  obtain ⟨Bl0, Bl1, hBl0, hBl1, hlie⟩ :=
    deTurckLieFirstOrder_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_lt
  let R0 : ℝ → ℝ := fun R => Br0 (C.secondOrder * R)
  let R1 : ℝ → ℝ := fun R => Br1 (C.secondOrder * R) * C.thirdOrder
  let L0 : ℝ → ℝ := fun R => Bl0 (C.secondOrder * R)
  let L1 : ℝ → ℝ := fun R => Bl1 (C.secondOrder * R) * C.thirdOrder
  let B0 : ℝ → ℝ := fun R => 4 * R0 R + 2 * L0 R
  let B1 : ℝ → ℝ := fun R => 4 * R1 R + 2 * L1 R
  have hCR : ∀ R : ℝ, 0 ≤ R → 0 ≤ C.secondOrder * R := fun R hR =>
    mul_nonneg hC.secondOrder_nonneg hR
  have hR0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R0 R := fun R hR =>
    hBr0 (C.secondOrder * R) (hCR R hR)
  have hR1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ R1 R := fun R hR =>
    mul_nonneg (hBr1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  have hL0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ L0 R := fun R hR =>
    hBl0 (C.secondOrder * R) (hCR R hR)
  have hL1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ L1 R := fun R hR =>
    mul_nonneg (hBl1 (C.secondOrder * R) (hCR R hR)) hC.thirdOrder_nonneg
  refine ⟨B0, B1, fun R hR => add_nonneg
      (mul_nonneg (by norm_num) (hR0 R hR))
      (mul_nonneg (by norm_num) (hL0 R hR)),
    fun R hR => add_nonneg
      (mul_nonneg (by norm_num) (hR1 R hR))
      (mul_nonneg (by norm_num) (hL1 R hR)), ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3' s hs
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hjet3 := hjet 3 (by norm_num)
  obtain ⟨hpath2, hpath3⟩ := hC.bounds g hEq hjet
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  have hlow : 0 ≤ C.secondOrder * R := mul_nonneg hC.secondOrder_nonneg hR
  have hhigh : 0 ≤ C.thirdOrder * A := mul_nonneg hC.thirdOrder_nonneg hA
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.secondOrder * R) ^ 2 := by
    simpa only [P] using hpath2 T T' R hR hT2 hT2' s hs
  have hP3 : (∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ (C.thirdOrder * A) ^ 2 := by
    simpa only [P] using hpath3 T T' A hA hT3 hT3' s hs
  have hPbound : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  let RB : ℝ := R0 R + R1 R * A
  let LB : ℝ := L0 R + L1 R * A
  have hRB : 0 ≤ RB := add_nonneg (hR0 R hR) (mul_nonneg (hR1 R hR) hA)
  have hLB : 0 ≤ LB := add_nonneg (hL0 R hR) (mul_nonneg (hL1 R hR) hA)
  have hRicRaw := hric g hEq hjet1 hjet2 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 hP3
  have hRic : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 3 2 i
        (linearizedRicciConnectionDifferenceOrder1CoeffField
          (I := I) (M := M) g g₁)‖ ^ 2) ≤ RB ^ 2 := by
    simpa only [RB, R0, R1, mul_assoc] using hRicRaw
  have hLieRaw := hlie g hEq hjet1 hjet2 hjet3 g₁ P htie
    (δ := δ₀) le_rfl hδ₀_nonneg hPbound
    (C.secondOrder * R) (C.thirdOrder * A) hlow hhigh hP2 hP3
  have hLie : (∑ i ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 3 2 i
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g g₁ gBase)‖ ^ 2) ≤
      LB ^ 2 := by
    simpa only [LB, L0, L1, mul_assoc] using hLieRaw
  have hraw := rhs_one_coefficient_sobolev_two_bound (I := I) (M := M) g gBase T T' hδ hδ'
    s RB LB (by simpa only [g₁] using hRic) (by simpa only [g₁] using hLie)
  have hinside : 0 ≤ 2 * (4 * RB ^ 2 + LB ^ 2) := by positivity
  have hbound : (Real.sqrt (2 * (4 * RB ^ 2 + LB ^ 2))) ^ 2 ≤
      (4 * RB + 2 * LB) ^ 2 := by
    rw [Real.sq_sqrt hinside]
    nlinarith [sq_nonneg RB, sq_nonneg LB, mul_nonneg hRB hLB]
  have hfactor : 4 * RB + 2 * LB = B0 R + B1 R * A := by
    dsimp only [RB, LB, B0, B1]
    ring
  exact hraw.trans (hbound.trans_eq (by rw [hfactor]))

theorem ricciDeTurckRemainderFirstOrderPathIntegral_h2_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ ≤ A →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 3 2 i
              (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g gBase T T'
                hδ₀_lt hδ hδ₀_lt hδ')‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hcoeff⟩ :=
    ricciDeTurckRemainderFirstOrderCoefficient_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀_nonneg hδ₀_lt
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt
  have hBA : 0 ≤ B0 R + B1 R * A :=
    add_nonneg (hB0 R hR) (mul_nonneg (hB1 R hR) hA)
  have hpath := path_jetL2_le (I := I) (M := M) g 3 2 2
    (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase T T' hδ hδ' s)
    (metricPerturbationPathDomain (δ := δ₀) (δ' := δ₀)) metricPerturbationPathDomain_isOpen hSI
    (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gBase T T' hδ hδ')
    (hcoeff g hEq hjet T T' hδ hδ' R A hR hA hT2 hT2' hT3 hT3')
  simpa only [ricciDeTurckRemainderFirstOrderPathIntegral] using hpath

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Path/RemainderConvexBounds.lean ======
