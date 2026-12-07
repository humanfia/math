-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/TensorHilbert/DeTurckLie/Kernel/Uniform.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Grid/TameBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/DeTurckLie/ConnectionDifferenceDerivativeCoefficient.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.TraceRadiusFreeBounds
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TraceGrid
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.FixedConnectionSecondOrderBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/DeTurckLie/Kernel/Uniform.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Combinatorics
open DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DeTurckLieConnectionDifferenceDerivativeKernelBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
private theorem kernel_grid_of_conn
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 1 2 j
                (connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
              ((iteratedCovGrad (I := I) g₀ 1 3 i
                (deTurckLieConnectionDifferenceDerivativeKernel (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
            C i * antidiagonalTupleGridPartialSum
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  let CQ1 : ℕ → ℝ := fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'), CA l * antidiagonalTuplePairCount (i' + 2) (l + 2)
  let CQ2 : ℕ → ℝ := fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * F i' *
      ∑ l ∈ Finset.range (j + 1 - i'), CA l * antidiagonalTuplePairCount (i' + 2) (l + 2)
  let CQ3 : ℕ → ℝ := fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
    (Module.finrank ℝ E : ℝ) * CA i' *
      ∑ l ∈ Finset.range (j + 1 - i'), F l * antidiagonalTuplePairCount (i' + 2) (l + 2)
  have hCQ1_nn : ∀ j, 0 ≤ CQ1 j := by
    intro j
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hCA_nn i'))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hCA_nn l) (pair_nonneg _ _)))
  have hCQ2_nn : ∀ j, 0 ≤ CQ2 j := by
    intro j
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hF i'))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hCA_nn l) (pair_nonneg _ _)))
  have hCQ3_nn : ∀ j, 0 ≤ CQ3 j := by
    intro j
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hCA_nn i'))
        (Finset.sum_nonneg fun l _ => mul_nonneg (hF l) (pair_nonneg _ _)))
  refine ⟨fun i =>
      2 * (2 * (2 * (2 * (2 * (2 * (2 * CA (i + 1) + 2 * F (i + 1)) + 2 * CQ1 i)
        + 2 * CQ2 i) + 2 * CQ1 i) + 2 * CQ3 i) + 2 * CQ1 i) + 2 * CQ3 i,
    fun i => by
      have := hCA_nn (i + 1)
      have := hF (i + 1)
      have := hCQ1_nn i
      have := hCQ2_nn i
      have := hCQ3_nn i
      positivity, ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (i + 3)
  have hW_ge1 : 1 ≤ W := one_le_antidiagonalTupleGridPartialSum b hb (by omega)
  have harm : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 1 2 i'
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      CA i' * antidiagonalTupleGridPartialSum b (i' + 2) := by
    intro i' _
    simpa only [antidiagonalTupleGridPartialSum, b] using
      hCA g₀ g₁ T htie hδ_le hδ_nonneg hbound i' x
  have hfixWin : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 1 2 i'
          (connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤
      F i' * antidiagonalTupleGridPartialSum b (i' + 2) := by
    intro i' hi'
    refine (hfix i' (by omega) x).trans ?_
    have hone : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b (i' + 2) :=
      one_le_antidiagonalTupleGridPartialSum b hb (by omega)
    nlinarith [hF i']
  have hQ1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g₁)).toSection x) ≤ CQ1 i * W :=
    quad_tower (I := I) (M := M) g₀ g₁ g₁ i x b hb
      CA CA hCA_nn hCA_nn harm harm
  have hQ2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g_bg g₁)).toSection x) ≤ CQ2 i * W :=
    quad_tower (I := I) (M := M) g₀ g_bg g₁ i x b hb
      F CA hF hCA_nn hfixWin harm
  have hQ3 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i
        (deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ CQ3 i * W :=
    quad_tower (I := I) (M := M) g₀ g₁ g_bg i x b hb
      CA F hCA_nn hF harm hfixWin
  have hrs_eq : ∀ (σ : Equiv.Perm (Fin 3)) (A : SmoothCcTensor g₀ 1 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 3 i
          (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ A)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 3 i A).toSection x) := by
    intro σ A
    exact riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
      (I := I) (M := M) g₀ 1 3 σ A
      (rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ A)
      (fun y d => by rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i
        (covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤ CA (i + 1) * W := by
    rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs
      (I := I) (M := M) g₀ 1 2 i (connectionDifferenceSection (I := I) g₁ g₀) x]
    simpa only [W, antidiagonalTupleGridPartialSum, b] using
      hCA g₀ g₁ T htie hδ_le hδ_nonneg hbound (i + 1) x
  have hA2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i
        (covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g_bg g₀))).toSection x) ≤ F (i + 1) * W := by
    rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs
      (I := I) (M := M) g₀ 1 2 i (connectionDifferenceSection (I := I) g_bg g₀) x]
    refine (hfix (i + 1) (by omega) x).trans ?_
    nlinarith [hF (i + 1), hW_ge1]
  let A1 := covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)
  let A2 := covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g_bg g₀)
  let Q11 := deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g₁
  let Qbg1 := deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g_bg g₁
  let Q1bg := deTurckLieConnectionDifferenceDerivativeQuad (I := I) (M := M) g₀ g₁ g_bg
  let P1 := rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (0 : Fin 3) 2) Q11
  let P2 := rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (0 : Fin 3) 2) Q1bg
  let P3 := rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) Q11
  let P4 := rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) Q1bg
  have hP1_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i P1).toSection x) ≤ CQ1 i * W :=
    le_of_eq_of_le (hrs_eq (Equiv.swap (0 : Fin 3) 2) Q11) hQ1
  have hP2_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i P2).toSection x) ≤ CQ3 i * W :=
    le_of_eq_of_le (hrs_eq (Equiv.swap (0 : Fin 3) 2) Q1bg) hQ3
  have hP3_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i P3).toSection x) ≤ CQ1 i * W :=
    le_of_eq_of_le (hrs_eq (finRotate 3) Q11) hQ1
  have hP4_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 3 i P4).toSection x) ≤ CQ3 i * W :=
    le_of_eq_of_le (hrs_eq (finRotate 3) Q1bg) hQ3
  have t1 :=
    riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i A1 A2 x
  have t2 :=
    riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2) Q11 x
  have t3 :=
    riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11) Qbg1 x
  have t4 :=
    riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11 - Qbg1) P1 x
  have t5 :=
    riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i (A1 - A2 + Q11 - Qbg1 - P1) P2 x
  have t6 :=
    riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i
    (A1 - A2 + Q11 - Qbg1 - P1 + P2) P3 x
  have t7 :=
    riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 1 3 i
    (A1 - A2 + Q11 - Qbg1 - P1 + P2 - P3) P4 x
  have hKK : deTurckLieConnectionDifferenceDerivativeKernel (I := I) (M := M) g₀ g₁ g_bg =
      A1 - A2 + Q11 - Qbg1 - P1 + P2 - P3 + P4 := rfl
  rw [hKK]
  linarith [t1, t2, t3, t4, t5, t6, t7, hA1, hA2, hQ1, hQ2, hQ3,
    hP1_le, hP2_le, hP3_le, hP4_le]

omit [SigmaCompactSpace M] in
private theorem lowered_grid_of_conn
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 1 2 j
                (connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((iteratedCovGrad (I := I) g₀ 0 4 i
                (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
            C i * antidiagonalTupleGridPartialSum
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  obtain ⟨C, hC_nn, hC⟩ := kernel_grid_of_conn (I := I) (M := M) hδ₀ F hF
  refine ⟨C, hC_nn, ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  have hbridge : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((iteratedCovGrad (I := I) g₀ 1 3 i
          (deTurckLieConnectionDifferenceDerivativeKernel (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
    have h := riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
      (I := I) (M := M) g₀ 2
      (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) i x
    rw [lower_raise (I := I) (M := M) g₀ g₁ g_bg] at h
    exact h.symm
  rw [hbridge]
  exact hC g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound i hi x

omit [SigmaCompactSpace M] in
private theorem sym_grid_of_conn
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 1 2 j
                (connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
              ((iteratedCovGrad (I := I) g₀ 0 4 i
                (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
            C i * antidiagonalTupleGridPartialSum
              (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (i + 3) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ := lowered_grid_of_conn (I := I) (M := M) hδ₀ F hF
  let fr : ℝ := Module.finrank ℝ E
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  let CP : ℕ → ℝ := fun _ => fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1)
  have hCP_nn : ∀ i', 0 ≤ CP i' := by
    intro i'
    dsimp only [CP]
    positivity
  let CLT : ℕ → ℝ := fun i => operatorFieldApplicationGdiag (E := E) i * ∑ i' ∈ Finset.range (i + 1),
    CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
      CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)
  have hCLT_nn : ∀ i, 0 ≤ CLT i := by
    intro i
    exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg (hCL_nn l) (pair_nonneg _ _)))
  refine ⟨fun i => 4 * (2 * CL i + 2 * CLT i),
    fun i => by
      have := hCL_nn i
      have := hCLT_nn i
      positivity, ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (i + 3)
  have hPfac : ∀ i', i' ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
        ((iteratedCovGrad (I := I) g₀ 4 4 i'
          (slotInsertEndoCc (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))).toSection x) ≤
      CP i' * antidiagonalTupleGridPartialSum b (i' + 1) := by
    intro i' _
    refine (insert_riemannianFiberNormSq (I := I) (M := M) g₀ T i' x).trans ?_
    have hfr3_nn : (0 : ℝ) ≤ fr ^ 3 := by positivity
    match i' with
    | 0 =>
        have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ ^ 2 := by
          rw [iteratedCovGrad_zero]
          exact symmC0_riemannianFiberNormSq_le (I := I) (M := M) g₀ T hδ_nonneg hbound x
        have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := by nlinarith [hδ_nonneg, hδ_le]
        have hwin1 : (1 : ℝ) ≤ antidiagonalTupleGridPartialSum b (0 + 1) :=
          one_le_antidiagonalTupleGridPartialSum b hb (by omega)
        have hle1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ fr ^ 2 * δ₀ ^ 2 :=
          h0.trans (mul_le_mul_of_nonneg_left hδsq (by positivity))
        calc
          fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
                ((iteratedCovGrad (I := I) g₀ 0 2 0
                  (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
              ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2) := mul_le_mul_of_nonneg_left hle1 hfr3_nn
          _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) := by
                refine mul_le_mul_of_nonneg_left ?_ hfr3_nn
                linarith
          _ ≤ (fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1)) * antidiagonalTupleGridPartialSum b (0 + 1) := by
                refine le_mul_of_one_le_right ?_ hwin1
                positivity
          _ = CP 0 * antidiagonalTupleGridPartialSum b (0 + 1) := rfl
    | (m + 1) =>
        have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
              (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤ b (m + 1) :=
          riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le_deTurckLieConnectionDifferenceDerivative
            (I := I) (M := M) g₀ T (m + 1) x
        have h2 : b (m + 1) ≤ Combinatorics.antidiagonalTupleGrid b (m + 1) :=
          single_le_antidiagonalTupleGridPartialSum b hb (m + 1) (by omega)
        have h3 : Combinatorics.antidiagonalTupleGrid b (m + 1) ≤
            antidiagonalTupleGridPartialSum b ((m + 1) + 1) :=
          antidiagonalTupleGrid_le_partialSum b hb (by omega)
        have hfac1 : (1 : ℝ) ≤ fr ^ 2 * δ₀ ^ 2 + 1 :=
          le_add_of_nonneg_left (by positivity)
        have hwin_nn : 0 ≤ antidiagonalTupleGridPartialSum b ((m + 1) + 1) := antidiagonalTupleGridPartialSum_nonneg b hb _
        calc
          fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
                  (ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
              ≤ fr ^ 3 * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
                refine mul_le_mul_of_nonneg_left ?_ hfr3_nn
                exact h1.trans (h2.trans h3)
          _ ≤ CP (m + 1) * antidiagonalTupleGridPartialSum b ((m + 1) + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ hwin_nn
                calc
                  fr ^ 3 = fr ^ 3 * 1 := by ring
                  _ ≤ fr ^ 3 * (fr ^ 2 * δ₀ ^ 2 + 1) :=
                    mul_le_mul_of_nonneg_left hfac1 hfr3_nn
  have hLT : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredPerturb (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      CLT i * W := by
    refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 0 4 4
      (slotInsertEndoCc (I := I) (M := M) g₀ 3
        (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))
      (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) x).trans ?_
    have hcell : ∀ i' ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
            ((iteratedCovGrad (I := I) g₀ 4 4 i'
              (slotInsertEndoCc (I := I) (M := M) g₀ 3
                (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))).toSection x) *
          ∑ l ∈ Finset.range (i + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 4 l
                (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W := by
      intro i' hi'
      rw [Finset.mem_range] at hi'
      have hi'_le : i' ≤ i := by omega
      have hA1 := hPfac i' hi'_le
      have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) ≤
          ∑ l ∈ Finset.range (i + 1 - i'), CL l * antidiagonalTupleGridPartialSum b (l + 3) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_range] at hl
        exact hCL g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound l (by omega) x
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
        Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _
      have hA1_rhs_nn : 0 ≤ CP i' * antidiagonalTupleGridPartialSum b (i' + 1) :=
        mul_nonneg (hCP_nn i') (antidiagonalTupleGridPartialSum_nonneg b hb (i' + 1))
      refine (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn).trans ?_
      rw [Finset.mul_sum]
      rw [show (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W =
          ∑ l ∈ Finset.range (i + 1 - i'),
            (CP i' * (CL l * antidiagonalTuplePairCount (i' + 1) (l + 3))) * W by
        rw [Finset.mul_sum, Finset.sum_mul]]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      have hpair : antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b (l + 3) ≤
          antidiagonalTuplePairCount (i' + 1) (l + 3) * antidiagonalTupleGridPartialSum b (i + 3) :=
        grid_mul_le b hb (i' + 1) (l + 3) (i + 3) (by omega)
      calc
        CP i' * antidiagonalTupleGridPartialSum b (i' + 1) * (CL l * antidiagonalTupleGridPartialSum b (l + 3)) =
            (CP i' * CL l) * (antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b (l + 3)) := by ring
        _ ≤ (CP i' * CL l) *
            (antidiagonalTuplePairCount (i' + 1) (l + 3) * antidiagonalTupleGridPartialSum b (i + 3)) := by
              exact mul_le_mul_of_nonneg_left hpair (mul_nonneg (hCP_nn i') (hCL_nn l))
        _ = (CP i' * (CL l * antidiagonalTuplePairCount (i' + 1) (l + 3))) * W := by
              dsimp only [W]
              ring
    calc
      operatorFieldApplicationGdiag (E := E) i *
          ∑ i' ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
                ((iteratedCovGrad (I := I) g₀ 4 4 i'
                  (slotInsertEndoCc (I := I) (M := M) g₀ 3
                    (deTurckLieConnectionDifferenceDerivativePerturb (I := I) (M := M) g₀ T))).toSection x) *
              ∑ l ∈ Finset.range (i + 1 - i'),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 4 l
                    (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        operatorFieldApplicationGdiag (E := E) i *
          ∑ i' ∈ Finset.range (i + 1),
            (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
              CL l * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
          (operatorFieldApplicationGdiag_nonneg (E := E) i)
      _ = CLT i * W := by
        dsimp only [CLT]
        rw [← Finset.sum_mul, ← mul_assoc]
  have hL0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ CL i * W :=
    hCL g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound i hi x
  have hLG1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 4 i
        (deTurckLieConnectionDifferenceDerivativeLoweredG1 (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      2 * (CL i * W) + 2 * (CLT i * W) := by
    refine
      (riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
        (I := I) (M := M) g₀ 0 4 i
      (deTurckLieConnectionDifferenceDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)
      (deTurckLieConnectionDifferenceDerivativeLoweredPerturb (I := I) (M := M) g₀ T g₁ g_bg) x).trans ?_
    linarith [hL0, hLT]
  have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((iteratedCovGrad (I := I) g₀ 0 4 i
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (deTurckLieConnectionDifferenceDerivativeLoweredG1 (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
        ((iteratedCovGrad (I := I) g₀ 0 4 i
          (deTurckLieConnectionDifferenceDerivativeLoweredG1 (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) :=
    riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckLieConnectionDifferenceDerivativeLoweredG1 (I := I) (M := M) g₀ T g₁ g_bg) i x
  refine
    (riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative
      (I := I) (M := M) g₀ 0 4 i
    (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckLieConnectionDifferenceDerivativeLoweredG1 (I := I) (M := M) g₀ T g₁ g_bg))
    (deTurckLieConnectionDifferenceDerivativeLoweredG1 (I := I) (M := M) g₀ T g₁ g_bg) x).trans ?_
  rw [hperm]
  linarith [hLG1]

omit [SigmaCompactSpace M] in
private theorem pair_trace_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (j : ℕ), j < 2 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 6 2 j
              (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C j * antidiagonalTupleGridPartialSum
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 1) := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ := trace_grid_uniform (I := I) (M := M) 2 hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ := trace_grid_uniform (I := I) (M := M) 4 hδ₀
  refine ⟨fun j => operatorFieldApplicationGdiag (E := E) j * ∑ i' ∈ Finset.range (j + 1),
      C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1),
    fun j => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hC2_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg (hC4_nn l) (pair_nonneg _ _))), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ_nonneg hbound j _ x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (j + 1)
  rw [pair_trace_def (I := I) (M := M) g₀ g₁]
  refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ j 6 4 2
    (pureTrace (I := I) (M := M) g₀ g₁ 2)
    (pureTrace (I := I) (M := M) g₀ g₁ 4) x).trans ?_
  have hpure2 : ∀ q : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + q) x
          ((iteratedCovGrad (I := I) g₀ 4 2 q
            (pureTrace (I := I) (M := M) g₀ g₁ 2)).toSection x) ≤
        C2 q * antidiagonalTupleGridPartialSum b (q + 1) := by
    intro q
    have h := hC2 g₀ g₁ T htie hδ_le hδ_nonneg hbound (Equiv.refl _) q x
    rw [reindexedPureTrace, riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g₀ (2 + 2) 2
        (pureTrace (I := I) (M := M) g₀ g₁ 2) (Equiv.refl _) q x] at h
    simpa only [antidiagonalTupleGridPartialSum, b] using h
  have hpure4 : ∀ q : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + q) x
          ((iteratedCovGrad (I := I) g₀ 6 4 q
            (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
        C4 q * antidiagonalTupleGridPartialSum b (q + 1) := by
    intro q
    have h := hC4 g₀ g₁ T htie hδ_le hδ_nonneg hbound (Equiv.refl _) q x
    rw [reindexedPureTrace, riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g₀ (4 + 2) 4
        (pureTrace (I := I) (M := M) g₀ g₁ 4) (Equiv.refl _) q x] at h
    simpa only [antidiagonalTupleGridPartialSum, b] using h
  have hcell : ∀ i' ∈ Finset.range (j + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 4 2 i'
            (pureTrace (I := I) (M := M) g₀ g₁ 2)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 6 4 l
              (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
      (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 := hpure2 i'
    have hA2 : (∑ l ∈ Finset.range (j + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 6 4 l
            (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x)) ≤
        ∑ l ∈ Finset.range (j + 1 - i'), C4 l * antidiagonalTupleGridPartialSum b (l + 1) :=
      Finset.sum_le_sum fun l _ => hpure4 l
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 6 4 l
            (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 (4 + l) x _
    have hA1_rhs_nn : 0 ≤ C2 i' * antidiagonalTupleGridPartialSum b (i' + 1) :=
      mul_nonneg (hC2_nn i') (antidiagonalTupleGridPartialSum_nonneg b hb (i' + 1))
    refine (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn).trans ?_
    rw [Finset.mul_sum]
    rw [show (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1)) * W =
        ∑ l ∈ Finset.range (j + 1 - i'),
          (C2 i' * (C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1))) * W by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b (l + 1) ≤
        antidiagonalTuplePairCount (i' + 1) (l + 1) * antidiagonalTupleGridPartialSum b (j + 1) :=
      grid_mul_le b hb (i' + 1) (l + 1) (j + 1) (by omega)
    calc
      C2 i' * antidiagonalTupleGridPartialSum b (i' + 1) * (C4 l * antidiagonalTupleGridPartialSum b (l + 1)) =
          (C2 i' * C4 l) * (antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b (l + 1)) := by ring
      _ ≤ (C2 i' * C4 l) *
          (antidiagonalTuplePairCount (i' + 1) (l + 1) * antidiagonalTupleGridPartialSum b (j + 1)) := by
            exact mul_le_mul_of_nonneg_left hpair (mul_nonneg (hC2_nn i') (hC4_nn l))
      _ = (C2 i' * (C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1))) * W := by
            dsimp only [W]
            ring
  calc
    operatorFieldApplicationGdiag (E := E) j *
        ∑ i' ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
              ((iteratedCovGrad (I := I) g₀ 4 2 i'
                (pureTrace (I := I) (M := M) g₀ g₁ 2)).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
                ((iteratedCovGrad (I := I) g₀ 6 4 l
                  (pureTrace (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
      operatorFieldApplicationGdiag (E := E) j *
        ∑ i' ∈ Finset.range (j + 1),
          (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
            C4 l * antidiagonalTuplePairCount (i' + 1) (l + 1)) * W :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
        (operatorFieldApplicationGdiag_nonneg (E := E) j)
    _ = _ := by
      rw [← Finset.sum_mul, ← mul_assoc]

omit [SigmaCompactSpace M] in
theorem exists_deTurckLieConnectionDifferenceDerivativeKernel_gridBound_of_connectionDifference
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₀ g_bg : SmoothRiemannianMetric I M),
        (∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 1 2 j
                (connectionDifferenceSection (I := I) g_bg g₀)).toSection x) ≤ F j) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
          (_htie : ∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
          {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
          (_hbound : gFibreOpBound (I := I) (M := M) g₀
            (ccTensorBilinSymm (I := I) g₀ T) δ)
          (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
              ((iteratedCovGrad (I := I) g₀ 2 2 i
                (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 3),
              ∑ n ∈ Finset.range (k + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CPT, hCPT_nn, hCPT⟩ := pair_trace_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨CX, hCX_nn, hCX⟩ := sym_grid_of_conn (I := I) (M := M) hδ₀ F hF
  let fr : ℝ := Module.finrank ℝ E
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => operatorFieldApplicationGdiag (E := E) i * ∑ i' ∈ Finset.range (i + 1),
      CPT i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCPT_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l))) (pair_nonneg _ _))), ?_⟩
  intro g₀ g_bg hfix g₁ T htie δ hδ_le hδ_nonneg hbound i hi x
  let b : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
      ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)
  have hb : ∀ l, 0 ≤ b l := fun l =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  let W : ℝ := antidiagonalTupleGridPartialSum b (i + 3)
  have hXtower : ∀ l, l ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((iteratedCovGrad (I := I) g₀ 0 4 l
          (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) ≤
      CX l * antidiagonalTupleGridPartialSum b (l + 3) := by
    intro l hl
    exact hCX g₀ g_bg hfix g₁ T htie hδ_le hδ_nonneg hbound l (by omega) x
  have hWtower : ∀ l, l ≤ i →
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) ≤
      (fr * (fr * CX l)) * antidiagonalTupleGridPartialSum b (l + 3) := by
    intro l hl
    have hperm : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
        (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
        (slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)))
        (fun y d => by rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
    rw [hperm]
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((iteratedCovGrad (I := I) g₀ 2 6 l
          (slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 5 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 1
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 5
        (slotExtendIter (I := I) (M := M) g₀ 0 4 1
          (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)) l x
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
        ((iteratedCovGrad (I := I) g₀ 1 5 l
          (slotExtendIter (I := I) (M := M) g₀ 0 4 1
            (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) ≤
        fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((iteratedCovGrad (I := I) g₀ 0 4 l
            (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 0 4
        (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg) l x
    have h3 := hXtower l hl
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))).toSection x)
          ≤ fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (5 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 5 l
                (slotExtendIter (I := I) (M := M) g₀ 0 4 1
                  (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))).toSection x) := h1
      _ ≤ fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)).toSection x)) :=
        mul_le_mul_of_nonneg_left h2 hfr_nn
      _ ≤ fr * (fr * (CX l * antidiagonalTupleGridPartialSum b (l + 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hfr_nn) hfr_nn
      _ = (fr * (fr * CX l)) * antidiagonalTupleGridPartialSum b (l + 3) := by ring
  have hlift : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))))).toSection x) := by
    rw [deTurckLieConnectionDifferenceDerivativeCoefficient_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁ T htie]
    rw [iteratedCovGrad_smul]
    rw [show (((-1 : ℝ) • iteratedCovGrad (I := I) g₀ 2 2 i
        (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
            (slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))))).toSection x) =
        (-1 : ℝ) • ((iteratedCovGrad (I := I) g₀ 2 2 i
          (ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))))).toSection x) by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 2 (2 + i) x]
    ring
  rw [hlift]
  refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 2 6 2
    (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
      (slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg))) x).trans ?_
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
          ((iteratedCovGrad (I := I) g₀ 6 2 i'
            (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
            ((iteratedCovGrad (I := I) g₀ 2 6 l
              (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
                (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                  (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) ≤
      (CPT i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + i') x
        ((iteratedCovGrad (I := I) g₀ 6 2 i'
          (deTurckLieConnectionDifferenceDerivativePairTrace (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CPT i' * antidiagonalTupleGridPartialSum b (i' + 1) :=
      hCPT g₀ g₁ T htie hδ_le hδ_nonneg hbound i' (by omega) x
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          (fr * (fr * CX l)) * antidiagonalTupleGridPartialSum b (l + 3) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      exact hWtower l (by omega)
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((iteratedCovGrad (I := I) g₀ 2 6 l
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieConnectionDifferenceDerivativeSigma
              (slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (deTurckLieConnectionDifferenceDerivativeSym (I := I) (M := M) g₀ T g₁ g_bg)))).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _
    have hA1_rhs_nn : 0 ≤ CPT i' * antidiagonalTupleGridPartialSum b (i' + 1) :=
      mul_nonneg (hCPT_nn i') (antidiagonalTupleGridPartialSum_nonneg b hb (i' + 1))
    refine (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn).trans ?_
    rw [Finset.mul_sum]
    rw [show (CPT i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3)) * W =
        ∑ l ∈ Finset.range (i + 1 - i'),
          (CPT i' * ((fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3))) * W by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b (l + 3) ≤
        antidiagonalTuplePairCount (i' + 1) (l + 3) * antidiagonalTupleGridPartialSum b (i + 3) :=
      grid_mul_le b hb (i' + 1) (l + 3) (i + 3) (by omega)
    calc
      CPT i' * antidiagonalTupleGridPartialSum b (i' + 1) *
            ((fr * (fr * CX l)) * antidiagonalTupleGridPartialSum b (l + 3)) =
          (CPT i' * (fr * (fr * CX l))) *
            (antidiagonalTupleGridPartialSum b (i' + 1) * antidiagonalTupleGridPartialSum b (l + 3)) := by ring
      _ ≤ (CPT i' * (fr * (fr * CX l))) *
          (antidiagonalTuplePairCount (i' + 1) (l + 3) * antidiagonalTupleGridPartialSum b (i + 3)) := by
            exact mul_le_mul_of_nonneg_left hpair
              (mul_nonneg (hCPT_nn i')
                (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l))))
      _ = (CPT i' * ((fr * (fr * CX l)) * antidiagonalTuplePairCount (i' + 1) (l + 3))) * W := by
            dsimp only [W]
            ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  beta_reduce
  rfl

end DifferentialGeometry.Integral.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/DeTurckLie/Kernel/Uniform.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Grid/TameBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem h1_grid_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {r s : ℕ} (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
          (R A : ℝ), 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
          (∀ (i : ℕ), i < 2 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 3),
                lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  let K0 : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.PDE.RicciFlow.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let K3 : ℝ → ℝ := fun R ↦
    DifferentialGeometry.PDE.RicciFlow.h3TopGridC
      (E := E) (I := I) (M := M) gBase Λ R
  let L : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 3), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 2, C i * L R i
  let Q1 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 2, C i * T R i
  let B0 : ℝ → ℝ := fun R ↦ Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R ↦ Real.sqrt (Q1 R)
  have hK0 : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K0 R k := by
    intro R _ k
    simpa only [K0] using
      (DifferentialGeometry.PDE.RicciFlow.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hK3 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K3 R := by
    intro R _
    simpa only [K3, DifferentialGeometry.PDE.RicciFlow.h3TopGridC] using
      (DifferentialGeometry.PDE.RicciFlow.rank_two_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ 3 R)
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact le_rfl
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp only [ite_eq_right hk]
        exact le_rfl
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ ↦ Real.sqrt_nonneg _,
    fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R A hR hA hP2 htop hΦ
  have hgrid0 := DifferentialGeometry.PDE.RicciFlow.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP2
  have hgrid3 := DifferentialGeometry.PDE.RicciFlow.h3_top_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R A hR hA hP2 htop
  let Km : ℕ → ℝ := fun k ↦ if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, K3, Nat.reduceAdd] using hgrid3
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3, K0] using hgrid0 k hk2
  have hle := grid_h1_le (I := I) (M := M) g P Km C
    hgr hC Φ hΦ
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 3), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    calc
      _ = ∑ k ∈ Finset.range (i + 3),
          ((if k = 3 then 0 else K0 R k) +
            (if k = 3 then K3 R else 0) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = 3
        · simp only [Km, hk, ite_eq_left, zero_add]
        · simp only [Km, ite_eq_right hk, zero_mul, add_zero]
      _ = (∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k) +
          ∑ k ∈ Finset.range (i + 3),
            (if k = 3 then K3 R else 0) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (i + 3), if k = 3 then 0 else K0 R k) +
          (∑ k ∈ Finset.range (i + 3), if k = 3 then K3 R else 0) *
            A ^ 2 := by
        rw [Finset.sum_mul]
  have hQeq :
      (∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 3), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 2,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsplit i, mul_add, mul_assoc]
      _ = (∑ i ∈ Finset.range 2, C i * L R i) +
          ∑ i ∈ Finset.range 2, (C i * T R i) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = Q0 R + Q1 R * A ^ 2 := by
        simp only [Q0, Q1, Finset.sum_mul]
  rw [hQeq] at hle
  calc
    _ ≤ Q0 R + Q1 R * A ^ 2 := hle
    _ = (B0 R) ^ 2 + (B1 R * A) ^ 2 := by
      simp only [B0, B1, mul_pow, Real.sq_sqrt (hQ0 R hR),
        Real.sq_sqrt (hQ1 R hR)]
    _ ≤ (B0 R + B1 R * A) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q0 R))
        (mul_nonneg (Real.sqrt_nonneg (Q1 R)) hA)]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Grid/TameBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/DeTurckLie/ConnectionDifferenceDerivativeCoefficient.lean ======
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
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


theorem exists_uniform_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_bound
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
          ∀ R A : ℝ, 0 ≤ R → 0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A →
          (∑ i ∈ Finset.range 2,
            ‖iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M)
                g₀ g₁ gBase)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨F, hF, hfix⟩ := connFix_grid_uniform
    (I := I) (M := M) gBase hΛ
  obtain ⟨C, hC, hpt⟩ := exists_deTurckLieConnectionDifferenceDerivativeKernel_gridBound_of_connectionDifference
    (I := I) (M := M) hδ₀ F hF
  obtain ⟨B0, B1, hB0, hB1, hint⟩ := h1_grid_uniform
    (I := I) (M := M) hDim gBase hΛ0 C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP htop
  apply hint g₀ hEq hjet1 hjet2 P
    (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ gBase)
    R A hR hA hP htop
  intro i hi x
  simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
    hpt g₀ gBase (hfix g₀ hEq hjet1 hjet2 hjet3)
      g₁ P htie hδ_le hδ_nonneg hbound i hi x

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/DeTurckLie/ConnectionDifferenceDerivativeCoefficient.lean ======
