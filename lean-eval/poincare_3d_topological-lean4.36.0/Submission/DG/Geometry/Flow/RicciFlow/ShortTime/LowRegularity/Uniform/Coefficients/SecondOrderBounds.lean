-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Grid/SecondOrderBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/SecondOrderBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.JetBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TraceGrid
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion
import Submission.DG.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.TraceRadiusFreeBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Grid/SecondOrderBounds.lean ======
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

theorem h2_tame_uniform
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
          (∀ (i : ℕ), i < 3 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 2),
                lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 3,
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
    ∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i ↦
    ∑ k ∈ Finset.range (i + 2), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 3, C i * L R i
  let Q1 : ℝ → ℝ := fun R ↦
    ∑ i ∈ Finset.range 3, C i * T R i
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
  have hle := grid_h2_le (I := I) (M := M) g P Km C
    hgr hC Φ hΦ
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 2), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    calc
      _ = ∑ k ∈ Finset.range (i + 2),
          ((if k = 3 then 0 else K0 R k) +
            (if k = 3 then K3 R else 0) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = 3
        · simp only [Km, hk, ite_eq_left, zero_add]
        · simp only [Km, ite_eq_right hk, zero_mul, add_zero]
      _ = (∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k) +
          ∑ k ∈ Finset.range (i + 2),
            (if k = 3 then K3 R else 0) * A ^ 2 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k) +
          (∑ k ∈ Finset.range (i + 2), if k = 3 then K3 R else 0) *
            A ^ 2 := by
        rw [Finset.sum_mul]
  have hQeq :
      (∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 2), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsplit i, mul_add, mul_assoc]
      _ = (∑ i ∈ Finset.range 3, C i * L R i) +
          ∑ i ∈ Finset.range 3, (C i * T R i) * A ^ 2 := by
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

theorem h2_low_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {r s : ℕ} (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
          (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∀ (i : ℕ), i < 3 → ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
                ((iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
              C i * ∑ k ∈ Finset.range (i + 1),
                lowJetGrid (I := I) (M := M) g P k x) →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  let K : ℝ → ℕ → ℝ := fun R k ↦
    DifferentialGeometry.PDE.RicciFlow.h2GridC
      (E := E) (I := I) (M := M) gBase Λ R k
  let Q : ℝ → ℝ := fun R ↦ ∑ i ∈ Finset.range 3,
    C i * ∑ k ∈ Finset.range (i + 1), K R k
  let B : ℝ → ℝ := fun R ↦ Real.sqrt (Q R)
  have hK : ∀ R : ℝ, 0 ≤ R → ∀ k, 0 ≤ K R k := by
    intro R _ k
    simpa only [K] using
      (DifferentialGeometry.PDE.RicciFlow.h2_grid_nonneg
        (E := E) (I := I) (M := M) gBase Λ R k)
  have hQ : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ ↦ hK R hR k)
  refine ⟨B, fun R _ ↦ Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet1 hjet2 P Φ R hR hP hΦ
  have hgrid := DifferentialGeometry.PDE.RicciFlow.h2_grid_uniform
    (E := E) (I := I) (M := M) hDim gBase hΛ
    g hEq hjet1 hjet2 P R hR hP
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K R k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    simpa only [K] using hgrid k hk
  have hle := grid_h2_low (I := I) (M := M) g P (K R) C
    hgr hC Φ hΦ
  change _ ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by
    simp only [B, Real.sq_sqrt (hQ R hR)]]
  exact hle

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Grid/SecondOrderBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/SecondOrderBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem trace_h2_uniform
    (p : ℕ) (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
          ∀ (σ : Equiv.Perm (Fin (p + 2))) (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ (p + 2) p i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := trace_grid_uniform (I := I) (M := M) p hδ₀
  obtain ⟨B, hB_nn, hB⟩ := h2_low_uniform
    (I := I) (M := M) hDim gBase hΛ (r := p + 2) (s := p) C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound σ R hR hP
  refine hB g₀ hEq hjet1 hjet2 P
    (reindexedPureTrace (I := I) (M := M) g₀ g₁ p σ) R hR hP ?_
  intro i hi x
  simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
    hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound σ i x

theorem trace2_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
          ∀ (σ : Equiv.Perm (Fin 4)) (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 4 2 i
              (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 σ)‖ ^ 2) ≤
            (B R) ^ 2 := by
  simpa only [Nat.reduceAdd] using
    trace_h2_uniform (I := I) (M := M) 2 hDim gBase hΛ hδ₀

theorem sharp_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
          ∀ (R : ℝ), 0 ≤ R →
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g₀ 1 1 i
              (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2) ≤
            (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := sharpFlat_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨B, hB_nn, hB⟩ := h2_low_uniform
    (I := I) (M := M) hDim gBase hΛ (r := 1) (s := 1) C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  refine hB g₀ hEq hjet1 hjet2 P (sharpFlatEndoCc (I := I) g₀ g₁)
    R hR hP ?_
  intro i hi x
  have hraw :
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 1 i
            (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
        C i * lowJetGrid (I := I) (M := M) g₀ P i x := by
    simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
      hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x
  have hgrid_nn : ∀ k : ℕ,
      0 ≤ lowJetGrid (I := I) (M := M) g₀ P k x := by
    intro k
    unfold lowJetGrid
    exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun e _ =>
      Finset.prod_nonneg fun m _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀
          0 (2 + e m) x _
  have himem : i ∈ Finset.range (i + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self i)
  have hsingle : lowJetGrid (I := I) (M := M) g₀ P i x ≤
      ∑ k ∈ Finset.range (i + 1),
        lowJetGrid (I := I) (M := M) g₀ P k x :=
    Finset.single_le_sum (fun k _ => hgrid_nn k) himem
  exact hraw.trans (mul_le_mul_of_nonneg_left hsingle (hC i))

theorem connLow_tame_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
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
            ‖iteratedCovGrad (I := I) g₀ 0 3 i
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ := connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  obtain ⟨B0, B1, hB0, hB1, hB⟩ := h2_tame_uniform
    (I := I) (M := M) hDim gBase hΛ (r := 0) (s := 3) C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ P htie δ hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  have hsingle : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact (Finset.single_le_sum
      (f := fun j : ℕ => ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem).trans hP3
  have htop : ‖iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A := by
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g₀ 0 2 3 P)]
  refine hB g₀ hEq hjet1 hjet2 P (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)
    R A hR hA hP2 htop ?_
  intro i hi x
  rw [metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x]
  simpa only [lowJetGrid, Combinatorics.antidiagonalTupleGrid] using
    hpt g₀ g₁ P htie hδ_le hδ_nonneg hbound i x

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Coefficients/SecondOrderBounds.lean ======
