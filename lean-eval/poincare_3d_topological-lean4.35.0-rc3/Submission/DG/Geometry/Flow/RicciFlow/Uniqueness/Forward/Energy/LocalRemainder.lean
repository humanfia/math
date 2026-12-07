-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor0S/ReloweringDivergence.lean, DifferentialGeometry/Geometry/Curvature/Bounds/ReloweringFlux.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/ReloweringFlux.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/ReloweringDivergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/LocalRemainder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Algebra.TensorDecomposition
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Relowering
import Submission.DG.Geometry.Curvature.Bounds.MixedMetricDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Remainder
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.SmoothSolutions

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor0S/ReloweringDivergence.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.TensorMetric (reLower reLowerPair)
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem covariant_divergence_relowering_defect
    (g₁ g₂ : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1)) :
    covDiv0SField (I := I) g₁
        (reLower (I := I) g₂ g₁ (metricNabla0S (I := I) g₁ T) -
          metricNabla0S (I := I) g₁ T) =
      (reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ T) -
        roughLap0SField (I := I) g₁ T) +
      metricTraceFirstTwoField (I := I) g₁
        (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ T)
          (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) := by
  have hmetric : metricNabla0S (I := I) g₁ (metricTensorField (I := I) g₂) =
      lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂) := by
    rw [lapDiffFlux, metricNabla0S_self, sub_zero]
  rw [covDiv0SField_sub, covDiv0SField, nabla_reLower, metricTraceFirstTwoField_add,
    trace_reLower, hmetric]
  change (reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ T) +
    metricTraceFirstTwoField (I := I) g₁
      (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ T)
        (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂)))) -
      roughLap0SField (I := I) g₁ T = _
  abel

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor0S/ReloweringDivergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bounds/ReloweringFlux.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.TensorMetric (reLower metricDiffSq metricDiffSq_def reLowerDefSq_le)
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem norm_sq_cross_curvature_relowering_flux_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    {C : ℝ} (hC : 1 ≤ C)
    (heq : ∀ v : TangentSpace I x,
      C⁻¹ * g₁.inner x v v ≤ g₂.inner x v v ∧ g₂.inner x v v ≤ C * g₁.inner x v v) :
    normSq0S (I := I) g₁ x 5
        (reLower (I := I) g₂ g₁
          (metricNabla0S (I := I) g₁
            (CovariantDerivative.rm04Section (I := I) g₁ (metricCov (I := I) g₂)
              (metricCov_smooth (I := I) g₂))) x -
          metricNabla0S (I := I) g₁
            (CovariantDerivative.rm04Section (I := I) g₁ (metricCov (I := I) g₂)
              (metricCov_smooth (I := I) g₂)) x) ≤
      (4 * (Module.finrank ℝ E : ℝ) ^ 15 * C ^ 7 *
          normSq0S (I := I) g₂ x 5
            (metricNabla0S (I := I) g₂
              (CovariantDerivative.rm04Section (I := I) g₂ (metricCov (I := I) g₂)
                (metricCov_smooth (I := I) g₂)) x) +
        (16 * (Module.finrank ℝ E : ℝ) ^ 18 * C ^ 8 +
          32 * (Module.finrank ℝ E : ℝ) ^ 19 * C ^ 6) *
            connectionDifferenceSq (I := I) g₁ g₂ x *
              normSq0S (I := I) g₂ x 4 (metricRm04At (I := I) g₂ x)) *
        metricDiffSq (I := I) g₁ g₂ x := by
  have hh : 0 ≤ metricDiffSq (I := I) g₁ g₂ x := by
    rw [metricDiffSq_def]
    exact normSq0S_nonneg (I := I) g₁ x 2 _
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 7 := by positivity
  have hdef := reLowerDefSq_le (I := I) (s := 4) g₁ g₂
    (metricNabla0S (I := I) g₁
      (CovariantDerivative.rm04Section (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂))) x
  have hderiv := norm_sq_covariant_derivative_cross_curvature_le (I := I) g₁ g₂ x hC heq
  refine hdef.trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hderiv hh) hn
  convert h using 1
  ring

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bounds/ReloweringFlux.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/ReloweringFlux.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffSq metricDiffSq_def reLower)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

section NormedBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

def forwardUniquenessReloweringFlux
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5 :=
  reLower (I := I) (g₂ t) (g₁ t)
    (metricNabla0S (I := I) (g₁ t)
      (CovariantDerivative.rm04Section (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t)))) -
  metricNabla0S (I := I) (g₁ t)
    (CovariantDerivative.rm04Section (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
      (metricCov_smooth (I := I) (g₂ t)))

end NormedBase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem forward_uniqueness_relowering_flux_norm_sq_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    {C BH B₀ B₁ : ℝ} (hC : 1 ≤ C)
    (hEquiv : ∀ v : TangentSpace I x,
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v)
    (hBH : metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hB₀ : normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ B₀)
    (hB₁ : normSq0S (I := I) (g₂ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁) :
    normSq0S (I := I) (g₁ t) x 5 (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t x) ≤
      (4 * (Module.finrank ℝ E : ℝ) ^ 15 * C ^ 7 * B₁ +
        (16 * (Module.finrank ℝ E : ℝ) ^ 18 * C ^ 8 +
          32 * (Module.finrank ℝ E : ℝ) ^ 19 * C ^ 6) * B₀ * BH) *
        forwardUniqueDensity (I := I) g₁ g₂ t x := by
  let k₁ : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 15 * C ^ 7
  let k₂ : ℝ := 16 * (Module.finrank ℝ E : ℝ) ^ 18 * C ^ 8 +
    32 * (Module.finrank ℝ E : ℝ) ^ 19 * C ^ 6
  let h := metricDiffSq (I := I) (g₁ t) (g₂ t) x
  let a := connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x
  let r := normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x)
  let q := normSq0S (I := I) (g₂ t) x 5
    (metricNabla0S (I := I) (g₂ t)
      (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t))) x)
  let d := forwardUniqueDensity (I := I) g₁ g₂ t x
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hk₁ : 0 ≤ k₁ := by dsimp [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp [k₂]; positivity
  have hh : 0 ≤ h := by
    dsimp [h]
    rw [metricDiffSq_def]
    exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [connectionDifferenceSq_def]
    exact normSq0S_nonneg (I := I) (g₁ t) x 3 _
  have hB₀0 : 0 ≤ B₀ := (normSq0S_nonneg (I := I) (g₂ t) x 4 _).trans hB₀
  have hB₁0 : 0 ≤ B₁ := (normSq0S_nonneg (I := I) (g₂ t) x 5 _).trans hB₁
  have hBH0 : 0 ≤ BH := hh.trans hBH
  have hhd : h ≤ d := metricDiffSq_le_dens (I := I) g₁ g₂ t x
  have had : a ≤ d := connectionDifferenceSq_le_dens (I := I) g₁ g₂ t x
  have hqh : q * h ≤ B₁ * d := mul_le_mul hB₁ hhd hh hB₁0
  have hrh : r * h ≤ B₀ * BH := mul_le_mul hB₀ hBH hh hB₀0
  have harh : a * (r * h) ≤ (B₀ * BH) * d := by
    calc a * (r * h) ≤ a * (B₀ * BH) := mul_le_mul_of_nonneg_left hrh ha
      _ ≤ d * (B₀ * BH) := mul_le_mul_of_nonneg_right had (mul_nonneg hB₀0 hBH0)
      _ = (B₀ * BH) * d := mul_comm _ _
  have hflux := norm_sq_cross_curvature_relowering_flux_le (I := I) (g₁ t) (g₂ t) x hC hEquiv
  change normSq0S (I := I) (g₁ t) x 5
      (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t x) ≤
    (k₁ * q + k₂ * a * r) * h at hflux
  refine hflux.trans ?_
  change (k₁ * q + k₂ * a * r) * h ≤ (k₁ * B₁ + k₂ * B₀ * BH) * d
  calc (k₁ * q + k₂ * a * r) * h = k₁ * (q * h) + k₂ * (a * (r * h)) := by ring
    _ ≤ k₁ * (B₁ * d) + k₂ * ((B₀ * BH) * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hqh hk₁) (mul_le_mul_of_nonneg_left harh hk₂)
    _ = (k₁ * B₁ + k₂ * B₀ * BH) * d := by ring

theorem forward_uniqueness_corrected_flux_norm_sq_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    {C BH B₀ B₁ B₂ BP Background : ℝ} (hC : 1 ≤ C)
    (hEquiv : ∀ v : TangentSpace I x,
      C⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ C * (g₁ t).inner x v v)
    (hBH : metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hB₀ : normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ B₀)
    (hB₁ : normSq0S (I := I) (g₂ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t) (metricCov (I := I) (g₂ t))
          (metricCov_smooth (I := I) (g₂ t))) x) ≤ B₁)
    (hB₂ : normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ B₂)
    (hBP : normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t) (metricCov (I := I) (g₂ t))
        (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBackground : normSq0S (I := I) (g₁ t) x 2
      (metricTensorField (I := I) (g₂ t) x) ≤ Background) :
    let n : ℝ := Module.finrank ℝ E
    let C_U := 32 * n ^ 5 * B₂ + 8 * n ^ 10 * (BP * Background)
    let C_V := 4 * n ^ 15 * C ^ 7 * B₁ +
      (16 * n ^ 18 * C ^ 8 + 32 * n ^ 19 * C ^ 6) * B₀ * BH
    normSq0S (I := I) (g₁ t) x 5
        ((forwardUniquenessUflux (I := I) g₁ g₂ t -
          forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) x) ≤
      (2 * C_U + 2 * C_V) * forwardUniqueDensity (I := I) g₁ g₂ t x := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let C_U := 32 * n ^ 5 * B₂ + 8 * n ^ 10 * (BP * Background)
  let C_V := 4 * n ^ 15 * C ^ 7 * B₁ +
    (16 * n ^ 18 * C ^ 8 + 32 * n ^ 19 * C ^ 6) * B₀ * BH
  let d := forwardUniqueDensity (I := I) g₁ g₂ t x
  have hB₂0 : 0 ≤ B₂ := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans hB₂
  have hBP0 : 0 ≤ BP := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans hBP
  have hBackground0 : 0 ≤ Background :=
    (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans hBackground
  have hBP' : normSq0S (I := I) (g₁ t) x 4
      ((forwardUniquenessTf (I := I) g₁ t - forwardUniquenessSfield (I := I) g₁ g₂ t) x) ≤ BP := by
    rw [forwardUniquenessP_eq]
    exact hBP
  have hU : normSq0S (I := I) (g₁ t) x 5 (forwardUniquenessUflux (I := I) g₁ g₂ t x) ≤
      C_U * d :=
    fluxSlabLe (I := I) g₁ g₂ (forwardUniquenessTf (I := I) g₂)
      (fun z => forwardUniquenessTf (I := I) g₁ z - forwardUniquenessSfield (I := I) g₁ g₂ z)
      t x hB₂0 hBP0 hBackground0 hB₂ hBP' hBackground
  have hV : normSq0S (I := I) (g₁ t) x 5
      (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t x) ≤ C_V * d :=
    forward_uniqueness_relowering_flux_norm_sq_le (I := I) g₁ g₂ t x hC hEquiv hBH hB₀ hB₁
  have hsub := normSq0S_sub_le (I := I) (g₁ t) x 5
    (forwardUniquenessUflux (I := I) g₁ g₂ t x)
    (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t x)
  change normSq0S (I := I) (g₁ t) x 5
    (forwardUniquenessUflux (I := I) g₁ g₂ t x -
      forwardUniquenessReloweringFlux (I := I) g₁ g₂ t x) ≤ (2 * C_U + 2 * C_V) * d
  calc _ ≤ 2 * normSq0S (I := I) (g₁ t) x 5 (forwardUniquenessUflux (I := I) g₁ g₂ t x) +
      2 * normSq0S (I := I) (g₁ t) x 5 (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t x) := hsub
    _ ≤ 2 * (C_U * d) + 2 * (C_V * d) := by linarith
    _ = (2 * C_U + 2 * C_V) * d := by ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/ReloweringFlux.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/ReloweringDivergence.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (reLower reLowerPair)

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable {Idx : Type*} [Fintype Idx]

theorem sdecRem_eq_sub_divergence
    (g₁ g₂ : SmoothRiemannianMetric I M) {x : M}
    (P : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4)
    (b : Module.Basis Idx ℝ (TangentSpace I x))
    (R₀ : Idx → Idx → Idx → Idx → ℝ)
    (Rm2dot : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace I x) :
    sdecRem (I := I) g₁ g₂ P b R₀ Rm2dot =
      lowOfComp (I := I) g₁ b R₀ + gapDot (I := I) g₁ g₂ Rm2dot -
        covDiv0SField (I := I) g₁
          (reLower (I := I) g₂ g₁ (metricNabla0S (I := I) g₁ P) -
            metricNabla0S (I := I) g₁ P) x := by
  have h := congrArg (fun F => F x)
    (covariant_divergence_relowering_defect (I := I) g₁ g₂ P)
  change covDiv0SField (I := I) g₁
      (reLower (I := I) g₂ g₁ (metricNabla0S (I := I) g₁ P) -
        metricNabla0S (I := I) g₁ P) x =
    (reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ P) -
      roughLap0SField (I := I) g₁ P) x +
    metricTraceFirstTwoField (I := I) g₁
      (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ P)
        (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) x at h
  rw [sdecRem, h]
  abel

theorem covDiv_sdecFlux_add_sdecRem_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) {x : M}
    (Tf₂ P : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4)
    (b : Module.Basis Idx ℝ (TangentSpace I x))
    (R₀ : Idx → Idx → Idx → Idx → ℝ)
    (Rm2dot : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace I x) :
    covDiv0SField (I := I) g₁ (sdecFlux (I := I) g₁ g₂ Tf₂ P) x +
        sdecRem (I := I) g₁ g₂ P b R₀ Rm2dot =
      covDiv0SField (I := I) g₁
        (sdecFlux (I := I) g₁ g₂ Tf₂ P -
          (reLower (I := I) g₂ g₁ (metricNabla0S (I := I) g₁ P) -
            metricNabla0S (I := I) g₁ P)) x +
        lowOfComp (I := I) g₁ b R₀ + gapDot (I := I) g₁ g₂ Rm2dot := by
  simp only [sdecRem_eq_sub_divergence, covDiv0SField_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  abel

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/ReloweringDivergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/LocalRemainder.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.TensorMetric
  (metricDiffAt metricDiffSq metricDiffSq_def reLower reLowerDefSq_le reLowerPair
    reLowerPairSq_le traceNormSq_le)

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem quadratic_difference_low (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (t : Real) (x : M) :
    lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x)
        (fun i j k l =>
          (forwardUniquenessBRm (I := I) g₁ t x i j k l - forwardUniquenessBRm (I := I) g₂ t x i j k l) -
              (forwardUniquenessBRm (I := I) g₁ t x i j l k - forwardUniquenessBRm (I := I) g₂ t x i j l k) +
            (forwardUniquenessBRm (I := I) g₁ t x i k j l - forwardUniquenessBRm (I := I) g₂ t x i k j l) -
              (forwardUniquenessBRm (I := I) g₁ t x i l j k - forwardUniquenessBRm (I := I) g₂ t x i l j k)) =
      curvatureQuadraticCombination (I := I) (g₁ t) (forwardUniquenessTf (I := I) g₁ t) x -
        curvatureQuadraticCombination (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x := by
  rw [← forwardUniquenessB_low (I := I) g₁ g₁ t x, ← forwardUniquenessB_low (I := I) g₁ g₂ t x]
  apply lowOfComp_ext (I := I)
  intro i j k l
  change
    Tensor0SSpace.eval (lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x) _)
        (vec4 (I := I) (coordBasisAt (I := I) x i) (coordBasisAt (I := I) x j)
          (coordBasisAt (I := I) x k) (coordBasisAt (I := I) x l)) -
      Tensor0SSpace.eval (lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x) _)
        (vec4 (I := I) (coordBasisAt (I := I) x i) (coordBasisAt (I := I) x j)
          (coordBasisAt (I := I) x k) (coordBasisAt (I := I) x l)) = _
  rw [lowOfComp_eval, lowOfComp_eval]
  ring

private theorem drift_difference_low (g₁ g₂ : Real → SmoothRiemannianMetric I M)
    (t : Real) (x : M) :
    lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x)
        (fun i j k l =>
          riemann04RicciDriftInFrame (forwardUniquenessRicUp (I := I) g₁) (forwardUniquenessRm04 (I := I) g₁)
              t x i j k l -
            riemann04RicciDriftInFrame (forwardUniquenessRicUp (I := I) g₂) (forwardUniquenessRm04 (I := I) g₂)
              t x i j k l) =
      ricciDrift04 (I := I) (g₁ t) x - ricciDrift04 (I := I) (g₂ t) x := by
  rw [← forwardUniquenessDrift_low (I := I) g₁ g₁ t x, ← forwardUniquenessDrift_low (I := I) g₁ g₂ t x]
  apply lowOfComp_ext (I := I)
  intro i j k l
  change
    Tensor0SSpace.eval (lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x) _)
        (vec4 (I := I) (coordBasisAt (I := I) x i) (coordBasisAt (I := I) x j)
          (coordBasisAt (I := I) x k) (coordBasisAt (I := I) x l)) -
      Tensor0SSpace.eval (lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x) _)
        (vec4 (I := I) (coordBasisAt (I := I) x i) (coordBasisAt (I := I) x j)
          (coordBasisAt (I := I) x k) (coordBasisAt (I := I) x l)) = _
  rw [lowOfComp_eval, lowOfComp_eval]

private theorem lower_riemann_cross
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    lowerTri (I := I) (metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₂) x) =
      CovariantDerivative.riemannCurvature04At (I := I) g₁
        (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  calc
    lowerTri (I := I) (metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₂) x)
        (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) =
      metricTensorField (I := I) g₁ x
        (fun a : Fin 2 =>
          if a = 0 then
            riemannOp (metricCov (I := I) g₂) x (v 0) (v 1) (v 2)
          else v 3) :=
      lowerTri_apply (I := I) (metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₂) x)
        (vec4 (I := I) (v 0) (v 1) (v 2) (v 3))
    _ = g₁.inner x (riemannOp (metricCov (I := I) g₂) x (v 0) (v 1) (v 2))
        (v 3) := by
      rw [metricTensorField_apply]
      simp
    _ = CovariantDerivative.riemannCurvature04At (I := I) g₁
        (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x
          (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) :=
      (rm04mix_inner (I := I) g₁ g₂ x (v 0) (v 1) (v 2) (v 3)).symm

private lemma sq_le_sq_of_nonneg {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 :=
  pow_le_pow_left₀ hx hxy 2

private lemma remainder_kq_factor
    (n BP BR1 BR2 Λ BH d : Real) :
    16 * (4 * n ^ 14 * ((2 + 2 * n ^ 6 * BP) * d) * (BR1 + BR2) +
        2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) *
          d * BR2 ^ 2) =
      (16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
        2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) *
          BR2 ^ 2)) * d := by
  ring

private lemma remainder_kd_factor (n BR1 BRic d : Real) :
    32 * n ^ 6 * ((n ^ 4 * d) * BR1 + BRic * d) =
      (32 * n ^ 6 * (n ^ 4 * BR1 + BRic)) * d := by
  ring

private lemma remainder_kr0_factor (n B5 Λ B6 KQ KD d : Real) :
    4 * (50 * n ^ 12 * d * B5 + 2 * n ^ 10 * Λ ^ 2 * d * B6) +
        16 * (KQ * d) + 2 * (KD * d) =
      (200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 +
        16 * KQ + 2 * KD) * d := by
  ring

private lemma remainder_rg_factor (n BP d : Real) :
    n ^ 6 * ((n ^ 4 * d) * BP) = n ^ 10 * BP * d := by
  ring

private lemma remainder_kg_factor (n BP Ce BSpeed d : Real) :
    2 * (4 * (n ^ 10 * BP * d)) +
        2 * (Ce ^ 6 * n ^ 6 * BSpeed * d) =
      (8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed) * d := by
  ring

private lemma remainder_kl_factor (n BP d : Real) :
    n ^ 6 * ((n ^ 6 * BP) * d) = n ^ 12 * BP * d := by
  ring

private lemma remainder_pair_factor (n BP Background d : Real) :
    n ^ 8 * (BP * (4 * n ^ 3 * Background * d)) =
      4 * n ^ 11 * BP * Background * d := by
  ring

private lemma remainder_trace_factor (n BP Background d : Real) :
    n ^ 6 * (4 * n ^ 11 * BP * Background * d) =
      4 * n ^ 17 * BP * Background * d := by
  ring

theorem forward_uniqueness_algebraic_remainder_norm_sq_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    {Λ Ce BH BR1 BR2 BP BRic21 B5 B6 BR2g2 BRic2g2 B6g2 : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v : TangentSpace I x, (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hCe : 1 ≤ Ce)
    (hEquiv : ∀ v : TangentSpace I x,
      Ce⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ Ce * (g₁ t).inner x v v)
    (hBH : metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hBR1 : normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ BR1)
    (hBR2 : normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2)
    (hBP : normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t)
        (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBRic21 : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic21)
    (hB5 : normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ B5)
    (hB6 : normSq0S (I := I) (g₁ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6)
    (hBR2g2 : normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2g2)
    (hBRic2g2 : normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic2g2)
    (hB6g2 : normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6g2) :
    let n : Real := Module.finrank Real E
    let KQ : Real :=
      16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
          2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * BR2 ^ 2)
    let KD : Real := 32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)
    let KR0 : Real :=
      200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 + 16 * KQ + 2 * KD
    let BSpeed : Real :=
      8 * n ^ 6 * B6g2 + 512 * n ^ 14 * BR2g2 ^ 2 +
          72 * n ^ 6 * (BRic2g2 * BR2g2)
    let KG : Real := 8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed
    normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessRem (I := I) g₁ g₂ t x +
        covDiv0SField (I := I) (g₁ t) (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) x) ≤
      (2 * KR0 + 2 * KG) * forwardUniqueDensity (I := I) g₁ g₂ t x := by
  have hBH0 : 0 ≤ BH := by
    rw [metricDiffSq_def] at hBH
    exact (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans hBH
  have hBR10 : 0 ≤ BR1 := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans hBR1
  have hBR20 : 0 ≤ BR2 := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans hBR2
  have hBP0 : 0 ≤ BP := (normSq0S_nonneg (I := I) (g₁ t) x 4 _).trans hBP
  have hBRic210 : 0 ≤ BRic21 := (normSq0S_nonneg (I := I) (g₁ t) x 2 _).trans hBRic21
  have hB50 : 0 ≤ B5 := (normSq0S_nonneg (I := I) (g₁ t) x 5 _).trans hB5
  have hB60 : 0 ≤ B6 := (normSq0S_nonneg (I := I) (g₁ t) x 6 _).trans hB6
  have hBR2g20 : 0 ≤ BR2g2 := (normSq0S_nonneg (I := I) (g₂ t) x 4 _).trans hBR2g2
  have hBRic2g20 : 0 ≤ BRic2g2 := (normSq0S_nonneg (I := I) (g₂ t) x 2 _).trans hBRic2g2
  have hB6g20 : 0 ≤ B6g2 := (normSq0S_nonneg (I := I) (g₂ t) x 6 _).trans hB6g2
  let n : Real := Module.finrank Real E
  let KQ : Real :=
    16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
      2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * BR2 ^ 2)
  let KD : Real := 32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)
  let KR0 : Real :=
    200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 + 16 * KQ + 2 * KD
  let BSpeed : Real :=
    8 * n ^ 6 * B6g2 + 512 * n ^ 14 * BR2g2 ^ 2 +
      72 * n ^ 6 * (BRic2g2 * BR2g2)
  let KG : Real := 8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed
  let d : Real := forwardUniqueDensity (I := I) g₁ g₂ t x
  let P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    forwardUniquenessTf (I := I) g₁ t - forwardUniquenessSfield (I := I) g₁ g₂ t
  let R0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x)
      (rmDotRem (I := I) (g₁ t) (g₂ t) (forwardUniquenessTf (I := I) g₂ t)
        (forwardUniquenessRm04 (I := I) g₁) (forwardUniquenessRm04 (I := I) g₂)
        (forwardUniquenessBRm (I := I) g₁) (forwardUniquenessBRm (I := I) g₂)
        (forwardUniquenessRicUp (I := I) g₁) (forwardUniquenessRicUp (I := I) g₂)
        (fun m z => coordBasisAt (I := I) z m) t x)
  let V₂ :
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
        TangentSpace I x :=
    uhlRm2Vec (I := I) g₂ (coordBasisAt (I := I))
      (forwardUniquenessRm04 (I := I) g₂) (forwardUniquenessLapRm (I := I) g₂) (forwardUniquenessBRm (I := I) g₂)
      (forwardUniquenessRicUp (I := I) g₂) t x
  let G : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    gapDot (I := I) (g₁ t) (g₂ t) V₂
  have hR0 : normSq0S (I := I) (g₁ t) x 4 R0 ≤ KR0 * d := by
    have hn : 0 ≤ n := by
      dsimp only [n]
      positivity
    have hd : 0 ≤ d := by
      simpa only [d] using density_nonneg (I := I) g₁ g₂ t x
    have hmetric :
        metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ d := by
      simpa only [d] using metricDiffSq_le_dens (I := I) g₁ g₂ t x
    have hconn :
        connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤ d := by
      simpa only [d] using connectionDifferenceSq_le_dens (I := I) g₁ g₂ t x
    have hrm :
        rmDiffSq (I := I) (g₁ t) (g₂ t) x ≤ d := by
      simpa only [d] using rmDiffSq_le_dens (I := I) g₁ g₂ t x
    have hTf1 :
        normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₁ t x) ≤ BR1 := by
      simpa only [forwardUniquenessTf_apply, metricRm04At] using hBR1
    have hTf2 :
        normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ≤ BR2 := by
      simpa only [forwardUniquenessTf_apply, metricRm04At] using hBR2
    have hown0 := ownRmDiffSq_le (I := I) (g₁ t) (g₂ t) x (hBP)
    have hown :
        normSq0S (I := I) (g₁ t) x 4
            (forwardUniquenessTf (I := I) g₁ t x - forwardUniquenessTf (I := I) g₂ t x) ≤
          (2 + 2 * n ^ 6 * BP) * d := by
      calc
        normSq0S (I := I) (g₁ t) x 4
            (forwardUniquenessTf (I := I) g₁ t x - forwardUniquenessTf (I := I) g₂ t x) ≤
            2 * rmDiffSq (I := I) (g₁ t) (g₂ t) x +
              2 * n ^ 6 * BP * metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
          simpa only [forwardUniquenessTf_apply, metricRm04At, n] using hown0
        _ ≤ 2 * d + 2 * n ^ 6 * BP * d := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hrm (by norm_num))
            (mul_le_mul_of_nonneg_left hmetric
              (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hn 6)) hBP0))
        _ = (2 + 2 * n ^ 6 * BP) * d := by rw [add_mul]
    have hsum :
        normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₁ t x) +
            normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ≤
          BR1 + BR2 :=
      add_le_add hTf1 hTf2
    have hTf20 :
        0 ≤ normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) :=
      normSq0S_nonneg (I := I) (g₁ t) x 4 _
    have hTf10 :
        0 ≤ normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₁ t x) :=
      normSq0S_nonneg (I := I) (g₁ t) x 4 _
    have hTf2sq :
        normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ^ 2 ≤ BR2 ^ 2 := by
      exact sq_le_sq_of_nonneg hTf20 hTf2
    have hQ0 := curvatureQuadraticCombination_difference_norm_sq_le (I := I) (g₁ t) (g₂ t)
      (forwardUniquenessTf (I := I) g₁ t) (forwardUniquenessTf (I := I) g₂ t) x hΛ0
      (hΛ) (hBH)
    have hQ :
        normSq0S (I := I) (g₁ t) x 4
            (lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x)
              (fun i j k l =>
                (forwardUniquenessBRm (I := I) g₁ t x i j k l - forwardUniquenessBRm (I := I) g₂ t x i j k l) -
                    (forwardUniquenessBRm (I := I) g₁ t x i j l k -
                      forwardUniquenessBRm (I := I) g₂ t x i j l k) +
                  (forwardUniquenessBRm (I := I) g₁ t x i k j l -
                    forwardUniquenessBRm (I := I) g₂ t x i k j l) -
                    (forwardUniquenessBRm (I := I) g₁ t x i l j k -
                      forwardUniquenessBRm (I := I) g₂ t x i l j k))) ≤
          KQ * d := by
      rw [quadratic_difference_low (I := I) g₁ g₂ t x]
      let ND := normSq0S (I := I) (g₁ t) x 4
        (forwardUniquenessTf (I := I) g₁ t x - forwardUniquenessTf (I := I) g₂ t x)
      let N1 := normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₁ t x)
      let N2 := normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessTf (I := I) g₂ t x)
      let HM := metricDiffSq (I := I) (g₁ t) (g₂ t) x
      have hQ0' :
          normSq0S (I := I) (g₁ t) x 4
              (curvatureQuadraticCombination (I := I) (g₁ t) (forwardUniquenessTf (I := I) g₁ t) x -
                curvatureQuadraticCombination (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x) ≤
            16 * (4 * n ^ 14 * ND * (N1 + N2) +
              2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) *
                HM * N2 ^ 2) := by
        simpa only [ND, N1, N2, HM, n] using hQ0
      have hND : ND ≤ (2 + 2 * n ^ 6 * BP) * d := by
        simpa only [ND] using hown
      have hNsum : N1 + N2 ≤ BR1 + BR2 := by
        simpa only [N1, N2] using hsum
      have hNsum0 : 0 ≤ N1 + N2 := by
        simpa only [N1, N2] using add_nonneg hTf10 hTf20
      have hCD0 : 0 ≤ (2 + 2 * n ^ 6 * BP) * d := by
        exact mul_nonneg (by positivity) hd
      have hprod1 :
          ND * (N1 + N2) ≤ ((2 + 2 * n ^ 6 * BP) * d) * (BR1 + BR2) :=
        mul_le_mul hND hNsum hNsum0 hCD0
      have hterm1 :
          4 * n ^ 14 * ND * (N1 + N2) ≤
            4 * n ^ 14 * ((2 + 2 * n ^ 6 * BP) * d) * (BR1 + BR2) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hprod1 (mul_nonneg (by norm_num) (pow_nonneg hn 14))
      have hN2sq : N2 ^ 2 ≤ BR2 ^ 2 := by
        simpa only [N2] using hTf2sq
      have hHM : HM ≤ d := by
        simpa only [HM] using hmetric
      have hprod2 : HM * N2 ^ 2 ≤ d * BR2 ^ 2 :=
        mul_le_mul hHM hN2sq (sq_nonneg _) hd
      have hcoef2 :
          0 ≤ 2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) := by
        positivity
      have hterm2 :
          2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * HM * N2 ^ 2 ≤
            2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * d *
              BR2 ^ 2 := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod2 hcoef2
      refine hQ0'.trans ?_
      dsimp only [KQ]
      calc
        _ ≤ 16 * (4 * n ^ 14 * ((2 + 2 * n ^ 6 * BP) * d) * (BR1 + BR2) +
            2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) *
              d * BR2 ^ 2) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
        _ = (16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
              2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) *
                BR2 ^ 2)) * d :=
          remainder_kq_factor n BP BR1 BR2 Λ BH d
    have hD0 := ricciDriftSq_le (I := I) (g₁ t) (g₂ t) x
    have hRicDiff := ricciSlabLe (I := I) g₁ g₂ t x
    have hRicDiffUpper0 : 0 ≤ n ^ 4 * d :=
      mul_nonneg (pow_nonneg hn 4) hd
    have hRic2zero :
        0 ≤ normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) :=
      normSq0S_nonneg (I := I) (g₁ t) x 2 _
    have hrm0 : 0 ≤ rmDiffSq (I := I) (g₁ t) (g₂ t) x := by
      rw [rmDiffSq_def]
      exact normSq0S_nonneg (I := I) (g₁ t) x 4 _
    have hDprod1 :
        normSq0S (I := I) (g₁ t) x 2
              (metricRicciAt (I := I) (g₁ t) x -
                metricRicciAt (I := I) (g₂ t) x) *
            normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤
          (n ^ 4 * d) * BR1 := by
      have hRm1 :
          normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤
            BR1 := by
        simpa only [forwardUniquenessTf_apply] using hTf1
      exact mul_le_mul hRicDiff hRm1
        (normSq0S_nonneg (I := I) (g₁ t) x 4 _) hRicDiffUpper0
    have hDprod2 :
        normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) *
            rmDiffSq (I := I) (g₁ t) (g₂ t) x ≤
          BRic21 * d :=
      mul_le_mul (hBRic21) hrm hrm0 hBRic210
    have hD :
        normSq0S (I := I) (g₁ t) x 4
            (lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x)
              (fun i j k l =>
                riemann04RicciDriftInFrame (forwardUniquenessRicUp (I := I) g₁)
                    (forwardUniquenessRm04 (I := I) g₁) t x i j k l -
                  riemann04RicciDriftInFrame (forwardUniquenessRicUp (I := I) g₂)
                    (forwardUniquenessRm04 (I := I) g₂) t x i j k l)) ≤
          KD * d := by
      rw [drift_difference_low (I := I) g₁ g₂ t x]
      refine hD0.trans ?_
      dsimp only [KD]
      calc
        _ ≤ 32 * n ^ 6 *
            ((n ^ 4 * d) * BR1 + BRic21 * d) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hDprod1 hDprod2)
            (mul_nonneg (by norm_num) (pow_nonneg hn 6))
        _ = (32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)) * d :=
          remainder_kd_factor n BR1 BRic21 d
    have hR0raw := rmDotRemSq_le (I := I) (g₁ t) (g₂ t)
      (forwardUniquenessTf (I := I) g₂ t) (coordBasisAt (I := I))
      (forwardUniquenessRm04 (I := I) g₁) (forwardUniquenessRm04 (I := I) g₂)
      (forwardUniquenessBRm (I := I) g₁) (forwardUniquenessBRm (I := I) g₂)
      (forwardUniquenessRicUp (I := I) g₁) (forwardUniquenessRicUp (I := I) g₂) t x
      hΛ0 (hΛ) (hB5) (hB6) hQ hD
    dsimp only [R0]
    refine hR0raw.trans ?_
    have hspace1 :
        50 * n ^ 12 * connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x * B5 ≤
          50 * n ^ 12 * d * B5 := by
      have h := mul_le_mul_of_nonneg_right hconn hB50
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (pow_nonneg hn 12))
    have hspace2 :
        2 * n ^ 10 * Λ ^ 2 * metricDiffSq (I := I) (g₁ t) (g₂ t) x * B6 ≤
          2 * n ^ 10 * Λ ^ 2 * d * B6 := by
      have h := mul_le_mul_of_nonneg_right hmetric hB60
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left h
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hn 10)) (sq_nonneg Λ))
    have hspace :
        4 * (50 * n ^ 12 * connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x * B5 +
            2 * n ^ 10 * Λ ^ 2 * metricDiffSq (I := I) (g₁ t) (g₂ t) x * B6) ≤
          4 * (50 * n ^ 12 * d * B5 + 2 * n ^ 10 * Λ ^ 2 * d * B6) :=
      mul_le_mul_of_nonneg_left (add_le_add hspace1 hspace2) (by norm_num)
    dsimp only [KR0]
    calc
      _ ≤ 4 * (50 * n ^ 12 * d * B5 + 2 * n ^ 10 * Λ ^ 2 * d * B6) +
          16 * (KQ * d) + 2 * (KD * d) := by
        exact add_le_add (add_le_add hspace (le_refl _)) (le_refl _)
      _ = (200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 +
          16 * KQ + 2 * KD) * d :=
        remainder_kr0_factor n B5 Λ B6 KQ KD d
  have hG : normSq0S (I := I) (g₁ t) x 4 G ≤ KG * d := by
    have hn : 0 ≤ n := by
      dsimp only [n]
      positivity
    have hd : 0 ≤ d := by
      simpa only [d] using density_nonneg (I := I) g₁ g₂ t x
    have hmetric :
        metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ d := by
      simpa only [d] using metricDiffSq_le_dens (I := I) g₁ g₂ t x
    have hmetric0 : 0 ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
      rw [metricDiffSq_def]
      exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
    let Rg : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
      lowerTri (I := I)
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)
        (riemannOp (metricCov (I := I) (g₂ t)) x)
    let Hg : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
      lowerTri (I := I) (metricDiffAt (I := I) (g₁ t) (g₂ t) x) V₂
    have hGsplit : G = (2 : Real) • Rg - Hg := rfl
    have hRg0 := lowerTriSq_le (I := I) (g₁ t)
      (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x)
      (riemannOp (metricCov (I := I) (g₂ t)) x)
    rw [lower_riemann_cross (I := I) (g₁ t) (g₂ t) x] at hRg0
    have hRicDiff := ricciSlabLe (I := I) g₁ g₂ t x
    have hCross0 :
        0 ≤ normSq0S (I := I) (g₁ t) x 4
          (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t)
            (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) x) :=
      normSq0S_nonneg (I := I) (g₁ t) x 4 _
    have hRicUpper0 : 0 ≤ n ^ 4 * d := mul_nonneg (pow_nonneg hn 4) hd
    have hprodR :
        normSq0S (I := I) (g₁ t) x 2
              (metricRicciAt (I := I) (g₁ t) x -
                metricRicciAt (I := I) (g₂ t) x) *
            normSq0S (I := I) (g₁ t) x 4
              (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t)
                (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) x) ≤
          (n ^ 4 * d) * BP :=
      mul_le_mul hRicDiff (hBP) hCross0 hRicUpper0
    have hRg :
        normSq0S (I := I) (g₁ t) x 4 Rg ≤ n ^ 10 * BP * d := by
      refine hRg0.trans ?_
      calc
        _ ≤ n ^ 6 * ((n ^ 4 * d) * BP) :=
          mul_le_mul_of_nonneg_left hprodR (pow_nonneg hn 6)
        _ = n ^ 10 * BP * d := remainder_rg_factor n BP d
    have h2Rg_eq :
        normSq0S (I := I) (g₁ t) x 4 ((2 : Real) • Rg) =
          4 * normSq0S (I := I) (g₁ t) x 4 Rg := by
      calc
        normSq0S (I := I) (g₁ t) x 4 ((2 : Real) • Rg) =
            (2 : Real) ^ 2 * normSq0S (I := I) (g₁ t) x 4 Rg :=
          Tensor0SBundle.normSq0S_smul (I := I) (g₁ t) (2 : Real) Rg
        _ = 4 * normSq0S (I := I) (g₁ t) x 4 Rg := by norm_num
    have h2Rg :
        normSq0S (I := I) (g₁ t) x 4 ((2 : Real) • Rg) ≤
          4 * (n ^ 10 * BP * d) := by
      rw [h2Rg_eq]
      exact mul_le_mul_of_nonneg_left hRg (by norm_num)
    have hNabla2 :
        normSq0S (I := I) (g₂ t) x 6
            (metricNabla0S (I := I) (g₂ t)
              (metricNabla0S (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t)) x) ≤
          B6g2 := by
      simpa only [forwardUniquenessTf, metricRm04] using hB6g2
    have hRm2 :
        normSq0S (I := I) (g₂ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ≤ BR2g2 := by
      simpa only [forwardUniquenessTf_apply, metricRm04At] using hBR2g2
    have hRm20 :
        0 ≤ normSq0S (I := I) (g₂ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) :=
      normSq0S_nonneg (I := I) (g₂ t) x 4 _
    have hRm2sq :
        normSq0S (I := I) (g₂ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ^ 2 ≤
          BR2g2 ^ 2 := by
      exact sq_le_sq_of_nonneg hRm20 hRm2
    have hRicRm :
        normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) *
            normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤
          BRic2g2 * BR2g2 := by
      have hRm2' :
          normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤
            BR2g2 := by
        simpa only [forwardUniquenessTf_apply] using hRm2
      exact mul_le_mul (hBRic2g2) hRm2'
        (normSq0S_nonneg (I := I) (g₂ t) x 4 _) hBRic2g20
    have hSpeed0 := uhlSpeedSq_le (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x
    have hSpeed :
        normSq0S (I := I) (g₂ t) x 4
            (uhlSpeed04 (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x) ≤
          BSpeed := by
      have hS1 :
          8 * n ^ 6 *
              normSq0S (I := I) (g₂ t) x 6
                (metricNabla0S (I := I) (g₂ t)
                  (metricNabla0S (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t)) x) ≤
            8 * n ^ 6 * B6g2 :=
        mul_le_mul_of_nonneg_left hNabla2
          (mul_nonneg (by norm_num) (pow_nonneg hn 6))
      have hS2 :
          512 * n ^ 14 *
              normSq0S (I := I) (g₂ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ^ 2 ≤
            512 * n ^ 14 * BR2g2 ^ 2 :=
        mul_le_mul_of_nonneg_left hRm2sq
          (mul_nonneg (by norm_num) (pow_nonneg hn 14))
      have hS3 :
          72 * n ^ 6 *
              (normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) *
                normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x)) ≤
            72 * n ^ 6 * (BRic2g2 * BR2g2) :=
        mul_le_mul_of_nonneg_left hRicRm
          (mul_nonneg (by norm_num) (pow_nonneg hn 6))
      have hSpeed0' :
          normSq0S (I := I) (g₂ t) x 4
              (uhlSpeed04 (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x) ≤
            8 * n ^ 6 *
                normSq0S (I := I) (g₂ t) x 6
                  (metricNabla0S (I := I) (g₂ t)
                    (metricNabla0S (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t)) x) +
              512 * n ^ 14 *
                  normSq0S (I := I) (g₂ t) x 4 (forwardUniquenessTf (I := I) g₂ t x) ^ 2 +
                72 * n ^ 6 *
                  (normSq0S (I := I) (g₂ t) x 2
                      (metricRicciAt (I := I) (g₂ t) x) *
                    normSq0S (I := I) (g₂ t) x 4
                      (metricRm04At (I := I) (g₂ t) x)) := by
        simpa only [n] using hSpeed0
      refine hSpeed0'.trans ?_
      dsimp only [BSpeed]
      exact add_le_add (add_le_add hS1 hS2) hS3
    have hBSpeed0 : 0 ≤ BSpeed := by
      dsimp only [BSpeed]
      positivity
    have hVlow :
        lowerTri (I := I) (metricTensorField (I := I) (g₂ t) x) V₂ =
          uhlSpeed04 (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x := by
      simpa only [V₂] using forwardUniquenessSpeed_low (I := I) g₂ t x
    have hswap := lowerTriSwapSq_le (I := I) (g₁ t) (g₂ t) V₂ hCe
      (hEquiv)
    rw [hVlow] at hswap
    have hSpeedMetric :
        normSq0S (I := I) (g₂ t) x 4
              (uhlSpeed04 (I := I) (g₂ t) (forwardUniquenessTf (I := I) g₂ t) x) *
            metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤
          BSpeed * d :=
      mul_le_mul hSpeed hmetric hmetric0 hBSpeed0
    have hHg : normSq0S (I := I) (g₁ t) x 4 Hg ≤
        Ce ^ 6 * n ^ 6 * BSpeed * d := by
      refine hswap.trans ?_
      calc
        _ ≤ Ce ^ 6 * n ^ 6 * (BSpeed * d) :=
          mul_le_mul_of_nonneg_left hSpeedMetric
            (mul_nonneg (pow_nonneg (le_trans (by norm_num) hCe) 6) (pow_nonneg hn 6))
        _ = Ce ^ 6 * n ^ 6 * BSpeed * d := by simp only [mul_assoc]
    rw [hGsplit]
    refine (normSq0S_sub_le (I := I) (g₁ t) x 4 ((2 : Real) • Rg) Hg).trans ?_
    dsimp only [KG]
    calc
      _ ≤ 2 * (4 * (n ^ 10 * BP * d)) +
          2 * (Ce ^ 6 * n ^ 6 * BSpeed * d) :=
        add_le_add
          (mul_le_mul_of_nonneg_left h2Rg (by norm_num))
          (mul_le_mul_of_nonneg_left hHg (by norm_num))
      _ = (8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed) * d :=
        remainder_kg_factor n BP Ce BSpeed d
  have hPfield :
      P = CovariantDerivative.rm04Section (I := I) (g₁ t)
        (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) := by
    refine DFunLike.ext _ _ fun y => ?_
    simpa only [P, CovariantDerivative.rm04Section_apply] using
      forwardUniquenessP_eq (I := I) g₁ g₂ t y
  have hV : forwardUniquenessReloweringFlux (I := I) g₁ g₂ t =
      reLower (I := I) (g₂ t) (g₁ t) (metricNabla0S (I := I) (g₁ t) P) -
        metricNabla0S (I := I) (g₁ t) P := by
    rw [hPfield]
    rfl
  have hrem : forwardUniquenessRem (I := I) g₁ g₂ t x = R0 + G -
      covDiv0SField (I := I) (g₁ t) (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) x := by
    change sdecRem (I := I) (g₁ t) (g₂ t) P (coordBasisAt (I := I) x) _ V₂ = _
    rw [sdecRem_eq_sub_divergence, ← hV]
  change normSq0S (I := I) (g₁ t) x 4
      (forwardUniquenessRem (I := I) g₁ g₂ t x +
        covDiv0SField (I := I) (g₁ t) (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) x) ≤
    (2 * KR0 + 2 * KG) * d
  rw [hrem, sub_add_cancel]
  calc normSq0S (I := I) (g₁ t) x 4 (R0 + G) ≤
      2 * normSq0S (I := I) (g₁ t) x 4 R0 + 2 * normSq0S (I := I) (g₁ t) x 4 G :=
        normSq0S_add_le (I := I) (g₁ t) x 4 R0 G
    _ ≤ 2 * (KR0 * d) + 2 * (KG * d) := by linarith
    _ = (2 * KR0 + 2 * KG) * d := by ring

theorem forward_uniqueness_remainder_norm_sq_le
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    {Λ Ce BH BR1 BR2 BP BRic21 B5 B6 BP1 BP2 BR2g2 BRic2g2 B6g2 Background : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ v : TangentSpace I x, (g₁ t).inner x v v ≤ Λ * (g₂ t).inner x v v)
    (hCe : 1 ≤ Ce)
    (hEquiv : ∀ v : TangentSpace I x,
      Ce⁻¹ * (g₁ t).inner x v v ≤ (g₂ t).inner x v v ∧
        (g₂ t).inner x v v ≤ Ce * (g₁ t).inner x v v)
    (hBH : metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ BH)
    (hBR1 : normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₁ t) x) ≤ BR1)
    (hBR2 : normSq0S (I := I) (g₁ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2)
    (hBP : normSq0S (I := I) (g₁ t) x 4
      (CovariantDerivative.riemannCurvature04At (I := I) (g₁ t)
        (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) x) ≤ BP)
    (hBRic21 : normSq0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic21)
    (hB5 : normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ B5)
    (hB6 : normSq0S (I := I) (g₁ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6)
    (hBP1 : normSq0S (I := I) (g₁ t) x 5
      (metricNabla0S (I := I) (g₁ t)
        (CovariantDerivative.rm04Section (I := I) (g₁ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t))) x) ≤ BP1)
    (hBP2 : normSq0S (I := I) (g₁ t) x 6
      (metricNabla0S (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t)
        (CovariantDerivative.rm04Section (I := I) (g₁ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ BP2)
    (hBR2g2 : normSq0S (I := I) (g₂ t) x 4 (metricRm04At (I := I) (g₂ t) x) ≤ BR2g2)
    (hBRic2g2 : normSq0S (I := I) (g₂ t) x 2 (metricRicciAt (I := I) (g₂ t) x) ≤ BRic2g2)
    (hB6g2 : normSq0S (I := I) (g₂ t) x 6
      (metricNabla0S (I := I) (g₂ t) (metricNabla0S (I := I) (g₂ t)
        (CovariantDerivative.rm04Section (I := I) (g₂ t)
          (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)))) x) ≤ B6g2)
    (hBackground : normSq0S (I := I) (g₁ t) x 2 (metricTensorField (I := I) (g₂ t) x) ≤ Background) :
    let n : Real := Module.finrank Real E
    let KQ : Real :=
      16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
          2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * BR2 ^ 2)
    let KD : Real := 32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)
    let KR0 : Real :=
      200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 + 16 * KQ + 2 * KD
    let BSpeed : Real :=
      8 * n ^ 6 * B6g2 + 512 * n ^ 14 * BR2g2 ^ 2 +
          72 * n ^ 6 * (BRic2g2 * BR2g2)
    let KG : Real := 8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed
    let KL : Real := n ^ 12 * BP2
    let KT : Real := 4 * n ^ 17 * BP1 * Background
    let C_rem : Real := 8 * KR0 + 8 * KG + 4 * KL + 2 * KT
    normSq0S (I := I) (g₁ t) x 4 (forwardUniquenessRem (I := I) g₁ g₂ t x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x := by
  have hBP10 : 0 ≤ BP1 := (normSq0S_nonneg (I := I) (g₁ t) x 5 _).trans hBP1
  have hBP20 : 0 ≤ BP2 := (normSq0S_nonneg (I := I) (g₁ t) x 6 _).trans hBP2
  let n : Real := Module.finrank Real E
  let KQ : Real :=
    16 * (4 * n ^ 14 * (2 + 2 * n ^ 6 * BP) * (BR1 + BR2) +
      2 * (6 * n ^ 18 * Λ ^ 2 + 4 * n ^ 22 * Λ ^ 4 * BH) * BR2 ^ 2)
  let KD : Real := 32 * n ^ 6 * (n ^ 4 * BR1 + BRic21)
  let KR0 : Real :=
    200 * n ^ 12 * B5 + 8 * n ^ 10 * Λ ^ 2 * B6 + 16 * KQ + 2 * KD
  let BSpeed : Real :=
    8 * n ^ 6 * B6g2 + 512 * n ^ 14 * BR2g2 ^ 2 +
      72 * n ^ 6 * (BRic2g2 * BR2g2)
  let KG : Real := 8 * n ^ 10 * BP + 2 * Ce ^ 6 * n ^ 6 * BSpeed
  let KL : Real := n ^ 12 * BP2
  let KT : Real := 4 * n ^ 17 * BP1 * Background
  let C_rem : Real := 8 * KR0 + 8 * KG + 4 * KL + 2 * KT
  let d : Real := forwardUniqueDensity (I := I) g₁ g₂ t x
  let P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    forwardUniquenessTf (I := I) g₁ t - forwardUniquenessSfield (I := I) g₁ g₂ t
  let R0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowOfComp (I := I) (g₁ t) (coordBasisAt (I := I) x)
      (rmDotRem (I := I) (g₁ t) (g₂ t) (forwardUniquenessTf (I := I) g₂ t)
        (forwardUniquenessRm04 (I := I) g₁) (forwardUniquenessRm04 (I := I) g₂)
        (forwardUniquenessBRm (I := I) g₁) (forwardUniquenessBRm (I := I) g₂)
        (forwardUniquenessRicUp (I := I) g₁) (forwardUniquenessRicUp (I := I) g₂)
        (fun m z => coordBasisAt (I := I) z m) t x)
  let V₂ :
      TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
        TangentSpace I x :=
    uhlRm2Vec (I := I) g₂ (coordBasisAt (I := I))
      (forwardUniquenessRm04 (I := I) g₂) (forwardUniquenessLapRm (I := I) g₂) (forwardUniquenessBRm (I := I) g₂)
      (forwardUniquenessRicUp (I := I) g₂) t x
  let G : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    gapDot (I := I) (g₁ t) (g₂ t) V₂
  let L : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    (reLower (I := I) (g₂ t) (g₁ t) (roughLap0SField (I := I) (g₁ t) P) -
      roughLap0SField (I := I) (g₁ t) P) x
  let K : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 3 :=
    lapDiffFlux (I := I) (g₁ t) (g₂ t) (metricTensorField (I := I) (g₂ t))
  let T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    metricTraceFirstTwoField (I := I) (M := M) (s := 4) (g₁ t)
      (reLowerPair (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t) P) K) x
  have hPfield :
      P = CovariantDerivative.rm04Section (I := I) (g₁ t)
        (metricCov (I := I) (g₂ t)) (metricCov_smooth (I := I) (g₂ t)) := by
    refine DFunLike.ext _ _ fun y => ?_
    simpa only [P, CovariantDerivative.rm04Section_apply] using
      forwardUniquenessP_eq (I := I) g₁ g₂ t y
  have hV : forwardUniquenessReloweringFlux (I := I) g₁ g₂ t =
      reLower (I := I) (g₂ t) (g₁ t) (metricNabla0S (I := I) (g₁ t) P) -
        metricNabla0S (I := I) (g₁ t) P := by
    rw [hPfield]
    rfl
  have hrem : forwardUniquenessRem (I := I) g₁ g₂ t x = R0 + G -
      covDiv0SField (I := I) (g₁ t) (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) x := by
    change sdecRem (I := I) (g₁ t) (g₂ t) P (coordBasisAt (I := I) x) _ V₂ = _
    rw [sdecRem_eq_sub_divergence, ← hV]
  have hRG : normSq0S (I := I) (g₁ t) x 4 (R0 + G) ≤ (2 * KR0 + 2 * KG) * d := by
    have h := forward_uniqueness_algebraic_remainder_norm_sq_le (I := I) g₁ g₂ t x
      hΛ0 hΛ hCe hEquiv hBH hBR1 hBR2 hBP hBRic21 hB5 hB6 hBR2g2 hBRic2g2 hB6g2
    change normSq0S (I := I) (g₁ t) x 4
      (forwardUniquenessRem (I := I) g₁ g₂ t x +
        covDiv0SField (I := I) (g₁ t) (forwardUniquenessReloweringFlux (I := I) g₁ g₂ t) x) ≤
      (2 * KR0 + 2 * KG) * d at h
    rw [hrem, sub_add_cancel] at h
    exact h
  have hL : normSq0S (I := I) (g₁ t) x 4 L ≤ KL * d := by
    have hn : 0 ≤ n := by
      dsimp only [n]
      positivity
    have hd : 0 ≤ d := by
      simpa only [d] using density_nonneg (I := I) g₁ g₂ t x
    have hmetric :
        metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤ d := by
      simpa only [d] using metricDiffSq_le_dens (I := I) g₁ g₂ t x
    have hmetric0 : 0 ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
      rw [metricDiffSq_def]
      exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
    have hDeriv :
        normSq0S (I := I) (g₁ t) x 6
            (metricNabla0S (I := I) (g₁ t)
              (metricNabla0S (I := I) (g₁ t) P) x) ≤
          BP2 := by
      rw [hPfield]
      exact hBP2
    have hLap0 := roughLapSq_le (I := I) (s := 4) (g₁ t) P x
    have hLap :
        normSq0S (I := I) (g₁ t) x 4
            (roughLap0SField (I := I) (g₁ t) P x) ≤
          n ^ 6 * BP2 := by
      refine hLap0.trans ?_
      simpa only [n] using
        mul_le_mul_of_nonneg_left hDeriv (pow_nonneg hn 6)
    have hLapUpper0 : 0 ≤ n ^ 6 * BP2 :=
      mul_nonneg (pow_nonneg hn 6) hBP20
    have hprod :
        normSq0S (I := I) (g₁ t) x 4
              (roughLap0SField (I := I) (g₁ t) P x) *
            metricDiffSq (I := I) (g₁ t) (g₂ t) x ≤
          (n ^ 6 * BP2) * d :=
      mul_le_mul hLap hmetric hmetric0 hLapUpper0
    have hDef0 := reLowerDefSq_le (I := I) (s := 3) (g₁ t) (g₂ t)
      (roughLap0SField (I := I) (g₁ t) P) x
    have hDef :
        normSq0S (I := I) (g₁ t) x 4 L ≤
          n ^ 6 *
            (normSq0S (I := I) (g₁ t) x 4
                (roughLap0SField (I := I) (g₁ t) P x) *
              metricDiffSq (I := I) (g₁ t) (g₂ t) x) := by
      simpa only [L, ContMDiffSection.coe_sub, Pi.sub_apply, n] using hDef0
    refine hDef.trans ?_
    dsimp only [KL]
    calc
      _ ≤ n ^ 6 * ((n ^ 6 * BP2) * d) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg hn 6)
      _ = n ^ 12 * BP2 * d := remainder_kl_factor n BP2 d
  have hT : normSq0S (I := I) (g₁ t) x 4 T ≤ KT * d := by
    have hn : 0 ≤ n := by
      dsimp only [n]
      positivity
    have hd : 0 ≤ d := by
      simpa only [d] using density_nonneg (I := I) g₁ g₂ t x
    have hconn :
        connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x ≤ d := by
      simpa only [d] using connectionDifferenceSq_le_dens (I := I) g₁ g₂ t x
    have hMetricField0 :
        0 ≤ normSq0S (I := I) (g₁ t) x 2
          (metricTensorField (I := I) (g₂ t) x) :=
      normSq0S_nonneg (I := I) (g₁ t) x 2 _
    have hGradP :
        normSq0S (I := I) (g₁ t) x 5
            (metricNabla0S (I := I) (g₁ t) P x) ≤ BP1 := by
      rw [hPfield]
      exact hBP1
    have hFluxProd :
        connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x *
            normSq0S (I := I) (g₁ t) x 2
              (metricTensorField (I := I) (g₂ t) x) ≤
          d * Background :=
      mul_le_mul hconn (hBackground) hMetricField0 hd
    have hFlux0 := fluxNormSq_le (I := I) (s := 2) (g₁ t) (g₂ t)
      (metricTensorField (I := I) (g₂ t)) x
    have hFlux : normSq0S (I := I) (g₁ t) x 3 (K x) ≤
        4 * n ^ 3 * Background * d := by
      dsimp only [K]
      refine hFlux0.trans ?_
      calc
        _ = (2 : Real) ^ 2 * n ^ 3 *
            (connectionDifferenceSq (I := I) (g₁ t) (g₂ t) x *
              normSq0S (I := I) (g₁ t) x 2
                (metricTensorField (I := I) (g₂ t) x)) := by ring
        _ ≤ (2 : Real) ^ 2 * n ^ 3 * (d * Background) :=
          mul_le_mul_of_nonneg_left hFluxProd
            (mul_nonneg (sq_nonneg (2 : Real)) (pow_nonneg hn 3))
        _ = 4 * n ^ 3 * Background * d := by ring
    have hFluxNorm0 : 0 ≤ normSq0S (I := I) (g₁ t) x 3 (K x) :=
      normSq0S_nonneg (I := I) (g₁ t) x 3 _
    have hPairProd :
        normSq0S (I := I) (g₁ t) x 5
              (metricNabla0S (I := I) (g₁ t) P x) *
            normSq0S (I := I) (g₁ t) x 3 (K x) ≤
          BP1 * (4 * n ^ 3 * Background * d) :=
      mul_le_mul hGradP hFlux hFluxNorm0 hBP10
    have hPair0 := reLowerPairSq_le (I := I) (s := 4) (g₁ t)
      (metricNabla0S (I := I) (g₁ t) P) K x
    have hPair :
        normSq0S (I := I) (g₁ t) x 6
            (reLowerPair (I := I) (g₁ t)
              (metricNabla0S (I := I) (g₁ t) P) K x) ≤
          4 * n ^ 11 * BP1 * Background * d := by
      refine hPair0.trans ?_
      calc
        _ ≤ n ^ 8 * (BP1 * (4 * n ^ 3 * Background * d)) :=
          mul_le_mul_of_nonneg_left hPairProd (pow_nonneg hn 8)
        _ = 4 * n ^ 11 * BP1 * Background * d := remainder_pair_factor n BP1 Background d
    have hTrace0 := traceNormSq_le (I := I) (s := 4) (g₁ t) x
      (reLowerPair (I := I) (g₁ t) (metricNabla0S (I := I) (g₁ t) P) K x)
    have hTrace :
        normSq0S (I := I) (g₁ t) x 4 T ≤
          n ^ 6 *
            normSq0S (I := I) (g₁ t) x 6
              (reLowerPair (I := I) (g₁ t)
                (metricNabla0S (I := I) (g₁ t) P) K x) := by
      simpa only [T, metricTraceFirstTwoField_apply, n] using hTrace0
    refine hTrace.trans ?_
    dsimp only [KT]
    calc
      _ ≤ n ^ 6 * (4 * n ^ 11 * BP1 * Background * d) :=
        mul_le_mul_of_nonneg_left hPair (pow_nonneg hn 6)
      _ = 4 * n ^ 17 * BP1 * Background * d := remainder_trace_factor n BP1 Background d
  have hABC := normSq0S_sub_le (I := I) (g₁ t) x 4 (R0 + G) L
  have hABCD := normSq0S_sub_le (I := I) (g₁ t) x 4 ((R0 + G) - L) T
  change normSq0S (I := I) (g₁ t) x 4 (((R0 + G) - L) - T) ≤ C_rem * d
  calc normSq0S (I := I) (g₁ t) x 4 (((R0 + G) - L) - T) ≤
      2 * normSq0S (I := I) (g₁ t) x 4 ((R0 + G) - L) +
        2 * normSq0S (I := I) (g₁ t) x 4 T := hABCD
    _ ≤ 4 * normSq0S (I := I) (g₁ t) x 4 (R0 + G) +
        4 * normSq0S (I := I) (g₁ t) x 4 L + 2 * normSq0S (I := I) (g₁ t) x 4 T := by
      linarith
    _ ≤ 4 * ((2 * KR0 + 2 * KG) * d) + 4 * (KL * d) + 2 * (KT * d) := by
      linarith
    _ = C_rem * d := by dsimp only [C_rem]; ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Uniqueness/Forward/Energy/LocalRemainder.lean ======
