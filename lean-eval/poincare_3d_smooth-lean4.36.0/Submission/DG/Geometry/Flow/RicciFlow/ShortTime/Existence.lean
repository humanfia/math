-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/QuasiLinear/MetricExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/FlatInteriorRicciFlowPde.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/Regularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/InitialData.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/Existence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/VectorFieldFamily.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.QuasiLinear.QuasilinearMetricShortTimeExistence
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Existence.Quasilinear
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.Solution
import Submission.DG.Geometry.Metric.Basic
import Submission.DG.Analysis.Parabolic.DeTurckRicci.Regularity.JointChart
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.ConjugatingDiffeoFamily
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import Submission.DG.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.UniformExistence
import Submission.DG.Analysis.ODE.TimeDependentFlow.Bijective.UniformBijective
import Submission.DG.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.CovariantIdentity.FlatIdentity
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Operator.Hessian.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Local
import Submission.DG.Analysis.Spectral.Tensor.Spectrum.SlotSwapEquivariance
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Section
import Submission.DG.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Mathlib.Analysis.Calculus.Deriv.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Geometry.Metric.LieDerivative.Basic
import Submission.DG.Analysis.Parabolic.PrincipalSymbol.DeTurck
import Submission.DG.Geometry.Metric.Pullback.Basic
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.Pullback
import Submission.DG.Analysis.Integration.Measure.Chart.Density

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/MetricExistence.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M]

theorem quasilinear_metric_short_time_existence_of_nemytskii
    (F : SmoothRiemannianMetric I M → (∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_eq : a = 4 * Module.finrank ℝ E + 10)
    (Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a:ℝ)+2) → TensorHs (I := I) (M := M) g₀ 0 2 (a:ℝ))
    (Nsec : ∀ (S : SmoothCcTensor g₀ 0 2) {δ : ℝ} (_hδ_lt : δ < 1)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ S) δ),
          SmoothCcTensor g₀ 0 2)
    {L : ℝ≥0} (hLipN : LipschitzWith L Nfun)
    (C₁ C₂ : ℝ≥0)
    (H2 : ∀ (u u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) * max ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u‖
                       ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u'‖
          * ‖u - u'‖ +
        (C₂ : ℝ) * ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                      (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u - u')‖)
    (hRepr : ∀ (S : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ S) δ)
          (x : M) (v w : TangentSpace I x),
      ccTensorBilinSymm (I := I) g₀ (Nsec S hδ_lt hδ + rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v
        w
        = F (tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ) x v w)
    (hForce : ∀ {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
        (hTT₀ : T ≤ (nemytskiiExistenceTime C₁ C₂
          ‖Nfun (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖))
        (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
        (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
        (hduh : u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce)
        (hforce : gforce =ᵐ[timeMeasure T]
          (fun t => Nfun (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce t)))
        (hgforce : ‖gforce‖ ≤ 1 / (16 * ((C₁ : ℝ) + 1)))
        (htrace : timeH1.trace0 _ T u = 0),
      ∃ (d₂F : ℝ), 0 < d₂F ∧ d₂F ≤ T ∧
        ∃ (f : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ → ℝ),
          (∀ i, ContDiff ℝ ∞ (f i)) ∧
          (∀ (j : ℕ) (τ : ℝ), 0 ≤ τ →
            ∃ B : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ, Summable B ∧
              ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) d₂F,
                tensorSobolevWeight (I := I) (M := M) i τ *
                    (iteratedDeriv j (f i) t) ^ 2 ≤ B i) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) d₂F, ∀ i,
            tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                (tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                  (Nat.cast_nonneg a) (timeH1.toFun u t)) i =
              perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i) (f i) t) ∧
          ∃ (R₀ : ℝ), 0 < R₀ ∧
            (∃ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ T ∧
              ∀ t ∈ Set.Icc (0 : ℝ) d₂, ∀ S : SmoothCcTensor g₀ 0 2,
                SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) S =
                  tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (Nat.cast_nonneg a) (timeH1.toFun u t) →
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) S‖ ≤ R₀) ∧
            (∀ {T₁ : ℝ} (_hT₁_pos : 0 < T₁) (_hT₁_le : T₁ ≤ T)
                (_hT₁_le_d2F : T₁ ≤ d₂F)
                (Ffam : ℝ → SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
                (hδ : ∀ t : ℝ, metricCauchySchwarzBound (I := I) (M := M) g₀
                  (ccTensorBilinSymm (I := I) g₀ (Ffam t)) δ)
                (_h_pin : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
                  SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Ffam t) =
                    tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                      (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                      (Nat.cast_nonneg a) (timeH1.toFun u t))
                (_hball : ∀ t ∈ Set.Ico (0 : ℝ) T₁,
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Ffam t)‖ ≤ R₀),
              ∀ t ∈ Set.Ico (0 : ℝ) T₁, ∀ i,
                f i t = tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2)
                      (Nsec (Ffam t) hδ_lt (hδ t))) i)) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      IsQuasilinearMetricParabolicSolution (I := I) F g₀ T g_DT ∧ JointChartGramSmooth (I := I) T
        g_DT := by
  classical
  let D := ‖Nfun (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))‖
  let T := nemytskiiExistenceTime C₁ C₂ D
  have hT_pos : 0 < T := nemytskiiExistenceTime_pos C₁ C₂ (norm_nonneg _)
  have hT_le₀ : T ≤ nemytskiiExistenceTime C₁ C₂ D := le_rfl
  have hT_le1 : T ≤ 1 := nemytskiiExistenceTime_le_one C₁ C₂ D
  obtain ⟨u, gforce, hduh, hforce, htrace, hderiv, hgforce⟩ :=
    quasilinear_strong_existence_of_time_le_mixed_lipschitz_bound (I := I) (M := M)
      g₀ a Nfun hLipN C₁ C₂ D (norm_nonneg _) le_rfl H2 hT_pos hT_le₀
  have hForce2 :
      ∃ (d₂F : ℝ), 0 < d₂F ∧ d₂F ≤ T ∧
        ∃ (f : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ → ℝ),
          (∀ i, ContDiff ℝ ∞ (f i)) ∧
          (∀ (j : ℕ) (τ : ℝ), 0 ≤ τ →
            ∃ B : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ, Summable B ∧
              ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) d₂F,
                tensorSobolevWeight (I := I) (M := M) i τ *
                    (iteratedDeriv j (f i) t) ^ 2 ≤ B i) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) d₂F, ∀ i,
            tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                (tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                  (Nat.cast_nonneg a) (timeH1.toFun u t)) i =
              perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i) (f i) t) ∧
          ∃ (R₀ : ℝ), 0 < R₀ ∧
            (∃ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ T ∧
              ∀ t ∈ Set.Icc (0 : ℝ) d₂, ∀ S : SmoothCcTensor g₀ 0 2,
                SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) S =
                  tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (Nat.cast_nonneg a) (timeH1.toFun u t) →
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) S‖ ≤ R₀) ∧
            (∀ {T₁ : ℝ} (hT₁_pos : 0 < T₁) (hT₁_le : T₁ ≤ T)
                (hT₁_le_d2F : T₁ ≤ d₂F)
                (Ffam : ℝ → SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
                (hδ : ∀ t : ℝ, metricCauchySchwarzBound (I := I) (M := M) g₀
                  (ccTensorBilinSymm (I := I) g₀ (Ffam t)) δ)
                (h_pin : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
                  SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2) (Ffam t) =
                    tensorHsToL2 (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                      (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                      (Nat.cast_nonneg a) (timeH1.toFun u t))
                (hball : ∀ t ∈ Set.Ico (0 : ℝ) T₁,
                  ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Ffam t)‖ ≤ R₀),
              ∀ t ∈ Set.Ico (0 : ℝ) T₁, ∀ i,
                f i t = tensorL2Coeff (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
                    (SmoothCcTensor.toL2 (g := g₀) (r := 0) (s := 2)
                      (Nsec (Ffam t) hδ_lt (hδ t))) i) :=
    hForce hT_pos hT_le1 hT_le₀ u gforce hduh hforce hgforce htrace
  obtain ⟨d₂F, hd₂F_pos, hd₂F_le, f, hf_smooth, hf_mass, hf_id, R₀, hR₀pos, hHorizon,
    hForceRepr_fam⟩ :=
    hForce2
  obtain ⟨T₁, hT₁pos, hT₁le, F_fam, δ, hδ_lt, hδ, hF_zero, hF_pin, hF_flow, hF_joint⟩ :=
    maxreg_solution_jointly_smooth_representative_of_nemytskii g₀ a ha_eq F Nsec hRepr
      hT_pos hT_le1 u htrace hd₂F_pos hd₂F_le f hf_smooth hf_mass hf_id hHorizon
        hForceRepr_fam
  refine ⟨T₁, fun t : ℝ => tensorSectionRealizeMetric (I := I) g₀ (F_fam t) hδ_lt (hδ t),
    ⟨hT₁pos, ?_, ?_⟩, hF_joint⟩
  · refine SmoothRiemannianMetric.ext_inner (fun x v w => ?_)
    rw [tensorSectionRealizeMetric_inner, hF_zero, ccTensorBilinSymm_zero_apply, add_zero]
  · intro t ht x v w
    have hcongr : (fun s : ℝ =>
      (tensorSectionRealizeMetric (I := I) g₀ (F_fam s) hδ_lt (hδ s)).inner x v w) =
        fun s : ℝ => g₀.inner x v w + ccTensorBilinSymm (I := I) g₀ (F_fam s) x v w := by
      funext s; rw [tensorSectionRealizeMetric_inner]
    rw [hcongr]
    exact (hF_flow t ht x v w).const_add (g₀.inner x v w)

end DifferentialGeometry.PDE
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/MetricExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/FlatInteriorRicciFlowPde.lean ======
section

open DifferentialGeometry.Geometry.Curvature


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
theorem pullbackMetric_hasDerivWithinAt_ricciFlow_interior
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (T' P' : ℝ → ∀ x : M, TangentSpace I x → (E →L[ℝ] E))
    (hDT_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (g_DT t) x v w) (Set.Ici 0) t)
    (hbase : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT t).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w))
        (-metricTransportResidual (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w) (Set.Ici 0) t)
    (h_total_eval : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
            + lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + (- lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t)
    (hv_flat : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      RawVariationalIdentityFlat (I := I) Φ_fam t x v (T' t x v) (P' t x v))
    (hcorr : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ =>
          (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
        ((-2) * ricciTensor (I := I)
          (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) (Set.Ici 0) t := by
  intro t ht x v w
  have _h_metric : HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
      ((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + lieDerivMetric (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t := by
    have h := hDT_deriv t ht (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
    rwa [deTurckRicciRHS_apply] at h
  have _h_base := hbase t ht x v w
  have _h_push :=
    variational_flow_flat_pairing_hasDerivWithinAt (I := I)
      (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w
      (T' t x v) (P' t x v) (T' t x w) (P' t x w)
      (hv_flat t ht x v) (hv_flat t ht x w) (hcorr t ht x v) (hcorr t ht x w)
  exact deTurck_pullback_eval_value_hasDerivWithinAt (I := I)
    g_bg g_DT Φ_fam t x v w (h_total_eval t ht x v w)

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/FlatInteriorRicciFlowPde.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/Regularity.lean ======
section


open DifferentialGeometry.Geometry.Curvature


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metric_inner_continuousOn_time_of_deTurck_solution
    (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hsol : IsQuasilinearMetricParabolicSolution (I := I)
              (deTurckRicciRHS (I := I) g_bg) (g_DT 0) T g_DT) :
    ∀ x : M, ∀ v w : TangentSpace I x,
      ContinuousOn (fun t : ℝ => (g_DT t).inner x v w)
        (Set.Ico (0 : ℝ) T) := by
  obtain ⟨_hT, _hinit, hderiv⟩ := hsol
  intro x v w t ht
  have hcont_within_Ici :
      ContinuousWithinAt (fun s : ℝ => (g_DT s).inner x v w) (Set.Ici (0 : ℝ)) t :=
    (hderiv t ht x v w).continuousWithinAt
  exact hcont_within_Ici.mono Set.Ico_subset_Ici_self
end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/Regularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/InitialData.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (ccTensor02Symm domDomCongrSection)

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M]
      [I.Boundaryless] [T2Space M]

private theorem rawTensorConnLapSmooth_ccTensor02Symm
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) =
      ccTensor02Symm (I := I) (M := M) g₀ (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) := by
  have hhalf : ∀ W : SmoothCcTensor g₀ 0 2,
      (1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W = W := fun W => by
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hzero : rawTensorConnLapSmooth (I := I) g₀ 0 2 (0 : SmoothCcTensor g₀ 0 2) = 0 := by
    have h := rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 2 S S
    rwa [sub_self, sub_self] at h
  have hadd : ∀ A B : SmoothCcTensor g₀ 0 2,
      rawTensorConnLapSmooth (I := I) g₀ 0 2 (A + B) =
        rawTensorConnLapSmooth (I := I) g₀ 0 2 A +
          rawTensorConnLapSmooth (I := I) g₀ 0 2 B := by
    intro A B
    have hAB : A + B = A - (0 - B) := by rw [zero_sub, sub_neg_eq_add]
    rw [hAB, rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 2 A (0 - B),
      rawTensorConnLapSmooth_sub (I := I) (M := M) g₀ 0 2 0 B, hzero, zero_sub, sub_neg_eq_add]
  have hLV : rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) +
      rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) =
      rawTensorConnLapSmooth (I := I) g₀ 0 2 S +
        domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) := by
    rw [← hadd, ccTensor02Symm, hhalf, hadd,
      rawTensorConnLapSmooth_domDomCongrSection (I := I) (M := M) g₀
        (Equiv.swap (0 : Fin 2) 1) S]
  have hgoal : ccTensor02Symm (I := I) (M := M) g₀ (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) =
      (1 / 2 : ℝ) • (rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)
        +
        rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) := by
    rw [ccTensor02Symm, ← hLV]
  rw [hgoal, smul_add, hhalf]

theorem deTurckRicci_solution_with_jointRegularity
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT ∧
      JointChartGramSmooth (I := I) T g_DT := by
  have ha_super : 2 * Module.finrank ℝ E + 10 ≤ 4 * Module.finrank ℝ E + 10 := by omega
  have hRepr : ∀ (S : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
      (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ S) δ)
      (x : M) (v w : TangentSpace I x),
      ccTensorBilinSymm (I := I) g₀
          (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
              (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
              (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ) +
            rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w =
        deTurckRicciRHS (I := I) g_bg
          (tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ) x v w := by
    intro S δ hδ_lt hδ x v w
    have hlap : ccTensorBilinSymm (I := I) g₀
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w =
        ccTensorBilinSymm (I := I) g₀
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) x v
            w := by
      rw [rawTensorConnLapSmooth_ccTensor02Symm (I := I) (M := M) g₀ S,
        symmetricBilinearForm_of_tensorSymmetrization_eq_self (I := I) (M := M) g₀
          (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w]
    rw [ccTensorBilinSymm_add (I := I) g₀
        (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
          (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ))
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v w,
      hlap,
      ← ccTensorBilinSymm_add (I := I) g₀
        (deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
          (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
          (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ))
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S)) x v w]
    set gDT := tensorSectionRealizeMetric (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
      (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ) with hgDT_def
    set R : SmoothCcTensor g₀ 0 2 :=
      { toSection := (deTurckRHSSection (I := I) g_bg gDT).toSection
        hasCompactSupport := (deTurckRHSSection (I := I) g_bg gDT).hasCompactSupport }
      with hR_def
    have hsum_eq : deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
        (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
        (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ) +
        rawTensorConnLapSmooth (I := I) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ S) = R := by
      rw [deTurckSmoothRemainder, sub_add_cancel]
    rw [hsum_eq,
      ccTensorBilinSymm_toSection_congr R (deTurckRHSSectionBackground (I := I) g_bg gDT)
        (by rw [hR_def, deTurckRHSSectionBackground_toSection]) x v w]
    have hreal : gDT = tensorSectionRealizeMetric (I := I) g₀ S hδ_lt hδ :=
      tensorSectionRealizeMetric_ccTensor02Symm_eq (I := I) g₀ S hδ_lt hδ hδ_lt
        (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ)
    rw [← hreal]
    exact deTurckRHSSection_ccTensorBilinSymm_eq_deTurckRicciRHS (I := I) g_bg gDT x v w
  obtain ⟨C₁, C₂, hMix⟩ :=
    deTurckSobolevNHa2Symm_mixed_lipschitz_pointwise (I := I) (M := M)
      (g₀ := g₀) (g_bg := g_bg) (4 * Module.finrank ℝ E + 10) ha_super
  exact quasilinear_metric_short_time_existence_of_nemytskii (I := I)
    (deTurckRicciRHS (I := I) g_bg) g₀ (4 * Module.finrank ℝ E + 10) rfl
    (deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg (4 * Module.finrank ℝ E + 10))
    (fun S {δ} hδ_lt hδ => deTurckSmoothRemainder (I := I) (M := M) g₀ g_bg
      (ccTensor02Symm (I := I) (M := M) g₀ S) hδ_lt
        (fiberwiseOperatorNormBound_of_tensorSymmetrization (I := I) (M := M) g₀ S hδ))
    (deTurckSobolevNHa2Symm_lipschitzWith_lipConst (I := I) (M := M) (g₀ := g₀) (g_bg := g_bg)
      (4 * Module.finrank ℝ E + 10) ha_super)
    C₁ C₂ hMix
    hRepr
    (deTurckRicci_forcingBootstrap_symm (C₁ := C₁) (C₂ := C₂) (hMix := hMix)
      (I := I) (M := M) g₀ g_bg
      (4 * Module.finrank ℝ E + 10) (by omega))

theorem deturck_ricci_flow_parabolic_short_time_existence
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun q : ℝ × M =>
            DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j
              (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ (chartAt H α).source)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α)) := by
  obtain ⟨T, g_DT, hsol, hJ⟩ := deTurckRicci_solution_with_jointRegularity (I := I) g₀ g_bg
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ :=
    deTurckRicci_chartRegularity_of_jointChartGramSmooth (I := I) g_bg T g_DT hJ
  exact ⟨T, g_DT, hsol, h2, h3, h4, h5, h6, h7⟩

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/InitialData.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/Existence.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M]
omit [SigmaCompactSpace M] in
theorem deTurckRicci_shortTime_existence_of_closed
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT := by
  obtain ⟨T, g_DT, hbundle⟩ :=
    deturck_ricci_flow_parabolic_short_time_existence (I := I) g₀ g_bg
  exact ⟨T, g_DT, hbundle.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/VectorFieldFamily.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry.PDE.DeTurck

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deturck_vf_time_family_smoothness
    (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (h_metric_cont : ∀ x : M, ∀ v w : TangentSpace I x,
      ContinuousOn (fun t : ℝ => (g_DT t).inner x v w)
        (Set.Ico (0 : ℝ) T))
    (h_metric_partial_cont :
      ∀ (x : M) (l i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun t : ℝ =>
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (chartGramOnE (I := I) (g_DT t) x i j) (extChartAt I x x))
          (Set.Ico (0 : ℝ) T)) :
    ∀ x : M,
      ContinuousOn
        (fun t : ℝ =>
          (deTurckVF (I := I) (g_DT t) g_bg :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        (Set.Ico (0 : ℝ) T) := by
  intro x
  have hrewrite : (fun t : ℝ =>
        (deTurckVF (I := I) (g_DT t) g_bg :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      fun t : ℝ =>
        ∑ p : Fin (Module.finrank ℝ E),
          DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg x p
              (extChartAt I x x) •
            DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x p := by
    funext t
    exact deTurckVF_apply_eq_chartDeTurckVFComp_sum_self (I := I) (g_DT t) g_bg x
  rw [hrewrite]
  refine continuousOn_finsetSum _ ?_
  intro p _
  refine ContinuousOn.fun_smul ?_ continuousOn_const
  have h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ =>
          chartGramOnE (I := I) (g_DT t) x i j (extChartAt I x x))
        (Set.Ico (0 : ℝ) T) := by
    intro i j
    have hreduce :
        (fun t : ℝ =>
            chartGramOnE (I := I) (g_DT t) x i j (extChartAt I x x))
          = fun t : ℝ =>
              (g_DT t).inner x
                (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
                (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j) := by
      funext t
      rw [chartGramOnE_def]
      rw [extChartAt_to_inv (I := I) x]
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
      rw [chartBasisVecFiber_self (I := I) x i,
          chartBasisVecFiber_self (I := I) x j]
    rw [hreduce]
    exact h_metric_cont x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j)
  have h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) x i j)
            (extChartAt I x x))
        (Set.Ico (0 : ℝ) T) := h_metric_partial_cont x
  have hx_base : ((extChartAt I x).symm (extChartAt I x x)) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [extChartAt_to_inv (I := I) x]
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  exact chartDeTurckVFComp_continuous_in_metric_at (I := I) g_bg x
    (extChartAt I x x) (Set.Ico (0 : ℝ) T) g_DT h_entry h_partial hx_base p

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/DeTurck/VectorFieldFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Pullback


theorem ricci_flow_short_time_existence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M]
      [I.Boundaryless] [T2Space M]
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, 0 < T ∧ ∃ g_fam : ℝ → SmoothRiemannianMetric I M,
      g_fam 0 = g₀ ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
          ((-2 : ℝ) *
            DifferentialGeometry.Geometry.Curvature.ricciTensor
              (I := I) (g_fam t) x v w) (Set.Ici 0) t) := by
  obtain ⟨T_DT, g_DT, hDT, hJ⟩ :=
    DifferentialGeometry.PDE.RicciFlow.deTurckRicci_solution_with_jointRegularity
      (I := I) (M := M) g₀ g₀
  obtain ⟨h_regularity, h_smooth0, h_gram_DT, -, h_gramOnE0_DT, h_C2_DT⟩ :=
    deTurckRicci_chartRegularity_of_jointChartGramSmooth (I := I) g₀ T_DT g_DT hJ
  obtain ⟨hT_DT_pos, hDT_initial, hDT_deriv⟩ := hDT
  have h_construct :
      ∃ T : ℝ, 0 < T ∧ ∃ g_fam : ℝ → SmoothRiemannianMetric I M,
        g_fam 0 = g₀ ∧
        (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
            (fun p : ℝ × M =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_fam p.1) x₀ p.2 i j)
            (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
          HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
            ((-2 : ℝ) *
              DifferentialGeometry.Geometry.Curvature.ricciTensor
                (I := I) (g_fam t) x v w) (Set.Ici 0) t) := by
    have hDT_deriv' : ∀ t ∈ Set.Ico (0 : ℝ) T_DT, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
          (deTurckRicciRHS (I := I) g₀ (g_DT t) x v w)
          (Set.Ici 0) t := hDT_deriv
    obtain ⟨T, hT0, hT_le, Φ_fam, hΦ0, hΦode, hΦorbit0, hΦmfderiv0,
        -, -, hΦjoint⟩ :=
      conjugating_diffeo_family_jointsmooth
        (I := I) g_DT g₀ T_DT hT_DT_pos h_smooth0
    have hΦode' : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
          (Set.Ici (0 : ℝ)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(deTurckVF (I := I) (g_DT t) g₀ ((Φ_fam t : M → M) x)))) :=
      fun x t ht => hΦode x t ht
    have h_gram_DT_T : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      intro x₀ i j
      exact (h_gram_DT x₀ i j).mono
        (Set.prod_mono_left (Set.Ioo_subset_Ioo_right hT_le))
    have h_gramIcc_T : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      intro x₀ i j
      exact (hJ x₀ i j).mono
        (Set.prod_mono_left (Set.Icc_subset_Icc_right hT_le))
    have h_gramOnE0_T : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun q : ℝ × M =>
            DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j
              (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ (chartAt H α).source) := by
      intro α i j
      exact (h_gramOnE0_DT α i j).mono
        (Set.prod_mono_left (Set.Icc_subset_Icc_right hT_le))
    have h_C2_T : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      intro α i j k hk
      exact (h_C2_DT α i j k hk).mono
        (Set.prod_mono_left (Set.Icc_subset_Icc_right hT_le))
    have h_regularity_T : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g₀ q.2)
          : TangentBundle I M))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) :=
      h_regularity.mono (Set.prod_mono_left (Set.Ioo_subset_Ioo_right hT_le))
    obtain ⟨hΦ_orbit, hΦ_total⟩ :=
      conjugating_flow_orbit_pushforward_continuousOn (I := I) g_DT g₀ T Φ_fam hΦode'
        h_regularity_T hΦorbit0 hΦmfderiv0
    have h_gram_fam :=
      conjugating_flow_pullback_jointGram_onesided (I := I) g_DT T Φ_fam hΦjoint h_gramIcc_T
    refine ⟨T, hT0, fun s => Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s),
      ?_, h_gram_fam, ?_⟩
    · change Diffeomorph.pullbackMetric (g_DT 0) (Φ_fam 0) = g₀
      rw [hΦ0, Diffeomorph.pullbackMetric_refl, hDT_initial]
    · have hDT_deriv_Ico : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y : M, ∀ a b : TangentSpace I y,
          HasDerivWithinAt (fun u : ℝ => (g_DT u).inner y a b)
            (deTurckRicciRHS (I := I) g₀ (g_DT s) y a b) (Set.Ici 0) s := by
        intro s hs y a b
        exact hDT_deriv' s ⟨hs.1, lt_of_lt_of_le hs.2 hT_le⟩ y a b
      have h_interior :=
        conjugating_flow_pullback_metric_hasDerivWithinAt (I := I) g_DT g₀ T Φ_fam hDT_deriv_Ico hΦode h_regularity_T
          h_gram_DT_T
      intro t ht x v w
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · obtain ⟨h_cont, h_ric_cont⟩ :=
          conjugating_flow_pullback_metric_continuousOn_and_ricci_continuousWithinAt (I := I) g_DT T hT0 Φ_fam
            h_gramOnE0_T h_C2_T hΦ_orbit hΦ_total x v w
        subst_vars
        exact DifferentialGeometry.PDE.RicciFlow.ricci_flow_pde_at_zero
          (I := I) (fun s => Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) hT0 x v w
          h_cont h_ric_cont (fun s hs => h_interior s hs x v w)
      · exact h_interior t ⟨h0, ht.2⟩ x v w
  exact h_construct


end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean ======
